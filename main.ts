// Pump.fun 6h paper sprint bot (agent-fun/replay/v2).
//
// Protocol: the harness sends a hello line, then one batch per slot; this bot
// answers every batch with exactly one reply line holding its orders for that
// slot. Orders execute two slots later, so every decision uses only the
// events, marks and fills already seen in earlier batches.
//
// Strategy sketch: track every coin's bonding curve, recent buy/sell flow and
// distinct buyers. Enter young coins whose flow is strongly buy-sided while
// the price is still near its creation level, size capped by the harness's
// 1%-of-real-reserve rule, then manage each position with a take-profit, a
// stop-loss, a trailing stop once it has run, flow-reversal and dead-coin
// exits, and optional pyramiding into winners as their reserves grow. The
// guardrail needs round trips of at least 0.01 SOL on at least 20 coins, so
// entries below that size are never sent.

type Order = {
  side: "buy" | "sell";
  client_id: string;
  mint: string;
  quote_lamports?: string;
  token_amount?: string;
  max_slippage_bps: number;
};

const SOL = 1_000_000_000;

// Tunable strategy parameters (slots are ~0.21s on this chain).
const P = {
  win: 210, // rolling flow / momentum window, slots
  maxAge: 840,
  minAge: 0,
  rMin: 0.5, // real quote reserves, SOL
  rMax: 20,
  minTrades: 4,
  minBuyers: 5,
  minBuyVol: 0.3, // SOL bought inside the window
  maxSellRatio: 0.25, // sell volume <= ratio * buy volume
  momMin: 0,
  momMax: 1.8,
  vsCreateMax: 1.5,
  vsCreateMin: -1,
  maxDrawdownFromPeak: 0.05,
  maxSingleBuy: 1.5, // SOL; reject coins one wallet already pumped alone
  stake: 0.35, // SOL per entry, before the reserve cap (the cap usually binds)
  minBuy: 0.01,
  takeProfit: 0.16,
  stopLoss: 0.12,
  trailArm: 0.25,
  trail: 0.35,
  maxHold: 6000,
  stall: 99999,
  stallRet: 0,
  dead: 200,
  deadRet: 0.5,
  flowExit: 2.5,
  flowExitRet: 0.3,
  minHold: 140,
  bigSell: 1.0,
  bigSellCool: 0,
  noCreatorSell: false,
  addStake: 0, // pyramiding tested worse: it buys more at higher prices
  addMinRet: 0.6,
  addInterval: 140,
  maxCost: 0.8,
  addRMin: 10,
  partialTp: 99,
  partialFrac: 0.5,
  buySlippageBps: 2500,
  sellSlippageBps: 5000,
};

interface MintState {
  mint: string;
  createdSlot: number;
  creator: string;
  vQuote: number;
  vToken: number;
  realQuote: number;
  price: number;
  createPrice: number;
  peak: number;
  trades: number;
  complete: boolean;
  lastSlot: number;
  buyers: Set<string>;
  creatorSold: boolean;
  bigSellSlot: number;
  maxBuy: number;
  flow: Array<[number, number, number]>; // slot, buy lamports, sell lamports
  flowHead: number;
  buyVol: number;
  sellVol: number;
  hist: Array<[number, number]>; // slot, price
  histHead: number;
}

interface PosMeta {
  entrySlot: number;
  entryPrice: number;
  peak: number;
  lastBuySlot: number;
  partialDone: boolean;
}

let caps = { max_open_positions: 5, max_order_bps_of_real_reserve: 100, max_orders_per_batch: 16 };
let txFee = 105_000;
let cash = 10 * SOL;
let positions = new Map<string, { tokens: bigint; cost: number }>();
const mints = new Map<string, MintState>();
const meta = new Map<string, PosMeta>();
const traded = new Set<string>();
const pending = new Map<string, Order>();
let nextId = 1;
let curSlot = -1;
let firstSlot = -1;
let lastFillerSlot = -1e9;

function newMint(mint: string, slot: number): MintState {
  const m: MintState = {
    mint, createdSlot: slot, creator: "", vQuote: 30 * SOL, vToken: 1_073_000_000_000_000,
    realQuote: 0, price: 0, createPrice: 0, peak: 0, trades: 0, complete: false,
    lastSlot: slot, buyers: new Set(), creatorSold: false, bigSellSlot: -1e9, maxBuy: 0,
    flow: [], flowHead: 0, buyVol: 0, sellVol: 0, hist: [], histHead: 0,
  };
  m.price = m.vQuote / m.vToken;
  m.createPrice = m.price;
  m.peak = m.price;
  mints.set(mint, m);
  return m;
}

function prune(m: MintState, slot: number): void {
  while (m.flowHead < m.flow.length && m.flow[m.flowHead][0] < slot - P.win) {
    m.buyVol -= m.flow[m.flowHead][1];
    m.sellVol -= m.flow[m.flowHead][2];
    m.flowHead++;
  }
  while (m.histHead < m.hist.length && m.hist[m.histHead][0] < slot - P.win) m.histHead++;
  if (m.flowHead > 512) { m.flow = m.flow.slice(m.flowHead); m.flowHead = 0; }
  if (m.histHead > 512) { m.hist = m.hist.slice(m.histHead); m.histHead = 0; }
}

function freeCash(): number {
  let free = cash;
  for (const o of pending.values()) {
    free -= txFee;
    if (o.side === "buy") free -= Number(o.quote_lamports);
  }
  return free;
}

function pendingFor(mint: string): boolean {
  for (const o of pending.values()) if (o.mint === mint) return true;
  return false;
}

function committedCount(): number {
  const s = new Set<string>(positions.keys());
  for (const o of pending.values()) if (o.side === "buy") s.add(o.mint);
  return s.size;
}

function makeOrder(side: "buy" | "sell", mint: string, amount: number | bigint): Order {
  const o: Order = {
    side, client_id: `o${nextId++}`, mint,
    max_slippage_bps: side === "buy" ? P.buySlippageBps : P.sellSlippageBps,
  };
  if (side === "buy") o.quote_lamports = String(Math.floor(amount as number));
  else o.token_amount = String(amount);
  pending.set(o.client_id, o);
  return o;
}

function decide(batch: any): Order[] {
  const slot: number = batch.slot;
  curSlot = slot;
  if (firstSlot < 0) firstSlot = slot;
  const orders: Order[] = [];
  const touched: string[] = [];

  cash = Number(batch.account.cash_lamports);
  positions = new Map();
  for (const p of batch.account.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens > 0n) positions.set(p.mint, { tokens, cost: Number(p.cost_lamports) });
  }

  for (const f of batch.fills ?? []) {
    pending.delete(f.client_id);
    if (f.status === "filled" && f.side === "buy") {
      traded.add(f.mint);
      const m = mints.get(f.mint);
      const prev = meta.get(f.mint);
      if (!prev) {
        meta.set(f.mint, {
          entrySlot: f.slot, entryPrice: m ? m.price : 0,
          peak: m ? m.price : 0, lastBuySlot: f.slot, partialDone: false,
        });
      } else {
        // Pyramid fill: blend the entry price by token amounts. The account
        // in this batch already includes the new tokens.
        const held = positions.get(f.mint);
        const added = Number(f.token_amount ?? 0);
        if (m && held && added > 0 && Number(held.tokens) > added) {
          const old = Number(held.tokens) - added;
          prev.entryPrice = (prev.entryPrice * old + m.price * added) / (old + added);
        }
        prev.lastBuySlot = f.slot;
      }
    }
  }
  for (const mint of [...meta.keys()]) {
    if (!positions.has(mint) && !pendingFor(mint)) meta.delete(mint);
  }

  for (const mark of batch.marks ?? []) {
    const m = mints.get(mark.mint) ?? newMint(mark.mint, mark.slot);
    m.vQuote = Number(mark.virtual_quote_reserves);
    m.vToken = Number(mark.virtual_token_reserves);
    m.realQuote = Number(mark.real_quote_reserves);
    if (m.vToken > 0) m.price = m.vQuote / m.vToken;
    m.peak = Math.max(m.peak, m.price);
  }

  for (const e of batch.events ?? []) {
    const m = mints.get(e.mint) ?? newMint(e.mint, e.slot);
    touched.push(e.mint);
    if (e.event === "CreateEvent") {
      m.createdSlot = e.slot;
      m.creator = e.creator ?? "";
      m.vQuote = Number(e.virtual_quote_reserves);
      m.vToken = Number(e.virtual_token_reserves);
      m.realQuote = 0;
      m.price = m.vQuote / m.vToken;
      m.createPrice = m.price;
      m.peak = m.price;
    } else if (e.event === "TradeEvent") {
      m.vQuote = Number(e.virtual_quote_reserves);
      m.vToken = Number(e.virtual_token_reserves);
      m.realQuote = Number(e.real_quote_reserves);
      m.price = m.vQuote / m.vToken;
      m.peak = Math.max(m.peak, m.price);
      m.trades++;
      m.lastSlot = e.slot;
      const amt = Number(e.quote_amount);
      if (e.is_buy) {
        m.buyers.add(e.user);
        m.flow.push([e.slot, amt, 0]);
        m.buyVol += amt;
        m.maxBuy = Math.max(m.maxBuy, amt);
      } else {
        m.flow.push([e.slot, 0, amt]);
        m.sellVol += amt;
        if (e.user === m.creator) m.creatorSold = true;
        if (amt >= P.bigSell * SOL) m.bigSellSlot = e.slot;
      }
      m.hist.push([e.slot, m.price]);
    } else if (e.event === "CompleteEvent") {
      m.complete = true;
    }
  }
  for (const mint of new Set(touched)) prune(mints.get(mint)!, slot);
  for (const mint of positions.keys()) {
    const m = mints.get(mint);
    if (m) prune(m, slot);
  }

  // Exits and pyramiding for held positions, checked every batch.
  for (const [mint, pos] of positions) {
    if (orders.length >= caps.max_orders_per_batch) break;
    const m = mints.get(mint);
    if (!m || m.complete || pendingFor(mint)) continue;
    let pm = meta.get(mint);
    if (!pm) {
      pm = { entrySlot: slot, entryPrice: m.price, peak: m.price, lastBuySlot: slot, partialDone: false };
      meta.set(mint, pm);
    }
    pm.peak = Math.max(pm.peak, m.price);
    // Spot price at fill time, so returns are comparable with the curve price;
    // account cost per token (which carries fees) is only a fallback.
    const avgCost = pos.cost / Number(pos.tokens) / 1.0125;
    const entryPrice = pm.entryPrice > 0 ? pm.entryPrice : avgCost;
    const ret = entryPrice > 0 ? m.price / entryPrice - 1 : 0;
    const hold = slot - pm.entrySlot;
    let exit = false;
    let frac = 1;
    if (ret >= P.takeProfit) exit = true;
    else if (ret <= -P.stopLoss) exit = true;
    else if (pm.peak / entryPrice - 1 >= P.trailArm && m.price / pm.peak - 1 <= -P.trail) exit = true;
    else if (hold >= P.maxHold) exit = true;
    else if (slot - m.lastSlot >= P.dead && ret < P.deadRet) exit = true;
    else if (hold >= P.minHold && m.sellVol > P.flowExit * Math.max(m.buyVol, 1) && ret < P.flowExitRet) exit = true;
    else if (hold >= P.stall && ret < P.stallRet) exit = true;
    else if (!pm.partialDone && ret >= P.partialTp) { exit = true; frac = P.partialFrac; }
    if (exit) {
      const tokens = frac >= 1 ? pos.tokens : (pos.tokens * BigInt(Math.round(frac * 10000))) / 10000n;
      if (tokens > 0n) {
        if (frac < 1) pm.partialDone = true;
        orders.push(makeOrder("sell", mint, tokens));
      }
      continue;
    }
    if (
      P.addStake > 0 && ret >= P.addMinRet && slot - pm.lastBuySlot >= P.addInterval &&
      pos.cost < P.maxCost * SOL && m.realQuote >= P.addRMin * SOL &&
      m.sellVol <= P.maxSellRatio * Math.max(m.buyVol, 1)
    ) {
      const cap = Math.floor((m.realQuote * caps.max_order_bps_of_real_reserve) / 10000);
      let amt = Math.min(cap, P.addStake * SOL, P.maxCost * SOL - pos.cost);
      amt = Math.min(amt, freeCash() - txFee);
      if (amt >= P.minBuy * SOL) orders.push(makeOrder("buy", mint, amt));
    }
  }

  // Entries: score this batch's touched coins, take the strongest first.
  const cands: Array<[number, string]> = [];
  for (const mint of new Set(touched)) {
    const m = mints.get(mint)!;
    if (positions.has(mint) || m.complete || traded.has(mint) || pendingFor(mint)) continue;
    const age = slot - m.createdSlot;
    if (age > P.maxAge || age < P.minAge) continue;
    const r = m.realQuote / SOL;
    if (r < P.rMin || r > P.rMax) continue;
    if (m.trades < P.minTrades || m.buyers.size < P.minBuyers) continue;
    if (P.noCreatorSell && m.creatorSold) continue;
    if (slot - m.bigSellSlot < P.bigSellCool) continue;
    const bv = m.buyVol / SOL;
    const sv = m.sellVol / SOL;
    if (bv < P.minBuyVol) continue;
    if (sv > P.maxSellRatio * bv) continue;
    if (m.histHead >= m.hist.length) continue;
    const mom = m.price / m.hist[m.histHead][1] - 1;
    if (mom < P.momMin || mom > P.momMax) continue;
    const vsCreate = m.price / m.createPrice - 1;
    if (vsCreate > P.vsCreateMax || vsCreate < P.vsCreateMin) continue;
    if (m.price / m.peak - 1 < -P.maxDrawdownFromPeak) continue;
    if (m.maxBuy > P.maxSingleBuy * SOL) continue;
    const score = (bv / (sv + 0.05)) * (1 + Math.max(mom, 0));
    cands.push([score, mint]);
  }
  cands.sort((a, b) => b[0] - a[0] || (a[1] < b[1] ? -1 : 1));
  for (const [, mint] of cands) {
    if (orders.length >= caps.max_orders_per_batch) break;
    if (committedCount() >= caps.max_open_positions) break;
    const m = mints.get(mint)!;
    const cap = Math.floor((m.realQuote * caps.max_order_bps_of_real_reserve) / 10000);
    let amt = Math.min(cap, P.stake * SOL);
    amt = Math.min(amt, freeCash() - txFee);
    if (amt < P.minBuy * SOL) continue;
    orders.push(makeOrder("buy", mint, amt));
  }

  // Guardrail insurance: the bar needs round trips on at least 20 coins, and
  // a quiet final window may not offer enough strict setups. If the pace of
  // coins traded falls behind one per 3500 slots, take one relaxed setup at
  // minimum size; the same exit rules manage it.
  const expected = (slot - firstSlot) / 3500;
  const behind = expected - (traded.size + committedCount());
  if (
    behind >= 1.5 && slot - lastFillerSlot >= 1200 &&
    orders.length < caps.max_orders_per_batch &&
    committedCount() < caps.max_open_positions
  ) {
    const relaxed: Array<[number, string]> = [];
    for (const mint of new Set(touched)) {
      const m = mints.get(mint)!;
      if (positions.has(mint) || m.complete || traded.has(mint) || pendingFor(mint)) continue;
      if (slot - m.createdSlot > 2800) continue;
      const r = m.realQuote / SOL;
      if (r < 1 || r > 30) continue;
      if (m.trades < 4 || m.buyers.size < 3) continue;
      const bv = m.buyVol / SOL;
      const sv = m.sellVol / SOL;
      if (bv < 0.15 || sv > 0.8 * bv) continue;
      if (m.histHead >= m.hist.length) continue;
      const mom = m.price / m.hist[m.histHead][1] - 1;
      if (mom < -0.1 || mom > 1.8) continue;
      if (m.price / m.createPrice - 1 > 2.5) continue;
      if (m.price / m.peak - 1 < -0.2) continue;
      relaxed.push([(bv / (sv + 0.05)) * (1 + Math.max(mom, 0)), mint]);
    }
    relaxed.sort((a, b) => b[0] - a[0] || (a[1] < b[1] ? -1 : 1));
    for (const [, mint] of relaxed) {
      const m = mints.get(mint)!;
      const cap = Math.floor((m.realQuote * caps.max_order_bps_of_real_reserve) / 10000);
      let amt = Math.min(cap, 0.012 * SOL);
      amt = Math.min(amt, freeCash() - txFee);
      if (amt < P.minBuy * SOL) continue;
      orders.push(makeOrder("buy", mint, amt));
      lastFillerSlot = slot;
      break;
    }
  }
  return orders;
}

let buffer = "";
process.stdin.setEncoding("utf8");
process.stdin.on("data", (chunk: string) => {
  buffer += chunk;
  let idx: number;
  while ((idx = buffer.indexOf("\n")) >= 0) {
    const line = buffer.slice(0, idx).trim();
    buffer = buffer.slice(idx + 1);
    if (!line) continue;
    const msg = JSON.parse(line);
    if (msg.type === "hello") {
      caps = msg.caps;
      txFee = Number(msg.fees.base_fee_lamports) + Number(msg.fees.priority_fee_lamports);
      cash = Number(msg.capital.lamports);
    } else if (msg.type === "batch") {
      const orders = decide(msg);
      process.stdout.write(JSON.stringify({ type: "reply", seq: msg.seq, orders }) + "\n");
    } else if (msg.type === "done") {
      process.exit(0);
    }
  }
});
