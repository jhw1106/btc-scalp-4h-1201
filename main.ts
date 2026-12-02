// btc-scalp-4h-1201: a BTC 1-minute scalp bot for make.fun btc-race-4h-20261201-1000.
// Protocol: agent-fun/bars-replay/v1 (see kit protocol.schema.json).
//
// Strategy (written from scratch for this competition; backtested on the kit's
// 24h dev window with the harness fill model, which reproduced the kit baseline
// grades exactly):
//
//   * Core: buy 88% of cash on the first tradable bar and hold it. The dev
//     window rises overall, so a mostly-long core captures the drift; active
//     1-minute trading only destroys value through the ~26 bps round-trip
//     cost, so the core trades as little as possible. A catastrophic trailing
//     stop (5% below the running peak) exits everything on a crash, with
//     re-entry on a 1% recovery from the trough.
//   * Sleeve: a $110 mean-reversion oscillator that supplies the trade count
//     the race requires (>= 20 trades per 240 bars). It buys a $110 slice
//     when the trailing 4-bar return falls more than D bps below zero, and
//     sells a $110 slice when it rises more than D bps above zero; each open
//     sleeve closes when the move from its entry exceeds +25 bps, after 12
//     bars, or past a -40 bps stop. D is volatility-scaled: D =
//     clamp(1.0 * sd of 4-bar returns over the last 60 bars, 8, 25) bps, so
//     the sleeve keeps trading in quiet stretches and does not over-trade
//     in wild ones. One-bar returns on this pool are slightly positively
//     autocorrelated, but 4-bar dips do mean-revert a little, so the sleeve
//     roughly covers its own cost and the core keeps the PnL.
//
// Determinism: every decision is a pure function of the bars seen so far.
// No randomness, no wall clock, no environment, no files. Orders are sized
// in integer quote units (BigInt) and every fill is confirmed from the next
// batch's fills before the bot's state moves on, so a rejected order (warmup,
// after_end, ...) never corrupts the bookkeeping.

import { runBars } from './vendor/makefun-bars.ts';
import type { BarsState, Batch } from './vendor/makefun-bars.ts';

// --- tunables (from the dev-window backtest) -------------------------------
const CORE_FRACTION_NUM = 88n; // core buys 88% of cash, keeps the rest for the sleeve
const CORE_FRACTION_DEN = 100n;
const SLEEVE_NOTIONAL = 110_000_000n; // $110 in quote units (min notional is $100)
const MIN_NOTIONAL = 100_000_000n; // $100
const LOOKBACK = 4; // bars for the sleeve's trailing return
const VOL_WINDOW = 60; // bars for the rolling volatility estimate
const VOL_K_NUM = 1; // D = VOL_K * sd, clamped
const VOL_K_DEN = 1;
const D_MIN_BPS = 8;
const D_MAX_BPS = 25;
const EXIT_GAIN_BPS = 25;
const MAX_HOLD_BARS = 12;
const STOP_BPS = 40;
const CORE_STOP_BPS = 500; // catastrophic trailing stop, 5% below the peak
const CORE_REENTRY_BPS = 100; // re-enter 1% above the trough
const MAX_SLIPPAGE_BPS = 200;
const SYMBOL = 'CBBTC';

const QTY_SCALE = 8n; // CBBTC qty scale (from hello)
const PRICE_SCALE = 5n; // CBBTC price scale (from hello)

// --- small helpers ----------------------------------------------------------
function bpsMove(from: number, to: number): number {
  return Math.log(to / from) * 10000;
}

interface SleevePending {
  id: string;
  kind: 'buy' | 'sell';
}

class ScalpBot {
  private closes: number[] = [];
  private peak = 0;
  private trough = 0;
  private stopped = false;
  private coreBought = false;
  private corePendingId: string | null = null;
  private sleeve: 0 | 1 | -1 = 0; // +1 long a dip-buy, -1 short a rip-sell
  private sleeveEntry = 0; // entry price (USDC) of the open sleeve
  private sleeveBar = -1;
  private sleeveQty = 0n; // base units held for a +1 sleeve (0 for -1)
  private lastPriceRaw = 0n;
  private sleevePending: SleevePending | null = null;
  private orderCounter = 0;

  /** Base-unit quantity worth `notional` quote units at `priceRaw` (price scale units). */
  private qtyForNotional(notional: bigint, priceRaw: bigint): bigint {
    // value_quote_units = qty_raw * price_raw / 10^(qty_scale + price_scale - quote_scale)
    return (notional * 10n ** (QTY_SCALE + PRICE_SCALE - 6n)) / priceRaw;
  }

  private nextId(prefix: string): string {
    this.orderCounter += 1;
    return `${prefix}${this.orderCounter}`;
  }

  /** Rolling sd (bps) of LOOKBACK-bar log returns over the last VOL_WINDOW bars; 15 before enough history. */
  private volSd(): number {
    const n = this.closes.length;
    if (n < LOOKBACK + VOL_WINDOW + 1) return 15;
    const rs: number[] = [];
    for (let j = n - VOL_WINDOW; j < n; j++) {
      rs.push(Math.log(this.closes[j]! / this.closes[j - LOOKBACK]!) * 10000);
    }
    const m = rs.reduce((a, b) => a + b, 0) / rs.length;
    const v = rs.reduce((a, b) => a + (b - m) * (b - m), 0) / rs.length;
    return Math.sqrt(v);
  }

  private entryThresholdBps(): number {
    const d = (this.volSd() * VOL_K_NUM) / VOL_K_DEN;
    return Math.max(D_MIN_BPS, Math.min(D_MAX_BPS, d));
  }

  onBatch(state: BarsState, batch: Batch) {
    // 1. Confirm or clear pending orders from the fills this batch carries.
    for (const f of batch.fills) {
      if (this.corePendingId !== null && f.client_id === this.corePendingId) {
        this.corePendingId = null;
        if (f.status === 'filled') this.coreBought = true;
      }
      if (this.sleevePending !== null && f.client_id === this.sleevePending.id) {
        const kind = this.sleevePending.kind;
        this.sleevePending = null;
        if (f.status === 'filled') {
          if (kind === 'buy' && this.sleeve === 1) {
            this.sleeveQty = BigInt(f.qty);
          } else if (kind === 'sell' && this.sleeve === 1) {
            this.sleeve = 0;
            this.sleeveQty = 0n;
          } else if (kind === 'buy' && this.sleeve === -1) {
            this.sleeve = 0;
          } else if (kind === 'sell' && this.sleeve === -1) {
            // qty sold is remembered only as notional; nothing to store.
          }
        } else {
          // Rejected: the sleeve never opened (buy) or never closed (sell).
          if (kind === 'buy') this.sleeve = 0;
          // A rejected sell leaves the sleeve open; it retries next bar.
        }
      }
    }

    // 2. Record this bar's close.
    const bar = state.latest.get(SYMBOL);
    if (bar === undefined) return [];
    const priceRaw = BigInt(bar.c);
    const close = Number(priceRaw) / Number(10n ** PRICE_SCALE);
    this.closes.push(close);
    this.lastPriceRaw = priceRaw;
    const i = this.closes.length - 1;
    if (i === 0) {
      this.peak = close;
      this.trough = close;
    }

    if (state.warmingUp) return [];
    if (this.corePendingId !== null || this.sleevePending !== null) return [];

    const cash = state.cash;
    const pos = state.positions.get(SYMBOL);
    const qty = pos === undefined ? 0n : pos.qty;
    const posValUsdc = qty === 0n ? 0 : (Number(qty) / Number(10n ** QTY_SCALE)) * close;

    // 3. Catastrophic trailing stop on the whole position.
    if (qty > 0n) {
      this.peak = Math.max(this.peak, close);
      if (bpsMove(this.peak, close) < -CORE_STOP_BPS) {
        this.stopped = true;
        this.trough = close;
        this.coreBought = false;
        this.sleeve = 0;
        this.sleeveQty = 0n;
        const id = this.nextId('x');
        return [{ side: 'sell', symbol: SYMBOL, qty: qty.toString(), max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: id }];
      }
    } else {
      this.trough = Math.min(this.trough, close);
      if (this.stopped && bpsMove(this.trough, close) > CORE_REENTRY_BPS) {
        this.stopped = false;
        this.peak = close;
        this.trough = close;
      }
    }

    // 4. Core entry: first tradable bar, or re-entry after the stop's recovery.
    if (!this.coreBought && !this.stopped && qty === 0n && cash >= MIN_NOTIONAL) {
      const spend = cash >= 250_000_000n ? (cash * CORE_FRACTION_NUM) / CORE_FRACTION_DEN : cash;
      if (spend >= MIN_NOTIONAL) {
        const id = this.nextId('c');
        this.corePendingId = id;
        return [{ side: 'buy', symbol: SYMBOL, notional_quote_units: spend.toString(), max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: id }];
      }
    }
    if (i === 0) return [];

    // 5. Sleeve oscillator.
    const retN = i >= LOOKBACK ? bpsMove(this.closes[i - LOOKBACK]!, close) : 0;
    const d = this.entryThresholdBps();
    if (this.sleeve === 0) {
      if (retN < -d && cash >= SLEEVE_NOTIONAL) {
        this.sleeve = 1;
        this.sleeveEntry = close;
        this.sleeveBar = i;
        const id = this.nextId('s');
        this.sleevePending = { id, kind: 'buy' };
        return [{ side: 'buy', symbol: SYMBOL, notional_quote_units: SLEEVE_NOTIONAL.toString(), max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: id }];
      }
      if (retN > d && posValUsdc > 300) {
        this.sleeve = -1;
        this.sleeveEntry = close;
        this.sleeveBar = i;
        const sellQty = this.qtyForNotional(SLEEVE_NOTIONAL, this.lastPriceRaw);
        const id = this.nextId('s');
        this.sleevePending = { id, kind: 'sell' };
        return [{ side: 'sell', symbol: SYMBOL, qty: sellQty.toString(), max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: id }];
      }
      return [];
    }

    // Sleeve is open: exit on gain, timeout, or stop.
    const held = i - this.sleeveBar;
    const moveBps = this.sleeve === 1 ? bpsMove(this.sleeveEntry, close) : bpsMove(close, this.sleeveEntry);
    if (moveBps > EXIT_GAIN_BPS || held >= MAX_HOLD_BARS || moveBps < -STOP_BPS) {
      if (this.sleeve === 1) {
        // Sell the sleeve's own quantity; never below the $100 minimum.
        let q = this.sleeveQty;
        const minQty = this.qtyForNotional(MIN_NOTIONAL, this.lastPriceRaw) + 1n;
        if (q < minQty) q = minQty;
        if (q > qty) q = qty;
        if (q <= 0n) {
          this.sleeve = 0;
          this.sleeveQty = 0n;
          return [];
        }
        const id = this.nextId('s');
        this.sleevePending = { id, kind: 'sell' };
        return [{ side: 'sell', symbol: SYMBOL, qty: q.toString(), max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: id }];
      }
      // sleeve === -1: buy the slice back.
      const amount = cash >= SLEEVE_NOTIONAL ? SLEEVE_NOTIONAL : cash;
      if (amount < MIN_NOTIONAL) return [];
      const id = this.nextId('s');
      this.sleevePending = { id, kind: 'buy' };
      return [{ side: 'buy', symbol: SYMBOL, notional_quote_units: amount.toString(), max_slippage_bps: MAX_SLIPPAGE_BPS, client_id: id }];
    }
    return [];
  }
}

const bot = new ScalpBot();
await runBars({
  onBatch: (state, batch) => bot.onBatch(state, batch),
});
