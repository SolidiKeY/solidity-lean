#!/usr/bin/env node
import {generate as arithmetic, render} from './families/arithmetic.mjs';
/** Mulberry32: stable uint32 state, no dependence on host randomness. */
export function seeded(seed) {
  if (!Number.isSafeInteger(seed) || seed < 0 || seed > 0xffffffff) throw Error('seed must be uint32');
  let state = seed;
  const uint32 = () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t ^= t + Math.imul(t ^ (t >>> 7), 61 | t);
    return (t ^ (t >>> 14)) >>> 0;
  };
  return {uint32, int(n) {
    if (!Number.isSafeInteger(n) || n < 1 || n > 0x100000000) throw Error('invalid bound');
    const limit = Math.floor(0x100000000 / n) * n;
    let value; do { value = uint32(); } while (value >= limit);
    return value % n;
  }};
}
export const families = Object.freeze({arithmetic});
export function* generate(seed, count, {family = 'arithmetic', size = 3} = {}) {
  if (!Object.hasOwn(families, family)) throw Error(`unknown family: ${family}`);
  if (!Number.isSafeInteger(count) || count < 1) throw Error('count must be positive');
  const rng = seeded(seed);
  for (let index = 0; index < count; index++) yield {seed, index, ...families[family](rng, size)};
}

/** Strictly decreasing integer reductions. The fixed point is minimal under
 * these reductions and single-statement deletion, not globally minimal. */
export function smallerIntegers(text) {
  const n = BigInt(text), magnitude = n < 0n ? -n : n;
  return [...new Set(['0', n < 0n ? '-1' : '1', (n / 2n).toString()])]
    .filter(x => { const k = BigInt(x); return (k < 0n ? -k : k) < magnitude; });
}

/** The oracle must re-admit and execute BOTH sides for each candidate. Refusals,
 * compilation errors and timeouts never preserve a mismatch. Oracle exceptions
 * propagate so an interrupted reduction cannot be reported as complete. */
export async function minimize(record, observe) {
  if (record.family !== 'arithmetic') throw Error('no reducer for family: ' + record.family);
  let best = render(record), observation = await observe(best), attempts = 1, inconclusive = 0;
  if (observation.status !== 'mismatch') throw Error('reducer requires a confirmed mismatch');
  const accept = async spec => {
    const candidate = render(spec);
    const result = await observe(candidate); attempts++;
    if (result.status !== 'mismatch') {
      if (result.status !== 'agree' && result.status !== 'invalid') inconclusive++;
      return false;
    }
    best = candidate; observation = result; return true;
  };
  // Coarse delta debugging first, then repeat the full reduction relation until
  // stable: shrinking literals can enable deletion of an earlier statement.
  let changed = true;
  while (changed) {
    changed = false; inconclusive = 0;
    for (let chunk = Math.max(1, Math.ceil(best.statements.length / 2)); chunk >= 1;
         chunk = chunk === 1 ? 0 : Math.ceil(chunk / 2)) {
      for (let start = 0; start < best.statements.length;) {
        const statements = best.statements.filter((_, i) => i < start || i >= start + chunk);
        if (await accept({...best, statements})) changed = true;
        else start += chunk;
      }
    }
    for (const field of ['a', 'b']) {
      for (const value of smallerIntegers(best[field])) {
        if (await accept({...best, [field]:value})) { changed = true; break; }
      }
    }
    for (let i = 0; i < best.statements.length; i++) {
      // Word boundaries exclude width suffixes (uint256) and identifiers.
      const statement = best.statements[i];
      for (const match of statement.matchAll(/(?<![\w])[-]?[0-9]+\b/g)) {
        let accepted = false;
        for (const value of smallerIntegers(match[0])) {
          const statements = [...best.statements];
          statements[i] = statement.slice(0, match.index) + value + statement.slice(match.index + match[0].length);
          if (await accept({...best, statements})) { changed = true; accepted = true; break; }
        }
        if (accepted) break;
      }
    }
  }
  return {record:best, observation, attempts, complete:inconclusive === 0, inconclusive,
    minimality:'fixed point of statement deletion and magnitude-decreasing zero/unit/halving literal reductions'};
}
