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

/** Delta-debug statements, then reduce integer literals to a fixed point.
 * Only an explicit mismatch is retained: refusals and infrastructure failures
 * are not evidence. Minimality is local to single statement deletion and the
 * listed smaller literal candidates, not a global shortest-program claim.
 */
export async function minimize(record, observe) {
  let best = record;
  let observation = await observe(best);
  if (observation.status !== 'mismatch') throw Error('cannot shrink a non-mismatch');
  let attempts = 0;
  const accept = async spec => {
    const candidate = render(spec);
    const actual = await observe(candidate);
    attempts++;
    if (actual.status !== 'mismatch') return false;
    best = candidate;
    observation = actual;
    return true;
  };
  const smaller = text => {
    const n = BigInt(text), abs = v => v < 0n ? -v : v;
    return [...new Set([0n, 1n, -1n, n / 2n])]
      .filter(v => abs(v) < abs(n) && (n < 0n || v >= 0n)).map(String);
  };
  let changed;
  do {
    changed = false;
    // Coarse deletion catches jointly removable statements before the final
    // single-statement pass, including the empty body.
    for (let chunk = best.statements.length; chunk >= 1; chunk = Math.floor(chunk / 2)) {
      for (let start = 0; start < best.statements.length;) {
        const statements = best.statements.filter((_, i) => i < start || i >= start + chunk);
        if (await accept({...best, statements})) changed = true;
        else start += chunk;
      }
    }
    for (const field of ['a', 'b']) {
      for (const value of smaller(best[field])) {
        if (await accept({...best, [field]:value})) { changed = true; break; }
      }
    }
    for (let i = 0; i < best.statements.length; i++) {
      // Type widths (uint256) are identifiers, not integer literals.
      const literals = [...best.statements[i].matchAll(/(?<![A-Za-z0-9_])-?\d+\b/g)];
      for (const match of literals.reverse()) {
        for (const value of smaller(match[0])) {
          const statements = [...best.statements];
          statements[i] = statements[i].slice(0, match.index) + value + statements[i].slice(match.index + match[0].length);
          if (await accept({...best, statements})) { changed = true; break; }
        }
      }
    }
  } while (changed);
  return {record:best, observation, attempts,
    minimality:'fixed point: statement deletions and magnitude-reducing literals (0, 1, -1, half)'};
}
