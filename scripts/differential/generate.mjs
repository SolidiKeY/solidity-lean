#!/usr/bin/env node
import {generate as arithmetic} from './families/arithmetic.mjs';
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

/** Deterministic reductions over the family's structured program. Type widths
 * are not literals: only initializer values and explicit numeric expressions
 * are reduced. Each accepted step must strictly lower this finite measure. */
export function literalReductions(value) {
  const n = BigInt(value), magnitude = n < 0n ? -n : n;
  return [...new Set([0n, 1n, -1n, n / 2n])]
    .filter(v => (v < 0n ? -v : v) < magnitude).map(String);
}

/** Delta-debug statements, then literals, to a fixed point. Minimal means
 * 1-minimal under statement deletion and literalReductions, not globally
 * shortest or necessarily cause-preserving. The oracle must rerun both sides;
 * refusal, timeout and compile/import failure must never return mismatch. */
export async function minimize(record, evaluate, render) {
  let best = render(record), observation = await evaluate(best), attempts = 1;
  let unresolved = 0;
  if (observation.status !== 'mismatch') throw Error('shrinking requires a reproduced mismatch');
  async function accept(candidate) {
    const actual = await evaluate(candidate); attempts++;
    if (!['agree', 'mismatch', 'invalid', 'blocked'].includes(actual.status))
      throw Error('unknown shrink oracle status');
    if (actual.status === 'blocked') unresolved++;
    if (actual.status !== 'mismatch') return false;
    best = candidate; observation = actual; return true;
  }
  let changed;
  do {
    changed = false;
    unresolved = 0;
    let granularity = 2;
    while (best.statements.length) {
      const length = best.statements.length;
      const chunk = Math.ceil(length / granularity);
      let reduced = false;
      for (let start = 0; start < length; start += chunk) {
        const statements = best.statements.filter((_, i) => i < start || i >= start + chunk);
        if (await accept(render({...best, statements}))) {
          changed = reduced = true;
          granularity = Math.max(2, granularity - 1);
          break;
        }
      }
      if (reduced) continue;
      if (granularity >= length) break;
      granularity = Math.min(length, granularity * 2);
    }
    for (const field of ['a', 'b']) {
      for (const value of literalReductions(best[field])) {
        if (await accept(render({...best, [field]:value}))) { changed = true; break; }
      }
    }
    for (let i = 0; i < best.statements.length; i++) {
      // Generated expression literals occur directly inside cast parentheses.
      // Matching does not touch int8/uint256 type tokens or statement structure.
      const matches = [...best.statements[i].matchAll(/\((-?\d+)\)/g)];
      let reduced = false;
      for (const match of matches) {
        for (const value of literalReductions(match[1])) {
          const statements = [...best.statements], s = statements[i];
          statements[i] = s.slice(0, match.index + 1) + value + s.slice(match.index + 1 + match[1].length);
          if (await accept(render({...best, statements}))) { changed = reduced = true; break; }
        }
        if (reduced) break;
      }
    }
  } while (changed);
  return {record:best, observation, attempts, complete:unresolved === 0, unresolved,
    minimality:unresolved ? 'incomplete: unresolved reductions in final pass' :'fixed point: statement deletion and strictly smaller literal reductions; any mismatch cause'};
}
