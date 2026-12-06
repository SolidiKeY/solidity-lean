#!/usr/bin/env node
import * as arithmetic from './families/arithmetic.mjs';
import * as storage from './families/storage.mjs';
import * as control from './families/control.mjs';
import * as abi from './families/abi.mjs';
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
const registry = Object.freeze({arithmetic, storage, control, abi});
// Keep the generator-only public registry compatible with existing callers.
export const families = Object.freeze(Object.fromEntries(
  Object.entries(registry).map(([name, family]) => [name, family.generate])));
export function familyExports(name) {
  if (!Object.hasOwn(registry, name)) throw Error(`unknown family: ${name}`);
  return registry[name];
}
export function renderFamily(record) {
  return familyExports(record.family).render(record);
}
export async function minimizeFamily(record, evaluate) {
  const family = familyExports(record.family);
  if (family.minimizeAbi) return family.minimizeAbi(record, evaluate);
  return minimize(record, evaluate, family.render, {narrowings:family.narrowings});
}
export function* generate(seed, count, {family = 'arithmetic', size = 3} = {}) {
  if (!Object.hasOwn(families, family)) throw Error(`unknown family: ${family}`);
  if (!Number.isSafeInteger(count) || count < 1) throw Error('count must be positive');
  const rng = seeded(seed);
  for (let index = 0; index < count; index++) yield {seed, index, ...families[family](rng, size)};
}

/** Deterministic reductions over the family's structured program. Type widths
 * are not literals: only initializer values and explicit numeric expressions
 * are reduced. Each candidate is strictly smaller in the order (magnitude,
 * negative): zero, units, half, lowest set bit cleared, then the sign dropped. */
const abs = n => n < 0n ? -n : n;
export function literalReductions(value) {
  const n = BigInt(value), magnitude = abs(n), low = magnitude & -magnitude;
  return [...new Set([0n, 1n, -1n, n / 2n, n < 0n ? n + low : n - low, magnitude])]
    .filter(v => abs(v) < magnitude || (abs(v) === magnitude && v > n)).map(String);
}

/** Delta-debug statements, then literals, to a fixed point. Minimal means
 * 1-minimal under statement deletion, removal of unchecked blocks (the body's
 * and single statements'), literalReductions and, when the family supplies
 * them, narrowing of the operand type; not globally shortest or necessarily cause-preserving. Binary searches
 * over shifts and cleared low bits only accelerate the literal descent: every
 * accepted program is a mismatch the oracle reported for that exact text. The
 * oracle must report an outcome of running both sides on the candidate (a
 * deterministic runner may reuse its own completed outcome for identical
 * text); refusal, timeout and compile/import failure must never return
 * mismatch. `options.narrowings(spec)` lists retyped specs, smallest first. */
export async function minimize(record, evaluate, render, {narrowings} = {}) {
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
  /** `read(spec)` is the literal's text (undefined once it is gone);
   * `write(spec, text)` is the re-rendered spec carrying the new literal. */
  async function reduceLiteral(read, write) {
    let any = false;
    const start = read(best);
    if (start === undefined) return false;
    const negative = BigInt(start) < 0n;
    for (const shape of [(m, k) => m >> k, (m, k) => (m >> k) << k]) {
      const magnitude = abs(BigInt(read(best)));
      let lo = 0, hi = magnitude.toString(2).length + 1;
      while (magnitude > 3n && hi - lo > 1) {
        const mid = (lo + hi) >> 1, value = shape(magnitude, BigInt(mid));
        if (value === abs(BigInt(read(best)))) lo = mid;
        else if (await accept(write(best, String(negative ? -value : value)))) { lo = mid; any = true; }
        else hi = mid;
      }
    }
    for (let stepped = true; stepped;) {
      stepped = false;
      for (const value of literalReductions(read(best)))
        if (await accept(write(best, value))) { stepped = any = true; break; }
    }
    return any;
  }
  // Generated expression literals occur directly inside cast parentheses.
  // Matching does not touch int8/uint256 type tokens or statement structure.
  const literals = statement => [...statement.matchAll(/\((-?\d+)\)/g)];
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
    if (best.unchecked && await accept(render({...best, unchecked:false}))) changed = true;
    for (let i = 0; i < best.statements.length; i++) {
      const inner = /^unchecked \{ (.*) \}$/.exec(best.statements[i]);
      if (inner && await accept(render({...best, statements:best.statements.with(i, inner[1])}))) changed = true;
    }
    for (const field of ['a', 'b'])
      if (await reduceLiteral(spec => spec[field], (spec, value) => render({...spec, [field]:value}))) changed = true;
    for (let i = 0; i < best.statements.length; i++) {
      for (let j = 0; j < literals(best.statements[i]).length; j++) {
        const write = (spec, value) => {
          const statements = [...spec.statements], s = statements[i], match = literals(s)[j];
          statements[i] = s.slice(0, match.index + 1) + value + s.slice(match.index + 1 + match[1].length);
          return render({...spec, statements});
        };
        if (await reduceLiteral(spec => literals(spec.statements[i] ?? '')[j]?.[1], write)) changed = true;
      }
    }
    for (const candidate of narrowings ? narrowings(best) : [])
      if (await accept(render(candidate))) { changed = true; break; }
  } while (changed);
  return {record:best, observation, attempts, complete:unresolved === 0, unresolved,
    minimality:unresolved ? 'incomplete: unresolved reductions in final pass' :
      `fixed point: statement deletion, unchecked removal${narrowings ? ', narrower operand types' : ''} and strictly smaller literal reductions; any mismatch cause`};
}
