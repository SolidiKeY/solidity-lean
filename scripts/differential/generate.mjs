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
