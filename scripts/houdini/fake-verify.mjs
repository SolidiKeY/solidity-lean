#!/usr/bin/env node
// A stand-in for `verify --json` in run.test.mjs: it reads the instrumented
// Counter.sol fixture and proves what the real calculus proves of it, the
// contract invariants assumed and owed by every function.
import {readFileSync} from 'node:fs';
const src = readFileSync(process.argv[2], 'utf8');
const inv = [...src.matchAll(/^\/\/\/ @custom:key invariant (.*)$/gm)].map(m => m[1].trim());
const has = t => inv.includes(t);
const results = [];
const row = (fn, ok) => results.push({function: fn, status: ok ? 'proved' : 'pending'});
if (/^\s*constructor\b/m.test(src)) row('constructor', inv.every(t => ['x == y', 'z == 1'].includes(t)));
for (const fn of ['copy', 'set', 'spin']) row(fn, true);
row('poke', !has('z == 1') || has('z == 2'));
if (/function broken/.test(src)) row('broken', false);
console.log(JSON.stringify({schemaVersion: 1, results, errors: []}));
