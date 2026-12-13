#!/usr/bin/env node
// A stand-in for `verify --json` in run.test.mjs: it reads the instrumented
// Counter.sol fixture and proves what the real calculus proves of it.
import {readFileSync} from 'node:fs';
const src = readFileSync(process.argv[2], 'utf8');
const inv = (src.match(/^\/\/\/ @custom:key invariant (.*)$/m) ?? [])[1];
const req = [...src.matchAll(/@custom:key requires (.*)$/gm)].map(m => m[1].trim());
const contradictory = req.includes('z == 2') && (inv === 'z == 1' || req.includes('z == 1'));
const results = [];
const row = (fn, ok) => results.push({function: fn, status: ok ? 'proved' : 'pending'});
if (/^\s*constructor\b/m.test(src)) row('constructor', inv === undefined || ['true', 'x == y', 'z == 1'].includes(inv));
for (const fn of ['copy', 'set']) row(fn, true);
row('poke', inv === undefined || inv !== 'z == 1' || contradictory);
if (/function broken/.test(src)) row('broken', false);
row('spin', true);
console.log(JSON.stringify({schemaVersion: 1, results, errors: []}));
