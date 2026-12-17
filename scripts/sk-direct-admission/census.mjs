#!/usr/bin/env node
/**
 * Admission census of the direct/executable frontend over the SolKey corpus.
 *
 * Corpus: every public or external function (the ones the frontend selects)
 * of every contract in a SolKey checkout's `keyext.solidity.examples/contracts/**.sol`.
 * Each source goes through `scripts/solc-ast.mjs` (solc 0.8.38, the pin it
 * supports), then `Census.lean` runs `Solidity.Tools.DirectRuntime.check` in
 * listing mode once per function: `ready` is admitted, anything else is
 * refused, keyed by the frontend's own reason string, verbatim. A source solc
 * rejects counts as one refused row with reason `solc: compile error`.
 *
 * Measurement only: no admission is widened, nothing outside this directory
 * is written except the AST fixtures `.lake/sk-direct-admission/`.
 *
 * Usage: node scripts/sk-direct-admission/census.mjs [--solkey DIR] [--compiler-file F]
 *          [--update] [--list REASON] [--json] [--controls]
 *   (default)       print the census and compare it with baseline.json; exit 1 on any difference
 *   --controls      also run parser and retained-obligation regressions on the pinned fixtures
 *   --update        rewrite baseline.json from this run (the parent step, after widening)
 *   --list REASON   print the functions refused for REASON (or `admitted`), one per line
 *   --json          print the per-function rows as JSON lines instead
 *   --solkey        SolKey checkout (default SOLKEY_ROOT or ../solkey beside this repository)
 *   --compiler-file soljson-v0.8.38+commit.1835d247.js (default under the checkout's
 *                   keyext.solidity.core/build/soljson/; fetch it from binaries.soliditylang.org)
 */
import {compileFixture} from '../solc-ast.mjs';
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import {fileURLToPath} from 'node:url';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, '../..');
const baselinePath = path.join(here, 'baseline.json');
const COMPILER = 'soljson-v0.8.38+commit.1835d247.js';
const COMPILER_SHA256 = '6c74ffba0ea4cf9521e78b16052a98208770bb7677616de08ced239f4312d390';
const COMPILE_ERROR = 'solc: compile error';

const fail = message => { console.error('sk-direct-admission: ' + message); process.exit(2); };
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');

function parseArgs(argv) {
  const o = {solkey: process.env.SOLKEY_ROOT || path.resolve(root, '../solkey')};
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i], next = () => argv[++i] ?? fail(`${a} needs a value`);
    if (a === '--solkey') o.solkey = path.resolve(next());
    else if (a === '--compiler-file') o.compiler = path.resolve(next());
    else if (a === '--list') o.list = next();
    else if (a === '--controls') o.controls = true;
    else if (a === '--update') o.update = true;
    else if (a === '--json') o.json = true;
    else fail(`unknown argument ${a}`);
  }
  o.compiler ??= path.join(o.solkey, 'keyext.solidity.core/build/soljson', COMPILER);
  return o;
}

function sources(dir) {
  const out = [];
  const walk = d => {
    for (const e of fs.readdirSync(d, {withFileTypes: true}).sort((a, b) => a.name < b.name ? -1 : a.name > b.name ? 1 : 0)) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) walk(p); else if (e.name.endsWith('.sol')) out.push(p);
    }
  };
  walk(dir);
  return out;
}

/** Compile each source to its solc AST fixture, regenerating even on a warm run. */
function compile(files, examples, compiler, solkey) {
  const cache = path.join(root, '.lake/sk-direct-admission/ast');
  fs.mkdirSync(cache, {recursive: true});
  const fixtures = [], failed = [];
  for (const file of files) {
    const rel = path.relative(examples, file);
    const out = path.join(cache, sha256(rel) + '.json');
    try {
      compileFixture({quiet: true, args: ['--solkey', solkey, '--compiler-file', compiler,
        '--compiler-sha256', COMPILER_SHA256, '--source', file, '--out', out, '--no-wrapper']});
    } catch (error) {
      // A broken runner or missing compiler must never become a pinned refusal.
      if (!error.diagnostics?.some(d => d.severity === 'error')) throw error;
      failed.push(rel);
      continue;
    }
    fixtures.push({rel, out});
  }
  return {fixtures, failed};
}

function census(o) {
  const examples = path.join(o.solkey, 'keyext.solidity.examples');
  const dir = path.join(examples, 'contracts');
  if (!fs.existsSync(dir)) fail(`no SolKey corpus at ${dir} (pass --solkey or set SOLKEY_ROOT)`);
  if (!fs.existsSync(o.compiler) || sha256(fs.readFileSync(o.compiler)) !== COMPILER_SHA256)
    fail(`${o.compiler} missing or not sha256 ${COMPILER_SHA256}; fetch https://binaries.soliditylang.org/bin/${COMPILER}`);
  let solkeyCommit = 'unknown';
  try { solkeyCommit = execFileSync('git', ['-C', o.solkey, 'rev-parse', 'HEAD'], {encoding: 'utf8'}).trim(); } catch {}
  const {fixtures, failed} = compile(sources(dir), examples, o.compiler, o.solkey);
  const env = {...process.env, LEAN_NUM_THREADS: '1', PATH: `${os.homedir()}/.elan/bin:${process.env.PATH}`};
  const build = spawnSync('lake', ['build', 'Solidity.Tools.DirectRuntime'], {cwd: root, env, encoding: 'utf8', maxBuffer: 256 * 1024 ** 2});
  if (build.status !== 0) fail('lake build Solidity.Tools.DirectRuntime failed:\n' + build.stdout.slice(-2000) + build.stderr.slice(-2000));
  if (o.controls) {
    const cases = ['real-world/Mapping', 'solidikey/Counter', 'real-world/Enum'].map(name =>
      fixtures.find(f => f.rel === 'contracts/' + name + '.sol')?.out ?? fail('missing control ' + name));
    const controls = spawnSync('lake', ['env', 'lean', '-j1', '--tstack=131072', '--run',
      path.join(here, 'Controls.lean'), ...cases], {cwd: root, env, encoding: 'utf8'});
    if (controls.status !== 0) fail('controls failed: ' + controls.stdout + controls.stderr);
    process.stderr.write(controls.stdout);
  }
  const run = spawnSync('lake', ['env', 'lean', '-j1', '--tstack=131072', '--run', path.join(here, 'Census.lean'), ...fixtures.map(f => f.out)],
    {cwd: root, env, encoding: 'utf8', maxBuffer: 256 * 1024 ** 2});
  if (run.status !== 0) fail('Census.lean failed:\n' + run.stdout.slice(-2000) + run.stderr.slice(-2000));
  const relOf = new Map(fixtures.map(f => [f.out, f.rel]));
  const rows = run.stdout.split('\n').filter(Boolean).map(line => {
    const r = JSON.parse(line);
    const name = r.kind === 'function' ? r.function : r.kind;
    return {source: relOf.get(r.file), contract: r.contract, function: name, kind: r.kind,
      status: r.status, reason: r.reason};
  });
  for (const rel of failed) rows.push({source: rel, contract: '', function: '', kind: 'source', status: 'refused', reason: COMPILE_ERROR});
  const key = r => `${r.source}\t${r.contract}\t${r.function}`;
  rows.sort((a, b) => key(a) < key(b) ? -1 : key(a) > key(b) ? 1 : 0);
  const kinds = Object.create(null);
  for (const r of rows) kinds[r.kind] = (kinds[r.kind] ?? 0) + 1;
  const reasons = Object.create(null);
  for (const r of rows) if (r.status === 'refused') reasons[r.reason] = (reasons[r.reason] ?? 0) + 1;
  const sorted = Object.fromEntries(Object.entries(reasons).sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0)));
  const admitted = rows.filter(r => r.status === 'admitted').length;
  return {rows, summary: {corpus: 'keyext.solidity.examples/contracts', solkeyCommit, compiler: COMPILER,
    functions: rows.length, kinds, admitted, refused: rows.length - admitted, reasons: sorted}};
}

function diff(pin, now) {
  const out = [];
  for (const k of ['corpus', 'solkeyCommit', 'compiler', 'functions', 'admitted', 'refused'])
    if (pin[k] !== now[k]) out.push(`${k}: pinned ${JSON.stringify(pin[k])}, now ${JSON.stringify(now[k])}`);
  for (const k of [...new Set([...Object.keys(pin.kinds ?? {}), ...Object.keys(now.kinds)])].sort())
    if (pin.kinds?.[k] !== now.kinds[k]) out.push(`kind ${k}: pinned ${pin.kinds?.[k]}, now ${now.kinds[k]}`);
  for (const r of [...new Set([...Object.keys(pin.reasons ?? {}), ...Object.keys(now.reasons)])].sort())
    if ((pin.reasons?.[r] ?? 0) !== (now.reasons[r] ?? 0)) out.push(`reason ${JSON.stringify(r)}: pinned ${pin.reasons?.[r] ?? 0}, now ${now.reasons[r] ?? 0}`);
  return out;
}

const o = parseArgs(process.argv.slice(2));
const {rows, summary} = census(o);
if (o.json) { for (const r of rows) console.log(JSON.stringify(r)); process.exit(0); }
if (o.list !== undefined) {
  const hit = rows.filter(r => o.list === 'admitted' ? r.status === 'admitted' : r.status === 'refused' && r.reason === o.list);
  if (!hit.length) fail(`no function with reason ${JSON.stringify(o.list)}; reasons: ${Object.keys(summary.reasons).map(r => JSON.stringify(r)).join(', ')}`);
  for (const r of hit) console.log(`${r.source}\t${r.contract}\t${r.function}`);
  process.exit(0);
}
console.log(`corpus ${summary.corpus} @ ${summary.solkeyCommit} (${summary.compiler})`);
console.log(`rows ${summary.functions} ${JSON.stringify(summary.kinds)}  admitted ${summary.admitted}  refused ${summary.refused}`);
for (const [r, n] of Object.entries(summary.reasons)) console.log(`${String(n).padStart(5)}  ${r}`);
if (o.update) { fs.writeFileSync(baselinePath, JSON.stringify(summary, null, 2) + '\n'); console.log('baseline.json updated'); process.exit(0); }
if (!fs.existsSync(baselinePath)) fail('no baseline.json; run with --update');
const differences = diff(JSON.parse(fs.readFileSync(baselinePath, 'utf8')), summary);
if (differences.length) { console.log('DIFFERS from baseline.json (re-pin with --update after a deliberate change):'); for (const d of differences) console.log('  ' + d); process.exit(1); }
console.log('matches baseline.json');
