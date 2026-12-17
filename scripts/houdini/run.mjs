#!/usr/bin/env node
/**
 * Houdini over Solidity sources: keep only the inductive invariant candidates.
 *
 *   node scripts/houdini/run.mjs FILE.sol --contract NAME
 *        [--candidates FILE.json | --natspec] [--rounds N] [--timeout DURATION]
 *        [--verify CMD] [--allow-unchecked] [-- VERIFY-OPTION...]
 *
 * Candidates: a JSON list (`--candidates`) of contract invariants, each a
 * string (`"x == y"` or a NatSpec line `/// @custom:key invariant x == y`) or
 * `{"text": "i <= n", "loop": LINE}` for an invariant of the loop at the
 * 1-based LINE; or, with `--natspec`, the contract's own `@custom:key
 * invariant` lines.
 *
 * A set of candidates is checked by `verify` on a copy of FILE whose
 * contract invariants are exactly the set's contract candidates, written as
 * `@custom:key invariant` lines on the contract (read against the storage),
 * and whose loops carry exactly the set's loop candidates.  Nothing else in
 * FILE changes (but an empty constructor, the deployment's own, where the
 * contract has none).  `verify` then owes, for the constructor, the set
 * established, and for every function, the set preserved from the set: the
 * set is inductive when every row is proved and every entry point has a row
 * (the constructor, `receive`, `fallback` and every function not `internal`
 * or `private`).
 *
 * Each round checks the kept set.  If it is inductive, it is the result
 * (`fixpoint`).  Otherwise each kept candidate is checked alone and those
 * that fail alone are dropped; if none does, the last kept candidate is
 * dropped (a conjunction no single candidate explains).  Soundness rests on
 * the last check alone: the result is a set `verify` proved inductive as a
 * whole.  The dropping is a heuristic (complete for candidates each inductive
 * alone).  At most `--rounds` rounds (default: one per candidate, plus one);
 * `--timeout` bounds each `verify` call.  Only with `--allow-unchecked` (off
 * by default) is a row that fails already with no candidate ignored; its
 * function is listed under `unchecked`, and nothing is checked against it.
 * The copy is written beside FILE, so its relative imports resolve; options
 * after `--` (`--solkey DIR`, `--soljson DIR`, `--no-build`) go to `verify`,
 * but never `--function` or `--contract`.
 *
 * Prints {kept, dropped: [{candidate, round, row}], unchecked, rounds,
 * fixpoint}; `kept` is null when the rounds run out first (the candidates left
 * are under `remaining`, not shown inductive) or when even the empty set fails
 * (`row` names the failing obligation).  Refused: a contract that inherits
 * (its bases' clauses would be assumed too), one whose `contract` does not
 * start its line, and invariant clauses not on `///` lines of the contract or
 * its loops.  The Lean statement of the
 * filter and its soundness: `Solidity.Houdini.filter_inductive`
 * (Solidity/Tools/Houdini.lean).
 */
import {readFileSync, writeFileSync, rmSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {join, resolve, dirname, basename} from 'node:path';
import {fileURLToPath} from 'node:url';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const NATSPEC = /^\s*\/\/\/\s*@custom:key\s+invariant\s+(.*\S)\s*$/;

/** A candidate as {text, loop?}: a NatSpec line or an expression. */
export function candidate(c) {
  if (typeof c === 'string') {
    const m = c.match(NATSPEC);
    return {text: (m ? m[1] : c).trim()};
  }
  if (c && typeof c.text === 'string' && (c.loop === undefined || Number.isSafeInteger(c.loop)))
    return c.loop === undefined ? {text: c.text.trim()} : {text: c.text.trim(), loop: c.loop};
  throw new Error('a candidate is a string or {"text": STRING, "loop"?: LINE}');
}

/**
 * The filter: `check(set)` returns the failed rows of the candidate set
 * `set` ([] when it is inductive).  The result is a set `check` accepted.
 */
export function houdini(candidates, check, rounds = candidates.length + 1) {
  let kept = [...candidates];
  const dropped = [];
  const alone = new Map();
  for (let round = 1; round <= rounds; round++) {
    const rows = check(kept);
    if (!rows.length) return {kept, dropped, rounds: round, fixpoint: true};
    // Even no candidate fails: the contract has an obligation that fails anyway.
    if (!kept.length) return {kept: null, remaining: [], dropped, rounds: round, fixpoint: false, row: rows[0]};
    const next = kept.filter(c => {
      if (!alone.has(c)) alone.set(c, check([c]));
      const own = alone.get(c);
      if (own.length) dropped.push({candidate: c, round, row: own[0]});
      return !own.length;
    });
    if (next.length === kept.length) {
      dropped.push({candidate: kept[kept.length - 1], round, row: rows[0]});
      next.pop();
    }
    kept = next;
  }
  return {kept: null, remaining: kept, dropped, rounds, fixpoint: false};
}

/** The source with comments blanked, its line breaks kept: what structure is read from. */
function code(source) {
  return source.replace(/\/\*[\s\S]*?(\*\/|$)|\/\/[^\n]*|"(\\.|[^"\\\n])*"|'(\\.|[^'\\\n])*'/g,
    m => /^["']/.test(m) ? m[0] + ' '.repeat(m.length - 2) + m[0] : m.replace(/[^\n]/g, ' '));
}

/** The span [open, close] of the body of `contract NAME`, comments blanked in `lines`. */
function contractBody(lines, name) {
  const start = lines.findIndex(l => new RegExp(`^\\s*(abstract\\s+)?contract\\s+${name}\\b`).test(l));
  if (start < 0) throw new Error(`no contract ${name}`);
  let depth = 0, opened = false;
  for (let i = start; i < lines.length; i++) {
    for (const ch of lines[i]) {
      if (ch === '{') { depth++; opened = true; }
      else if (ch === '}') depth--;
    }
    if (opened && depth === 0) return {start, end: i};
  }
  throw new Error(`unterminated contract ${name}`);
}

/** The contract's own `@custom:key invariant` lines. */
export function natspecCandidates(source, name) {
  const lines = source.split('\n');
  const {start} = contractBody(code(source).split('\n'), name);
  const out = [];
  for (let i = start - 1; i >= 0 && /^\s*\/\/\//.test(lines[i]); i--) {
    const m = lines[i].match(NATSPEC);
    if (m) out.unshift({text: m[1]});
  }
  return out;
}

/**
 * FILE with exactly the candidates `set` as invariants: the contract ones on
 * the contract, the loop ones on their loops; an empty constructor where the
 * contract has none.  No function is changed.
 */
export function instrument(source, name, set) {
  const lines = source.split('\n'), blank = code(source).split('\n');
  const {start, end} = contractBody(blank, name);
  if (!new RegExp(`^\\s*(abstract\\s+)?contract\\s+${name}\\b`).test(lines[start]))
    throw new Error(`contract ${name} must start its line, with no comment before it`);
  let head = '';
  for (let i = start; i <= end && !head.includes('{'); i++) head += ' ' + blank[i];
  // A base contract's clauses would be assumed beside the set.
  if (/\bis\b/.test(head.split('{')[0])) throw new Error(`contract ${name} inherits: not supported`);
  const edits = [];  // [line index, text to insert before it]
  const removed = new Set();
  const dropDocs = i => {
    for (let j = i - 1; j >= 0 && /^\s*\/\/\//.test(lines[j]); j--) if (NATSPEC.test(lines[j])) removed.add(j);
  };
  dropDocs(start);
  for (let i = start + 1; i < end; i++) if (/^\s*(for|while|do)\b/.test(blank[i])) dropDocs(i);
  for (const c of set) {
    if (c.loop === undefined) { edits.push([start, `/// @custom:key invariant ${c.text}`]); continue; }
    const i = c.loop - 1;
    if (i <= start || i >= end) throw new Error(`line ${c.loop} is not in contract ${name}`);
    if (!/^\s*(for|while|do)\b/.test(lines[i])) throw new Error(`line ${c.loop} does not start a loop`);
    edits.push([i, `${lines[i].match(/^\s*/)[0]}/// @custom:key invariant ${c.text}`]);
  }
  if (!blank.slice(start + 1, end).some(l => /^\s*constructor\b/.test(l))) {
    let brace = start;
    while (brace < end && !blank[brace].includes('{')) brace++;
    if (!/\{\s*$/.test(blank[brace])) throw new Error(`end the line of contract ${name}'s opening brace there`);
    edits.push([brace + 1, '    constructor() {}']);
  }
  const out = [];
  lines.forEach((line, i) => {
    for (const [at, text] of edits) if (at === i) out.push(text);
    if (!removed.has(i)) out.push(line);
  });
  const text = out.join('\n');
  // Exactly the set's invariants: one written elsewhere (a `/** */` block, a
  // base contract in FILE) would be assumed beside them.
  const joined = text.replace(/\n\s*(\/\/\/|\*(?!\/))/g, ' ');
  if ((joined.match(/@custom:key\s+invariant\b/g) ?? []).length !== set.length)
    throw new Error('FILE holds @custom:key invariant clauses this script does not manage; move them to /// lines on the contract or its loops');
  return text;
}

/** Rows of a `verify --json` run of `source`, or one row for a failed run. */
export function verifyRows(source, file, name, options) {
  // Beside FILE, so that its relative imports resolve as they do from FILE.
  const path = join(dirname(file), `.houdini-${process.pid}-${Math.random().toString(36).slice(2)}-${basename(file)}`);
  try {
    writeFileSync(path, source);
    const [cmd, ...pre] = (options.verify ?? `node ${join(root, 'scripts/verify.mjs')}`).split(' ');
    const args = [...pre, path, '--mode', 'certified', '--json', '--contract', name];
    if (options.timeout) args.push('--timeout', options.timeout);
    args.push(...(options.verifyArgs ?? []));
    const r = spawnSync(cmd, args, {encoding: 'utf8', maxBuffer: 1 << 28});
    let report;
    try { report = JSON.parse(r.stdout); }
    catch { return [{function: null, status: 'error', reason: (r.stderr || r.error?.message || 'no report').trim()}]; }
    const rows = (report.results ?? []).map(row => ({function: row.function ?? null, status: row.status,
      ...(row.reason ? {reason: row.reason} : {}), ...(row.range ? {line: row.range.start.line + 1} : {})}));
    for (const e of report.errors ?? []) rows.push({function: null, status: 'error', reason: e.reason});
    return rows;
  } finally { rmSync(path, {force: true}); }
}

const key = row => `${row.function}\u0000${row.status}\u0000${row.reason ?? ''}`;

/** The rows that fail a set: every unproved row, and every entry point with no row. */
export function failures(rows, baseline = new Set(), expected = ['constructor']) {
  const out = rows.filter(r => r.status !== 'proved' && !baseline.has(key(r)));
  for (const f of expected) if (!rows.some(r => r.function === f)) out.push({function: f, status: 'missing'});
  return out;
}

/** The entry points of `contract NAME`, by name: the constructor, `receive`,
`fallback` and every function not `internal` or `private`. */
export function obligations(source, name) {
  const lines = code(source).split('\n');
  const {start, end} = contractBody(lines, name);
  const body = lines.slice(start, end + 1).join('\n');
  const out = ['constructor'];
  for (const m of body.matchAll(/\b(?:function\s+([A-Za-z_$][\w$]*)|(receive|fallback))\s*\(([^{;]*)/g)) {
    const f = m[2] ?? (/\b(internal|private)\b/.test(m[3]) ? null : m[1]);
    if (f && !out.includes(f)) out.push(f);
  }
  return out;
}

/** Houdini on FILE: candidate sets checked with `verify`. */
export function run(file, name, candidates, options = {}) {
  const source = readFileSync(file, 'utf8');
  const expected = obligations(source, name);
  let failing = [];
  if (options.allowUnchecked) {
    failing = verifyRows(instrument(source, name, []), file, name, options).filter(r => r.status !== 'proved');
    const broken = failing.find(r => r.function === null);
    if (broken) throw new Error('verify fails with no candidate: ' + broken.reason);
  }
  const baseline = new Set(failing.map(key));
  const check = set => failures(verifyRows(instrument(source, name, set), file, name, options), baseline, expected);
  const result = houdini(candidates, check, options.rounds ?? candidates.length + 1);
  return {...result, unchecked: [...new Set(failing.map(r => r.function))]};
}

export function main(argv) {
  const opts = {}; const paths = [];
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--') {
      opts.verifyArgs = argv.slice(i + 1);
      // Every entry point must be checked: selecting rows would skip obligations.
      const bad = opts.verifyArgs.find(x => ['--function', '--contract'].includes(x));
      if (bad) throw new Error(`${bad} cannot be passed to verify: every function's obligation is checked`);
      break;
    }
    if (a === '--natspec') opts.natspec = true;
    else if (a === '--allow-unchecked') opts.allowUnchecked = true;
    else if (['--contract', '--candidates', '--rounds', '--timeout', '--verify'].includes(a)) {
      if (argv[i + 1] === undefined) throw new Error(`${a} needs a value`);
      opts[a.slice(2)] = argv[++i];
    } else if (a.startsWith('-')) throw new Error(`unknown option ${a}`);
    else paths.push(a);
  }
  if (paths.length !== 1 || !opts.contract || (!opts.natspec === !opts.candidates))
    throw new Error('usage: run.mjs FILE.sol --contract NAME (--candidates FILE.json | --natspec) [--rounds N] [--timeout DURATION] [--verify CMD] [--allow-unchecked]');
  const file = resolve(paths[0]);
  const cands = opts.natspec ? natspecCandidates(readFileSync(file, 'utf8'), opts.contract)
    : JSON.parse(readFileSync(opts.candidates, 'utf8')).map(candidate);
  const rounds = opts.rounds === undefined ? undefined : Number(opts.rounds);
  if (rounds !== undefined && !(Number.isSafeInteger(rounds) && rounds > 0)) throw new Error('--rounds must be a positive integer');
  const result = run(file, opts.contract, cands, {rounds, timeout: opts.timeout, verify: opts.verify,
    verifyArgs: opts.verifyArgs, allowUnchecked: opts.allowUnchecked});
  console.log(JSON.stringify(result, null, 2));
  return result.fixpoint ? 0 : 1;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { process.exitCode = main(process.argv.slice(2)); }
  catch (e) { console.error('houdini: ' + e.message); process.exitCode = 2; }
}
