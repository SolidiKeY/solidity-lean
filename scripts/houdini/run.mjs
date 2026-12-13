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
 * `{"text": "i <= n", "loop": LINE}` for a loop invariant of the loop at the
 * 1-based LINE; or, with `--natspec`, the contract's own `@custom:key
 * invariant` lines.  Each round checks every kept candidate `c` with `verify`
 * on a copy of FILE where `c` is the contract's only invariant (a loop
 * candidate: the loop's only invariant) and every other kept contract
 * candidate is a `requires` of each public or external function: the
 * constructor must establish `c` and every function must preserve it from
 * the kept conjunction.  A candidate is dropped when `verify` leaves any row
 * unproved, or reports no row for the constructor, `receive`, `fallback` or
 * a public or external function of the source (a contract with no constructor is given
 * an empty one, the deployment's own).  A kept candidate is not made a
 * `requires` of a function whose parameter list (comments removed) holds
 * one of its names, or whose list is not read whole: a parameter would
 * capture it, so the function assumes less.  `--function` and `--contract`
 * cannot be passed to `verify`.  Only with
 * `--allow-unchecked` (off by default) is a row that fails already with no
 * candidate ignored; its function is then listed under `unchecked`, and
 * nothing is checked against it.  Rounds repeat until none is dropped, at
 * most `--rounds` (default: one per candidate, plus one).  `--timeout` bounds
 * each `verify` call (one candidate's obligations in one round); the copy is
 * written beside FILE, so its relative imports resolve; options after `--`
 * (`--solkey DIR`, `--soljson DIR`, `--no-build`) go to `verify`.
 *
 * Prints {kept, dropped: [{candidate, round, row}], unchecked, rounds,
 * fixpoint}; `kept` is null when the rounds run out before the fixpoint (the
 * candidates left are then under `remaining`, not shown inductive).  The
 * filter is sound, not complete: a candidate `verify` does not prove in
 * time is dropped, and a loop candidate is checked alone.
 * The Lean statement of the same filter, and its soundness, is
 * `Solidity.Houdini.filter_inductive` (Solidity/Tools/Houdini.lean).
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
 * The filter: `check(c, kept)` returns the failed rows of candidate `c` when
 * the kept candidates are `kept` ([] when every obligation is proved).
 */
export function houdini(candidates, check, rounds = candidates.length + 1) {
  let kept = [...candidates];
  const dropped = [];
  for (let round = 1; round <= rounds; round++) {
    const next = [];
    for (const c of kept) {
      const rows = check(c, kept);
      if (rows.length) dropped.push({candidate: c, round, row: rows[0]});
      else next.push(c);
    }
    if (next.length === kept.length) return {kept, dropped, rounds: round, fixpoint: true};
    kept = next;
  }
  return {kept: null, remaining: kept, dropped, rounds, fixpoint: false};
}

/** The span [open, close] of the body of `contract NAME`. */
function contractBody(lines, name) {
  const start = lines.findIndex(l => new RegExp(`^\\s*(abstract\\s+)?contract\\s+${name}\\b`).test(l));
  if (start < 0) throw new Error(`no contract ${name}`);
  let depth = 0, opened = false;
  for (let i = start; i < lines.length; i++) {
    for (const ch of lines[i].replace(/\/\/.*$/, '')) {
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
  const {start} = contractBody(lines, name);
  const out = [];
  for (let i = start - 1; i >= 0 && /^\s*\/\/\//.test(lines[i]); i--) {
    const m = lines[i].match(NATSPEC);
    if (m) out.unshift({text: m[1]});
  }
  return out;
}

/** The function header from line `i`, comments removed, up to its body or `;`. */
function header(lines, i) {
  let text = '', code = '';
  for (let j = i; j < lines.length && !/[{;]/.test(code); j++) {
    text += '\n' + lines[j];
    code = text.replace(/\/\*[\s\S]*?(\*\/|$)/g, ' ').replace(/\/\/[^\n]*/g, ' ');
  }
  return code.split(/[{;]/)[0];
}

/** Whether the function header from line `i` is public or external. */
function exposed(lines, i) {
  return /\b(public|external)\b/.test(header(lines, i));
}

const idents = text => new Set(text.match(/[A-Za-z_$][\w$]*/g) ?? []);

/** A superset of the parameter names of the function header from line `i`. */
function params(lines, i) {
  const head = header(lines, i);
  const open = head.indexOf('(');
  let depth = 0, close = open;
  for (let k = open; k >= 0 && k < head.length; k++) {
    if (head[k] === '(') depth++;
    else if (head[k] === ')' && --depth === 0) { close = k; break; }
  }
  // Every identifier of the parameter list, types included: a superset of the
  // names it binds; null where the list was not found whole.
  return open >= 0 && close > open ? idents(head.slice(open + 1, close)) : null;
}


/**
 * FILE with `c` its only invariant to check: a contract candidate as the
 * contract's invariant, a loop candidate as its loop's; the other kept
 * contract candidates as `requires` of every public or external function.
 */
export function instrument(source, name, c, kept) {
  const lines = source.split('\n');
  const {start, end} = contractBody(lines, name);
  let docStart = start;
  while (docStart > 0 && /^\s*\/\/\//.test(lines[docStart - 1])) docStart--;
  const edits = [];  // [line index, text to insert before it]
  const removed = new Set();
  for (let i = docStart; i < start; i++) if (NATSPEC.test(lines[i])) removed.add(i);
  const others = kept.filter(d => d !== c && d.loop === undefined);
  if (c.loop === undefined) edits.push([start, `/// @custom:key invariant ${c.text}`]);
  else {
    const i = c.loop - 1;
    if (i <= start || i >= end) throw new Error(`line ${c.loop} is not in contract ${name}`);
    if (!/^\s*(for|while|do)\b/.test(lines[i])) throw new Error(`line ${c.loop} does not start a loop`);
    for (let j = i - 1; j > start && /^\s*\/\/\//.test(lines[j]); j--) if (NATSPEC.test(lines[j])) removed.add(j);
    edits.push([i, `${lines[i].match(/^\s*/)[0]}/// @custom:key invariant ${c.text}`]);
  }
  if (!lines.slice(start + 1, end).some(l => /^\s*constructor\b/.test(l))) {
    let brace = start;
    while (brace < end && !lines[brace].includes('{')) brace++;
    if (!/\{\s*$/.test(lines[brace])) throw new Error(`end the line of contract ${name}'s opening brace there`);
    edits.push([brace + 1, '    constructor() {}']);
  }
  for (let i = start + 1; i < end; i++) {
    if (!(/^\s*function\b/.test(lines[i]) && exposed(lines, i)) && !/^\s*(receive|fallback)\s*\(/.test(lines[i]))
      continue;
    const indent = lines[i].match(/^\s*/)[0];
    const bound = params(lines, i);
    for (const d of others)
      if (bound && ![...idents(d.text)].some(x => bound.has(x))) edits.push([i, `${indent}/// @custom:key requires ${d.text}`]);
  }
  const out = [];
  lines.forEach((line, i) => {
    for (const [at, text] of edits) if (at === i) out.push(text);
    if (!removed.has(i)) out.push(line);
  });
  return out.join('\n');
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

/** The rows that fail a candidate: every unproved row, and a missing constructor row. */
export function failures(rows, baseline = new Set(), expected = ['constructor']) {
  const out = rows.filter(r => r.status !== 'proved' && !baseline.has(key(r)));
  for (const f of expected) if (!rows.some(r => r.function === f)) out.push({function: f, status: 'missing'});
  return out;
}

/** The constructor, `receive`, `fallback` and the public or external functions
of `contract NAME`, by name: each must have a row. */
export function obligations(source, name) {
  const lines = source.split('\n');
  const {start, end} = contractBody(lines, name);
  const out = ['constructor'];
  for (let i = start + 1; i < end; i++) {
    const m = lines[i].match(/^\s*function\s+([A-Za-z_$][\w$]*)/);
    const special = lines[i].match(/^\s*(receive|fallback)\s*\(/);
    const f = special ? special[1] : m && exposed(lines, i) ? m[1] : null;
    if (f && !out.includes(f)) out.push(f);
  }
  return out;
}

/** Houdini on FILE: candidates checked with `verify`. */
export function run(file, name, candidates, options = {}) {
  const source = readFileSync(file, 'utf8');
  let failing = [];
  if (options.allowUnchecked) {
    failing = verifyRows(instrument(source, name, {text: 'true'}, []), file, name, options)
      .filter(r => r.status !== 'proved');
    const broken = failing.find(r => r.function === null);
    if (broken) throw new Error('verify fails with no candidate: ' + broken.reason);
  }
  const baseline = new Set(failing.map(key));
  const expected = obligations(source, name);
  const check = (c, kept) =>
    failures(verifyRows(instrument(source, name, c, kept), file, name, options), baseline, expected);
  const result = houdini(candidates, check, options.rounds ?? candidates.length + 1);
  return {...result, unchecked: [...new Set(failing.map(r => r.function))]};
}

export function main(argv) {
  const opts = {}; const paths = [];
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--') {
      opts.verifyArgs = argv.slice(i + 1);
      // Every function must be checked: selecting rows would skip obligations.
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
  const result = run(file, opts.contract, cands, {rounds, timeout: opts.timeout, verify: opts.verify, verifyArgs: opts.verifyArgs,
    allowUnchecked: opts.allowUnchecked});
  console.log(JSON.stringify(result, null, 2));
  return result.fixpoint ? 0 : 1;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try { process.exitCode = main(process.argv.slice(2)); }
  catch (e) { console.error('houdini: ' + e.message); process.exitCode = 2; }
}
