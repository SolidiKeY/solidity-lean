#!/usr/bin/env node
/**
 * Spec strength by mutation (plan step ag2-spec-strength).
 *
 * For each specified function of each source:
 *   1. vacuity: `scripts/test-solidity.mjs --audit-preconditions` on the original;
 *      a function whose entry condition is `impossible` is `vacuous` (every mutant
 *      would trivially survive, so no mutant is run);
 *   2. the original must verify (`verify --mode certified --json`): every row of
 *      the function `proved`; otherwise the function has no verdict (`unproved`);
 *   3. each compiling mutant of the function (`mutate.mjs`) is verified with
 *      `--function`; a mutant whose obligations all still prove survives. Any
 *      survivor makes the spec `weak`, reported with its diff; none, `strong`,
 *      unless no mutant was checked or one was not (`incomplete`: no verdict).
 * Survivors are evidence, not proof, of weakness: an equivalent mutant also
 * survives, so read each diff. A kill is a `refuted` row (with a counterexample) or
 * a `pending` one (an obligation stated but not closed, which a prover gap can also
 * cause; `refuted`/`pending` counts per function). Any other status (`unsupported`,
 * `excluded`, `notRun`, `skip`, `refused`, no row, a tool error) is not a kill: it is
 * reported in `errors`, counted in `unchecked`, and the run exits 1.
 *
 * Usage: node scripts/spec-strength/spec-strength.mjs FILE_OR_DIR...
 *   [--mutants DIR] [--jobs N] [--timeout-ms N] [--solkey DIR] [--soljson DIR]
 *   [--out FILE] [--emit-lean] [--no-build]
 *        node scripts/spec-strength/spec-strength.mjs --emit-lean --report FILE
 * --mutants writes the mutants under DIR/<stem>/ (default: a temporary directory).
 * --emit-lean rewrites the generated block of Solidity/Goals/SpecStrengthChecked.lean
 *   from fixtures/expected.json and the report.
 * Output (stdout or --out): {schemaVersion, functions: [{source, contract, function,
 *   strength: strong|weak|vacuous|unproved|incomplete, survivors: [{id, operator, diff}],
 *   mutants, refuted, pending, unchecked, killed: {id: status}}], errors}.
 */
import {spawn} from 'node:child_process';
import {readFileSync, writeFileSync, readdirSync, statSync, mkdtempSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {basename, dirname, join, relative, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {mutateSource, writeMutants, mutantFile, solkeyRoot, soljsonDir} from './mutate.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const ROOT = resolve(HERE, '../..');
export const FIXTURES = join(HERE, 'fixtures');
export const LEAN_GOAL = join(ROOT, 'Solidity/Goals/SpecStrengthChecked.lean');

function run(args, options) {
  return new Promise(resolvePromise => {
    const child = spawn(process.execPath, args, {cwd: ROOT,
      env: {...process.env, SOLKEY_ROOT: solkeyRoot(options)}, stdio: ['ignore', 'pipe', 'pipe']});
    let out = '', err = '';
    child.stdout.on('data', d => { out += d; });
    child.stderr.on('data', d => { err += d; });
    child.on('close', code => {
      let json = null;
      try { json = JSON.parse(out); } catch { /* reported below */ }
      resolvePromise({code, json, stderr: err, stdout: out});
    });
  });
}

const common = options => ['--solkey', solkeyRoot(options), '--soljson', soljsonDir(options)];

/** Certified verification of one file, optionally one function. */
export async function verify(file, options, fn) {
  const args = [join(ROOT, 'scripts/verify.mjs'), file, '--mode', 'certified', '--json', ...common(options)];
  if (options.build === false) args.push('--no-build');
  if (fn) args.push('--function', fn);
  if (options.timeoutMs) args.push('--timeout', `${options.timeoutMs}ms`);
  const r = await run(args, options);
  if (!r.json) throw new Error(`verify produced no JSON for ${file}: ${r.stderr.slice(-2000)}`);
  return r.json;
}

/** The precondition audit of test-solidity.mjs (read-only use). */
export async function auditPreconditions(file, options) {
  const args = [join(ROOT, 'scripts/test-solidity.mjs'), '--json', '--audit-preconditions', ...common(options)];
  if (options.build === false) args.push('--no-build');
  if (options.timeoutMs) args.push('--timeout-ms', String(options.timeoutMs));
  const r = await run([...args, file], options);
  if (!r.json) throw new Error(`test-solidity produced no JSON for ${file}: ${r.stderr.slice(-2000)}`);
  return r.json;
}

/** Solidity's integer aliases folded, as the runner's `functionSelectorKey` does. */
export const selectorKey = s => s.replace(/[A-Za-z0-9_$]+/g, w => w === 'uint256' ? 'uint' : w === 'int256' ? 'int' : w);

/** A row names the selected function: by name, or by signature for an overload. */
export const rowMatches = (row, contract, selector) => row.contract === contract
  && (selector.includes('(') ? selectorKey(row.signature ?? '') === selectorKey(selector) : row.function === selector);

/** Statuses that decide a mutant: proved (survives), refuted or pending (killed). */
export const DECIDED = new Set(['proved', 'refuted', 'pending']);

/**
 * One status for a function's rows: a row the tool did not check (`unsupported`,
 * `excluded`, `notRun`, `skip`, `refused`, …) wins, then `refuted`, then `pending`;
 * `proved` only when every row proved. No rows: `error` or `missing`.
 */
export function functionStatus(report, contract, selector) {
  const rows = (report.results ?? []).filter(r => rowMatches(r, contract, selector));
  if (!rows.length) return (report.errors ?? []).length ? 'error' : 'missing';
  const unchecked = rows.find(r => !DECIDED.has(r.status));
  if (unchecked) return unchecked.status;
  for (const status of ['refuted', 'pending']) if (rows.some(r => r.status === status)) return status;
  return 'proved';
}

async function pool(items, jobs, work) {
  const results = new Array(items.length);
  let next = 0;
  await Promise.all(Array.from({length: Math.max(1, jobs)}, async () => {
    while (next < items.length) { const i = next++; results[i] = await work(items[i], i); }
  }));
  return results;
}

export function solidityFiles(paths) {
  return paths.flatMap(p => statSync(p).isDirectory()
    ? readdirSync(p).filter(f => f.endsWith('.sol')).sort().map(f => join(p, f)) : [p]);
}

/** The verdict of one function from its audit, original and mutant statuses. */
export function verdict({preconditions, original, mutants}) {
  if (preconditions === 'impossible') return {strength: 'vacuous', survivors: []};
  if (original !== 'proved') return {strength: 'unproved', survivors: []};
  // Only decided mutants count: one the tool did not check is neither a survivor nor a kill.
  const survivors = mutants.filter(m => m.status === 'proved').map(({id, operator, diff}) => ({id, operator, diff}));
  if (survivors.length) return {strength: 'weak', survivors};
  // No survivor among the decided mutants, but some were not checked: no verdict.
  // `strong` needs at least one decided mutant and no unchecked one.
  const decided = mutants.length > 0 && mutants.every(m => DECIDED.has(m.status));
  return {strength: decided ? 'strong' : 'incomplete', survivors};
}

export async function specStrength(paths, options = {}) {
  const report = {schemaVersion: 1, functions: [], errors: []};
  const scratch = options.mutants ? null : mkdtempSync(join(tmpdir(), 'spec-strength-'));
  const mutantRoot = options.mutants ? resolve(options.mutants) : scratch;
  try {
    let first = true;
    for (const file of solidityFiles(paths)) {
      const source = relative(FIXTURES, resolve(file)).startsWith('..') ? file : relative(FIXTURES, resolve(file));
      let mutated;
      try { mutated = mutateSource(basename(file), readFileSync(file, 'utf8'), options); }
      catch (error) { report.errors.push({source, reason: error.message}); continue; }
      const dir = writeMutants(file, mutated, mutantRoot);
      const quiet = {...options, build: false};
      let audit, original;
      try {
        audit = await auditPreconditions(file, {...options, build: first ? options.build : false});
        first = false;
        original = await verify(file, quiet);
      } catch (error) { report.errors.push({source, stage: 'original', reason: error.message}); continue; }
      report.errors.push(...(audit.errors ?? []).map(e => ({source, stage: 'audit', reason: e.reason})));
      report.errors.push(...(original.errors ?? []).map(e => ({source, stage: 'original', reason: e.reason})));
      for (const f of mutated.functions) {
        const name = f.key;
        const preconditions = (audit.results ?? []).find(r => rowMatches(r, f.contract, f.selector))?.preconditions;
        const status = functionStatus(original, f.contract, f.selector);
        const runMutants = preconditions !== 'impossible' && status === 'proved';
        const mutants = runMutants ? await pool(f.mutants, options.jobs ?? 2, async m => {
          try {
            const run = await verify(join(dir, mutantFile(m.id)), quiet, f.selector);
            const errors = (run.errors ?? []).map(e => e.reason);
            return {...m, status: functionStatus(run, f.contract, f.selector), errors};
          } catch (error) { return {...m, status: 'error', errors: [error.message]}; }
        }) : [];
        // A mutant the tool did not check is not a kill: report it, and the run fails.
        for (const m of mutants) {
          for (const reason of m.errors) report.errors.push({source, stage: 'mutant', mutant: m.id, reason});
          if (!DECIDED.has(m.status) && !m.errors.length)
            report.errors.push({source, stage: 'mutant', mutant: m.id, reason: `mutant not checked: ${m.status}`});
        }
        const v = verdict({preconditions, original: status, mutants});
        const count = status => mutants.filter(m => m.status === status).length;
        report.functions.push({source, contract: f.contract, function: f.function, name, ...v,
          preconditions: preconditions ?? null, original: status, mutants: f.mutants.length,
          // `refuted` kills carry a counterexample; `pending` ones only mean the mutant's
          // obligations did not close (a prover gap can also cause it).
          refuted: count('refuted'), pending: count('pending'),
          unchecked: mutants.filter(m => !DECIDED.has(m.status)).length,
          killed: Object.fromEntries(mutants.filter(m => ['refuted', 'pending'].includes(m.status)).map(m => [m.id, m.status]))});
      }
    }
  } finally { if (scratch) rmSync(scratch, {recursive: true, force: true}); }
  return report;
}

/** Lean text of one verdict. */
export function leanVerdict(v) {
  if (v.strength === 'strong') return '.strong';
  if (v.strength === 'vacuous') return '.vacuous';
  if (v.strength === 'weak') return `.weak [${v.survivors.map(s => JSON.stringify(typeof s === 'string' ? s : s.id)).join(', ')}]`;
  throw new Error(`no Lean verdict for strength ${v.strength}`);
}

const leanRows = rows => rows.map(r => `  ⟨${JSON.stringify(r.source)}, ${JSON.stringify(r.name)}, ${leanVerdict(r)}⟩`).join(',\n');

/** The generated block of the goal module from the expected table and a report. */
export function leanBlock(expected, report) {
  const reported = report.functions.map(f => ({...f, survivors: f.survivors.map(s => s.id)}));
  return `-- BEGIN GENERATED spec-strength.mjs --emit-lean
/-- The verdict recorded for each fixture function (\`fixtures/expected.json\`). -/
def recorded : List Row := [
${leanRows(expected)}]

/-- The verdict the tool reported for each fixture function (\`fixtures/report.json\`). -/
def reported : List Row := [
${leanRows(reported)}]
-- END GENERATED`;
}

export function replaceLeanBlock(text, block) {
  const re = /-- BEGIN GENERATED spec-strength\.mjs --emit-lean[\s\S]*?-- END GENERATED/;
  if (!re.test(text)) throw new Error('goal module has no generated block');
  return text.replace(re, block);
}

/** Rewrite the goal module's generated block from fixtures/expected.json and a report. */
export function emitLean(report) {
  const expected = JSON.parse(readFileSync(join(FIXTURES, 'expected.json'), 'utf8'));
  writeFileSync(LEAN_GOAL, replaceLeanBlock(readFileSync(LEAN_GOAL, 'utf8'), leanBlock(expected, report)));
}

export async function main(args) {
  const opt = flag => { const i = args.indexOf(flag); return i >= 0 ? args[i + 1] : undefined; };
  const valued = new Set(['--report', '--mutants', '--jobs', '--timeout-ms', '--solkey', '--soljson', '--out']);
  const paths = args.filter((a, i) => !a.startsWith('--') && !valued.has(args[i - 1]));
  if (opt('--report') && args.includes('--emit-lean')) {
    emitLean(JSON.parse(readFileSync(opt('--report'), 'utf8')));
    return 0;
  }
  if (!paths.length) {
    console.error('usage: spec-strength.mjs FILE_OR_DIR... [--mutants DIR] [--jobs N] [--timeout-ms N] [--solkey DIR] [--soljson DIR] [--out FILE] [--emit-lean] [--no-build]');
    return 2;
  }
  const jobs = opt('--jobs') === undefined ? undefined : Number(opt('--jobs'));
  if (jobs !== undefined && !(Number.isSafeInteger(jobs) && jobs > 0)) { console.error('--jobs needs a positive integer'); return 2; }
  const timeout = opt('--timeout-ms') === undefined ? undefined : Number(opt('--timeout-ms'));
  if (timeout !== undefined && !(Number.isSafeInteger(timeout) && timeout > 0)) { console.error('--timeout-ms needs a positive integer'); return 2; }
  const options = {mutants: opt('--mutants'), jobs,
    timeoutMs: timeout,
    solkey: opt('--solkey'), soljson: opt('--soljson'), build: args.includes('--no-build') ? false : undefined};
  const report = await specStrength(paths, options);
  const text = JSON.stringify(report, null, 2) + '\n';
  if (opt('--out')) writeFileSync(opt('--out'), text); else process.stdout.write(text);
  if (args.includes('--emit-lean')) emitLean(report);
  return report.errors.length || report.functions.some(f => ['unproved', 'incomplete'].includes(f.strength)) ? 1 : 0;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) process.exitCode = await main(process.argv.slice(2));
