#!/usr/bin/env node
/** Oracle ratchet: replay the outside oracles and hold them to a committed baseline.
 *
 *   node scripts/oracle-ratchet/run.mjs --compiler SOLJSON --out DIR
 *        [--parts findings,fuzz,upstream] [--jobs N] [--update] [--admit-new-mismatch]
 *
 * Parts (ids are prefixed by part):
 *   findings  every committed fixture in scripts/differential/findings/, through
 *             scripts/differential/run.mjs replayFindings (pinned solc + EthereumJS);
 *   fuzz      a fixed-seed sample per family (manifest `config.fuzz`), through
 *             scripts/differential/run.mjs evaluateFuzzBatch;
 *   upstream  the semanticTests working list (lean-runtime `working` rows of
 *             tests/upstream/results/results.json), one scripts/solidity-upstream.mjs run each.
 *
 * Expected values come only from solc/EVM or the solc test authors. The verdict is the
 * proved `gate` of Solidity/Goals/OracleRatchetGated.lean, run by Check.lean: every
 * recorded case must have its pinned verdict and no unrecorded case may mismatch.
 * `--update` rewrites the manifest from this run only when Check.lean `improves` accepts
 * it (known mismatches fixed, agreements added); `--admit-new-mismatch` (off by default)
 * also admits new known mismatches, for a lane that commits a new finding fixture.
 * Observations are written outside the checkout; never commit them. */
import {execFileSync, spawn} from 'node:child_process';
import {readFileSync, writeFileSync, mkdirSync, existsSync} from 'node:fs';
import {resolve, dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '../..');
const MANIFEST = resolve(ROOT, 'scripts/oracle-ratchet/manifest.json');
const TRIAGE = resolve(ROOT, 'scripts/oracle-ratchet/triage.json');
const PARTS = ['findings', 'fuzz', 'upstream'];
const sha = b => createHash('sha256').update(b).digest('hex');
const require = (p, m) => {if (!p) throw Error(m);};
const json = p => JSON.parse(readFileSync(p, 'utf8'));
const save = (p, d) => writeFileSync(p, JSON.stringify(d, null, 2) + '\n');

export const DEFAULT_CONFIG = Object.freeze({
  fuzz: {seed: 1212, count: 200, size: 3, families: ['arithmetic', 'storage', 'control', 'abi']},
  upstream: {list: 'tests/upstream/results/results.json', stage: 'lean-runtime', status: 'working',
    prefix: 'test/libsolidity/semanticTests/'},
});

/** Fingerprint of a bilateral fuzz/finding mismatch: both sides' observations. */
export function outcome(actual) {
  const side = o => [o?.failed, o?.returnData];
  return sha(JSON.stringify([side(actual.lean), side(actual.reference)])).slice(0, 16);
}

/** Map a differential result ({status, lean, reference}) to a run row. */
export function fuzzRow(id, actual) {
  if (actual.status === 'agree') return {id, observed: 'agree'};
  if (actual.status === 'mismatch') return {id, observed: 'mismatch', outcome: outcome(actual),
    lean: actual.lean, reference: actual.reference};
  return {id, observed: 'blocked', reason: String(actual.reason ?? actual.status).slice(0, 500)};
}

/** Fingerprint of an upstream mismatch: per source evaluation mode, its status, reason and
 * the model's observations (failed flag, values, revert and return bytes per call). The
 * expected side is the fixture's, fixed by the snapshot. A changed wrong value, or a revert
 * in place of a return, at the same first failing call is therefore a changed outcome. */
export function upstreamOutcome(row) {
  const variants = (row.variants ?? []).map(v => [v.pipeline, v.status, v.reason, v.observed ?? null])
    .sort((a, b) => String(a[0]) < String(b[0]) ? -1 : 1);
  return sha(JSON.stringify([row.reason, variants])).slice(0, 16);
}

/** Map a solidity-upstream.mjs result row (working/broken/blocked) to a run row. */
export function upstreamRow(id, row) {
  if (row?.status === 'working' && row.stage === 'lean-runtime') return {id, observed: 'agree'};
  if (row?.status === 'broken') return {id, observed: 'mismatch', outcome: upstreamOutcome(row),
    reason: String(row.reason).slice(0, 500)};
  return {id, observed: 'blocked', reason: String(row?.reason ?? 'no result').slice(0, 500)};
}

/** Committed finding fixtures (tracked files only). */
export function trackedFindings(root = ROOT) {
  return execFileSync('git', ['ls-files', 'scripts/differential/findings/'], {cwd: root, encoding: 'utf8'})
    .split('\n').filter(p => p.endsWith('.json'));
}

/** A reviewed duplicate from triage.json: accepted only when the named fixture is committed
 * and its saved outcome equals the observed one. */
export function triaged(id, row, findingOutcomes, triage = json(TRIAGE)) {
  const entry = triage.duplicates?.[id];
  if (!entry) return undefined;
  require(findingOutcomes.has(entry.finding), `${id}: triage names an uncommitted fixture ${entry.finding}`);
  require(findingOutcomes.get(entry.finding) === row.outcome, `${id}: outcome differs from its triaged fixture ${entry.finding}`);
  return entry.finding;
}

export function workingList(config = DEFAULT_CONFIG.upstream, root = ROOT) {
  const {results} = json(resolve(root, config.list));
  return results.filter(r => r.stage === config.stage && r.status === config.status &&
    r.path.startsWith(config.prefix)).map(r => r.path).sort();
}

/** The manifest a run would pin: agreements and mismatches; blocked rows are not oracle cases.
 * Every mismatch needs a finding: `findingOf` returns undefined for an untriaged one, and the
 * caller refuses to record such a baseline. */
export function pinsFrom(rows, findingOf = () => undefined) {
  return rows.filter(r => r.observed !== 'blocked').map(r => r.observed === 'agree' ? {id: r.id, pin: 'agree'} :
    {id: r.id, pin: 'known-mismatch', finding: findingOf(r), outcome: r.outcome})
    .sort((a, b) => a.id < b.id ? -1 : a.id > b.id ? 1 : 0);
}

/** The part an id belongs to (`finding:` ids are the `findings` part). */
export const partOf = id => {const p = id.split(':')[0]; return p === 'finding' ? 'findings' : p;};

export function counts(entries, key) {
  const c = {};
  for (const e of entries) c[e[key]] = (c[e[key]] ?? 0) + 1;
  return c;
}

export function options(args) {
  const o = {parts: PARTS, jobs: 2, update: false, admit: false, manifest: MANIFEST};
  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (a === '--update') o.update = true;
    else if (a === '--admit-new-mismatch') o.admit = true;
    else if (['--compiler', '--out', '--parts', '--jobs', '--manifest'].includes(a) && args[i + 1] !== undefined) {
      const v = args[++i];
      if (a === '--parts') o.parts = v.split(',');
      else if (a === '--jobs') o.jobs = Number(v);
      else o[a.slice(2)] = resolve(v);
    } else throw Error('unknown or incomplete option: ' + a);
  }
  require(o.compiler && o.out, 'required: --compiler SOLJSON --out DIRECTORY');
  require(o.parts.length && o.parts.every(p => PARTS.includes(p)), 'parts: ' + PARTS.join(','));
  require(Number.isSafeInteger(o.jobs) && o.jobs > 0, 'invalid --jobs');
  require(o.out !== ROOT && !o.out.startsWith(ROOT + '/'), 'observations must be outside the checkout');
  require(!o.admit || o.update, '--admit-new-mismatch only applies with --update');
  return o;
}

function lake(args, timeout = 3600000) {
  return execFileSync('lake', args, {cwd: ROOT, encoding: 'utf8', timeout, maxBuffer: 64 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'inherit']});
}

/** Build a target; fetched cache artifacts are then linked into .lake/build for `lake env lean`. */
function build(target) {
  lake(['build', target]);
  execFileSync('python3', ['scripts/ci/restore-lake-artifacts.py'], {cwd: ROOT, stdio: ['ignore', 'ignore', 'inherit']});
}

/** Run Check.lean; returns {accepted, failures}. */
export function check(mode, a, b) {
  let out;
  try { out = lake(['env', 'lean', '--run', 'scripts/oracle-ratchet/Check.lean', mode, a, b]); }
  catch (e) { require(e.status === 1 && e.stdout, 'Check.lean failed: ' + e.message); out = e.stdout; }
  const result = JSON.parse(out.trim().split('\n').at(-1));
  require(typeof result.accepted === 'boolean', 'Check.lean gave no verdict');
  return result;
}

async function findingRows(compile, work) {
  const {replayFindings} = await import('../differential/run.mjs');
  const rows = await replayFindings(compile, work, {timeout: 3600000});
  return rows.map(r => fuzzRow('finding:' + r.path.split('/').at(-1), r.actual));
}

async function fuzzRows(compile, work, config, findingPrograms, findingOutcomes) {
  const {evaluateFuzzBatch} = await import('../differential/run.mjs');
  const {generate} = await import('../differential/generate.mjs');
  const rows = [], findingOf = {};
  for (const family of config.families) {
    const records = [...generate(config.seed, config.count, {family, size: config.size})];
    for (let first = 0; first < records.length; first += 16) {
      const batch = records.slice(first, first + 16);
      const results = await evaluateFuzzBatch(batch, compile, work, 300000);
      for (const [i, record] of batch.entries()) {
        // The program hash is part of the id: a generator change is a missing case, never a silent swap.
        const id = `fuzz:${family}:${config.seed}:${record.index}:${sha(record.program).slice(0, 12)}`;
        const row = fuzzRow(id, results[i]);
        if (row.observed === 'mismatch') {
          const fixture = findingPrograms.get(record.program) ?? triaged(id, row, findingOutcomes);
          if (fixture) findingOf[id] = fixture;
        }
        rows.push(row);
      }
      console.log(JSON.stringify({part: 'fuzz', family, completed: Math.min(first + 16, records.length), of: records.length}));
    }
  }
  return {rows, findingOf};
}

function runUpstream(path, compiler, out) {
  return new Promise(done => {
    const child = spawn('node', ['scripts/solidity-upstream.mjs', 'run', '--compiler', compiler, '--out', out,
      '--filter', path, '--timeout-ms', '600000', '--batch-size', '2'], {cwd: ROOT, stdio: ['ignore', 'ignore', 'pipe']});
    let err = '';
    child.stderr.on('data', d => { err = (err + d).slice(-2000); });
    child.on('close', code => {
      let row;
      try { row = json(join(out, 'results.json')).results.find(r => r.path === path); } catch {}
      done(row ?? {status: 'blocked', reason: `solidity-upstream.mjs exited ${code}: ${err}`});
    });
  });
}

async function upstreamRows(compiler, out, config, jobs) {
  execFileSync('node', ['scripts/solidity-upstream.mjs', 'verify'], {cwd: ROOT, stdio: 'inherit'});
  const paths = workingList(config), rows = new Array(paths.length);
  let next = 0, completed = 0;
  const worker = async () => {
    while (next < paths.length) {
      const i = next++;
      const row = await runUpstream(paths[i], compiler, join(out, 'upstream', sha(paths[i]).slice(0, 16)));
      rows[i] = upstreamRow('upstream:' + paths[i], row);
      if (++completed % 10 === 0 || completed === paths.length)
        console.log(JSON.stringify({part: 'upstream', completed, of: paths.length}));
    }
  };
  await Promise.all(Array.from({length: jobs}, worker));
  return rows;
}

export async function main(args) {
  const o = options(args);
  mkdirSync(o.out); // Never overwrite earlier observations.
  const manifest = existsSync(o.manifest) ? json(o.manifest) : null;
  require(manifest || o.update, 'no committed manifest; bootstrap one with --update');
  const config = manifest?.config ?? DEFAULT_CONFIG;
  // Findings and fuzz replay through Solidity.Tools.Upstream too: build it before any part runs.
  build('Solidity.Goals.OracleRatchetGated'); build('Solidity.Tools.Upstream');
  const {compiler} = await import('../evm-reference/generated.mjs');
  const compile = compiler(o.compiler);
  const work = join(o.out, 'work'); mkdirSync(work);
  const rows = [], findingOf = {}, findingPrograms = new Map(), findingOutcomes = new Map();
  for (const path of trackedFindings()) {
    const saved = json(resolve(ROOT, path)), name = path.split('/').at(-1);
    findingPrograms.set(saved.program, name);
    findingOutcomes.set(name, outcome(saved));
  }
  if (o.parts.includes('findings')) {
    for (const r of await findingRows(compile, work)) { rows.push(r); findingOf[r.id] = r.id.slice('finding:'.length); }
    console.log(JSON.stringify({part: 'findings', completed: rows.length}));
  }
  if (o.parts.includes('fuzz')) {
    const fuzz = await fuzzRows(compile, work, config.fuzz, findingPrograms, findingOutcomes);
    rows.push(...fuzz.rows); Object.assign(findingOf, fuzz.findingOf);
  }
  if (o.parts.includes('upstream')) for (const r of await upstreamRows(o.compiler, o.out, config.upstream, o.jobs)) {
    rows.push(r); findingOf[r.id] = r.id; // the solc test authors' fixture is the finding
  }
  const runPath = join(o.out, 'run.json');
  save(runPath, {schema: 1, parts: o.parts, compilerSha256: sha(readFileSync(o.compiler)),
    revision: execFileSync('git', ['rev-parse', 'HEAD'], {cwd: ROOT, encoding: 'utf8'}).trim(), rows});
  // A partial run is checked against the manifest's cases of those parts only.
  const selected = c => o.parts.includes(partOf(c.id));
  const recorded = (manifest?.cases ?? []).filter(selected);
  const scoped = join(o.out, 'manifest-scoped.json');
  save(scoped, {cases: recorded});
  const summary = {observed: counts(rows, 'observed'), pinned: counts(recorded, 'pin')};
  if (!o.update) {
    const verdict = check('gate', scoped, runPath);
    save(join(o.out, 'verdict.json'), {...verdict, summary});
    console.log(JSON.stringify({gate: verdict.accepted, summary}));
    for (const f of verdict.failures) console.error('oracle-ratchet: ' + f);
    return verdict.accepted ? 0 : 1;
  }
  // A baseline that records few cases would make the gate vacuous: refuse a part whose
  // rows are more than a tenth blocked (blocked rows are not oracle cases and are never pinned).
  for (const part of o.parts) {
    const mine = rows.filter(r => partOf(r.id) === part), blocked = mine.filter(r => r.observed === 'blocked').length;
    if (!mine.length || blocked * 10 > mine.length) {
      console.error(`oracle-ratchet: ${part}: ${blocked} of ${mine.length} rows blocked; not recording a baseline`);
      return 1;
    }
  }
  const untriaged = rows.filter(r => r.observed === 'mismatch' && !findingOf[r.id]);
  for (const r of untriaged) console.error(`oracle-ratchet: ${r.id}: mismatch with no committed finding fixture; ` +
    'commit one under scripts/differential/findings/ or record a reviewed duplicate in scripts/oracle-ratchet/triage.json');
  if (untriaged.length) return 1;
  const pins = pinsFrom(rows, r => findingOf[r.id]);
  const proposed = join(o.out, 'manifest-proposed.json');
  save(proposed, {cases: pins});
  if (manifest) {
    // --admit-new-mismatch admits only new known mismatches of committed finding fixtures;
    // everything else still has to pass the proved `improves`.
    const added = o.admit ? pins.filter(p => p.pin === 'known-mismatch' && partOf(p.id) === 'findings' &&
      !recorded.some(c => c.id === p.id)) : [];
    const checked = join(o.out, 'manifest-checked.json');
    save(checked, {cases: pins.filter(p => !added.includes(p))});
    const verdict = check('improves', scoped, checked);
    for (const f of verdict.failures) console.error('oracle-ratchet: ' + f);
    for (const p of added) console.error('oracle-ratchet: admitted new known mismatch ' + p.id);
    if (!verdict.accepted) { console.log(JSON.stringify({update: false, summary})); return 1; }
  }
  const kept = (manifest?.cases ?? []).filter(c => !selected(c));
  const cases = [...kept, ...pins].sort((a, b) => a.id < b.id ? -1 : 1);
  save(o.manifest, {schema: 1,
    note: 'Oracle ratchet baseline (scripts/oracle-ratchet/run.mjs --update). Pins come from pinned solc + EthereumJS and the solc test authors, never from the model.',
    compilerSha256: sha(readFileSync(o.compiler)), config, counts: counts(cases, 'pin'), cases});
  console.log(JSON.stringify({update: true, counts: counts(cases, 'pin'), summary}));
  return 0;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url))
  main(process.argv.slice(2)).then(c => { process.exitCode = c; }).catch(e => { console.error(e); process.exitCode = 2; });
