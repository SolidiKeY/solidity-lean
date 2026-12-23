#!/usr/bin/env node
/** Which semantic mutants of Solidity/Semantics/Ops.lean does the outside oracle catch?
 *
 *   node scripts/oracle-ratchet/mutation/run.mjs --compiler SOLJSON --out DIR
 *        [--ids M01,M02] [--jobs N] [--timeout-minutes N] [--witnesses]
 *   node scripts/oracle-ratchet/mutation/run.mjs --table DIR/results.json...
 *
 * A one-off measurement, not a gate. Mutants are the Ops.lean rows of
 * docs/audits/direction-tools/mutation-run/mutants.json, applied by their text in a detached
 * worktree DIR/tree of HEAD (outside the checkout). Cases, generators, row format and pins are
 * those of ../run.mjs and ../manifest.json, imported from that worktree so that they replay its
 * Lean build. DIR/cache is the run's own Lake artifact cache: a build rewrites files of the shared
 * cache in place, which kills (SIGBUS) any other run that has them mapped. The unmutated tree runs first, over every case, and must agree with the manifest.
 *
 * Per mutant: rebuild Solidity.Tools.Upstream and Solidity.Tools.SolCases, replay the most
 * relevant part first, and stop at the first case (in replay order; one batch of 16 fuzz cases
 * or `--jobs` upstream files is evaluated at a time) whose verdict differs from its pin.
 *   caught    a case differs from its pin;
 *   survived  every manifest case ran and none differs;
 *   not-run   build failure, timeout, or a blocked case with no difference elsewhere.
 * `--witnesses` instead replays witnesses.json: each program must agree with solc on the
 * unmutated tree and mismatch on its mutant. The replay checks for a zero divisor in a guard before
 * the operator, so a mutant of the operator's own zero case cannot show there; such a witness has
 * `"via": "run"` and is run by `#run` instead, in the IR evaluation order (the legacy one checks a
 * modulus first), against solc's IR pipeline, compared on the value or on failing at all. */
import {execFileSync, spawn} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url)), ROOT = resolve(HERE, '../../..');
const MUTANTS = 'docs/audits/direction-tools/mutation-run/mutants.json';
export const OPS = 'Solidity/Semantics/Ops.lean';
const TARGETS = ['Solidity.Tools.Upstream', 'Solidity.Tools.SolCases'];
const BATCH = 16; // the batch size of ../run.mjs
const require = (p, m) => {if (!p) throw Error(m);};
const json = p => JSON.parse(readFileSync(p, 'utf8'));
const save = (p, d) => writeFileSync(p, JSON.stringify(d, null, 2) + '\n');
const sha = b => createHash('sha256').update(b).digest('hex');

/** Replace the mutant's text, which must occur exactly once (its recorded line is ignored). */
export function apply(source, mutant) {
  const n = source.split(mutant.old).length - 1;
  require(n === 1, `${mutant.id}: text occurs ${n} times`);
  require(mutant.old !== mutant.new, `${mutant.id}: no change`);
  return source.replace(mutant.old, () => mutant.new);
}

/** Compare a run row with its manifest pin: `same`, `differs` or `blocked`. */
export function compareRow(pin, row) {
  require(pin, `${row.id}: not in the manifest`);
  if (row.observed === 'blocked') return 'blocked';
  if (pin.pin === 'agree') return row.observed === 'agree' ? 'same' : 'differs';
  return row.observed === 'mismatch' && row.outcome === pin.outcome ? 'same' : 'differs';
}

/** The replay order of the segments, most relevant first. */
export function segments(mutant, families) {
  const all = [...families.map(f => 'fuzz:' + f), 'findings', 'upstream'];
  const first = !mutant ? all[0] : /addmod|mulmod|k\.val/.test(mutant.old) ? 'upstream' :
    mutant.definition === 'evalBool' || mutant.old.includes('!a') ? 'fuzz:control' : 'fuzz:arithmetic';
  require(all.includes(first), 'unknown part ' + first);
  return [first, ...all.filter(s => s !== first)];
}

/** Upstream files, those about the operators first; otherwise the working list's order. */
export function upstreamOrder(paths) {
  const rank = p => /\/(arithmetics|operators|exponentiation)\//.test(p) ? 0 : 1;
  return [...paths].sort((a, b) => rank(a) - rank(b));
}

/** Fold batches of rows into a verdict. Without `all`, stop at the first difference. A caught
 * mutant needs a real difference; a blocked or missing case is never a survival. */
export async function judge(pins, batches, {all = false} = {}) {
  const seen = new Set(), blocked = [], differs = [];
  for await (const rows of batches) for (const row of rows) {
    require(!seen.has(row.id), 'duplicate case ' + row.id);
    seen.add(row.id);
    const c = compareRow(pins.get(row.id), row);
    if (c === 'blocked') blocked.push({id: row.id, reason: row.reason});
    if (c !== 'differs') continue;
    differs.push(row);
    if (!all) return {verdict: 'caught', case: row.id, row, cases: seen.size};
  }
  if (differs.length) return {verdict: 'caught', case: differs[0].id, differs, blocked, cases: seen.size};
  const missing = [...pins.keys()].filter(id => !seen.has(id));
  if (blocked.length || missing.length) return {verdict: 'not-run', cases: seen.size, blocked,
    reason: blocked.length ? `${blocked.length} blocked, first ${blocked[0].id}: ${blocked[0].reason}` :
      `${missing.length} manifest cases not replayed, first ${missing[0]}`};
  return {verdict: 'survived', cases: seen.size};
}

/** The part or generator family of a case id. */
export const familyOf = id => id.startsWith('fuzz:') ? id.split(':').slice(0, 2).join(':') :
  id.startsWith('finding:') ? 'finding:' + id.slice('finding:'.length).split('-')[0] : 'upstream';

/** What a failed `lake build` says went wrong: its error lines, without the progress output. */
export const buildError = output => {
  const errors = String(output).split('\n').filter(l => /^error: /.test(l) && !/^error: (Lean exited with code 1|build failed)$/.test(l));
  return 'build failure: ' + (errors.join('; ') || String(output).slice(-500));
};

/** The outcome `#run` prints for `run()`: the value returned as a decimal, or `failed`. */
export const runOutcome = output => /^(revert|panic)\s*$/.test(output) ? 'failed' :
  /^ok\s+returns (-?\d+)\s*$/.exec(output)?.[1] ?? 'unreadable: ' + output.slice(0, 200);

const cell = s => String(s).replace(/\s+/g, ' ').trim();
/** The results as tab-separated text, one row per catalogued mutant. */
export function table(results, mutants, witnesses = []) {
  const rows = mutants.map(m => {
    const r = results.find(x => x.id === m.id), w = witnesses.find(x => x.id === m.id);
    const [verdict, where, detail] = m.path !== OPS ? ['out-of-reach', '', m.path] : !r ? ['not-run', '', 'no result'] :
      r.verdict === 'caught' ? ['caught', familyOf(r.case), r.case] :
      r.verdict === 'survived' ? ['survived', '', `all ${r.cases} cases as pinned`] : ['not-run', '', r.reason];
    const survivor = verdict === 'survived' && w ? [w.program.replace(/^pragma solidity [^;]*; /, ''), w.generator] : ['', ''];
    return [m.id, m.old + ' => ' + m.new, verdict, where, detail, ...survivor].map(cell).join('\t');
  });
  return [['mutant', 'change', 'verdict', 'family', 'case', 'witness', 'generator to widen'].join('\t'), ...rows].join('\n');
}

export function options(args) {
  const o = {jobs: 2, minutes: 60, witnesses: false};
  const names = {'--compiler': 'compiler', '--out': 'out', '--ids': 'ids', '--jobs': 'jobs', '--timeout-minutes': 'minutes'};
  for (let i = 0; i < args.length; i++) {
    if (args[i] === '--witnesses') { o.witnesses = true; continue; }
    const key = names[args[i]], v = args[++i];
    require(key && v !== undefined, 'unknown or incomplete option: ' + args[i - 1]);
    o[key] = key === 'ids' ? v.split(',') : ['jobs', 'minutes'].includes(key) ? Number(v) : resolve(v);
  }
  require(o.compiler && o.out, 'required: --compiler SOLJSON --out DIRECTORY');
  require([o.jobs, o.minutes].every(n => Number.isSafeInteger(n) && n > 0), 'invalid --jobs or --timeout-minutes');
  require(o.out !== ROOT && !o.out.startsWith(ROOT + '/'), 'the scratch worktree must be outside the checkout');
  return o;
}

function prepareTree(out) {
  const tree = join(out, 'tree');
  if (!existsSync(tree)) {
    execFileSync('git', ['worktree', 'add', '--detach', tree, 'HEAD'], {cwd: ROOT, stdio: ['ignore', 'ignore', 'inherit']});
    execFileSync('npm', ['ci', '--no-audit', '--no-fund'], {cwd: join(tree, 'scripts/evm-reference'), stdio: 'ignore'});
  }
  const git = (cwd, args) => execFileSync('git', args, {cwd, encoding: 'utf8'}).trim();
  require(git(tree, ['rev-parse', 'HEAD']) === git(ROOT, ['rev-parse', 'HEAD']), 'scratch worktree is at another revision');
  require(!git(tree, ['status', '--porcelain', '--untracked-files=no']), 'scratch worktree is modified');
  return tree;
}

/** Build the drivers from the tree's current source and return the digest of the Ops olean that
 * later processes load. The build directory is removed first: Lake may take a module from its
 * artifact cache without replacing an older file there. */
function build(tree, timeout) {
  rmSync(join(tree, '.lake/build'), {recursive: true, force: true});
  const run = (cmd, args) => execFileSync(cmd, args, {cwd: tree, encoding: 'utf8', timeout,
    maxBuffer: 64 * 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe']});
  run('lake', ['build', ...TARGETS]);
  run('python3', ['scripts/ci/restore-lake-artifacts.py']);
  return sha(readFileSync(join(tree, '.lake/build/lib/lean', OPS.replace(/\.lean$/, '.olean'))));
}

/** The oracle of one scratch tree: ../run.mjs and its generators, as imported from that tree. */
async function oracle(tree, compilerPath) {
  const load = p => import(join(tree, 'scripts', p));
  const [ratchet, differential, {generate}, {compiler}] = await Promise.all([load('oracle-ratchet/run.mjs'),
    load('differential/run.mjs'), load('differential/generate.mjs'), load('evm-reference/generated.mjs')]);
  const manifest = json(join(tree, 'scripts/oracle-ratchet/manifest.json')), {fuzz, upstream} = manifest.config;
  require(sha(readFileSync(compilerPath)) === manifest.compilerSha256, 'not the pinned solc');
  execFileSync('node', ['scripts/solidity-upstream.mjs', 'verify'], {cwd: tree, stdio: 'ignore'});
  const compile = compiler(compilerPath), pins = new Map(manifest.cases.map(c => [c.id, c]));
  const runUpstream = (path, out) => new Promise(done => {
    const child = spawn('node', ['scripts/solidity-upstream.mjs', 'run', '--compiler', compilerPath, '--out', out,
      '--filter', path, '--timeout-ms', '600000', '--batch-size', '2'], {cwd: tree, stdio: 'ignore'});
    child.on('close', code => {
      let row;
      try { row = json(join(out, 'results.json')).results.find(r => r.path === path); } catch {}
      done(ratchet.upstreamRow('upstream:' + path, row ?? {status: 'blocked', reason: 'solidity-upstream.mjs exited ' + code}));
    });
  });
  async function* replay(mutant, work, jobs, deadline) {
    const inTime = () => require(performance.now() < deadline, 'timeout');
    for (const segment of segments(mutant, fuzz.families)) {
      inTime();
      if (segment === 'findings') {
        const rows = await differential.replayFindings(compile, work, {timeout: deadline - performance.now()});
        yield rows.map(r => ratchet.fuzzRow('finding:' + r.path.split('/').at(-1), r.actual));
      } else if (segment === 'upstream') {
        const paths = upstreamOrder(ratchet.workingList(upstream, tree));
        for (let i = 0; i < paths.length; i += jobs) {
          inTime();
          yield await Promise.all(paths.slice(i, i + jobs).map(p => runUpstream(p, join(work, sha(p).slice(0, 16)))));
        }
      } else {
        const family = segment.slice('fuzz:'.length);
        const records = [...generate(fuzz.seed, fuzz.count, {family, size: fuzz.size})];
        for (let i = 0; i < records.length; i += BATCH) {
          inTime();
          const batch = records.slice(i, i + BATCH);
          const results = await differential.evaluateFuzzBatch(batch, compile, work);
          // An id that differs from ../run.mjs's is not in the manifest, which compareRow refuses.
          yield batch.map((r, j) => ratchet.fuzzRow(
            `fuzz:${family}:${fuzz.seed}:${r.index}:${sha(r.program).slice(0, 12)}`, results[j]));
        }
      }
    }
  }
  const plainRun = async (w, work) => {
    const file = join(work, w.id + '.lean'), body = /contract Generated (\{.*\})$/.exec(w.program)[1];
    writeFileSync(file, `import Solidity.Tools.Run\nopen Solidity\ndef Generated : Contract := { contract!${body} with evalOrder := .viaIR }\n#run Generated.run()\n`);
    const lean = runOutcome(execFileSync('lake', ['env', 'lean', file], {cwd: tree, encoding: 'utf8'}));
    const solc = await differential.referenceFuzz(differential.prepareFuzz({program: w.program, function: 'run()', args: []}, compile,
      {viaIR: true, optimizer: false}));
    require(solc.status === 'observed', w.id + ': ' + solc.reason);
    const reference = solc.failed ? 'failed' : String(BigInt(solc.returnData));
    return {id: w.id, observed: /^unreadable/.test(lean) ? 'blocked' : lean === reference ? 'agree' : 'mismatch', lean, reference};
  };
  const witness = async (w, work) => w.via === 'run' ? plainRun(w, work) : ratchet.fuzzRow(w.id, (await differential.evaluateFuzzBatch(
    [{family: 'arithmetic', function: 'run()', args: [], program: w.program}], compile, work))[0]);
  return {pins, replay, witness};
}

export async function main(args) {
  if (args[0] === '--table') {
    console.log(table(args.slice(1).flatMap(p => json(p).results), json(join(ROOT, MUTANTS)), json(join(HERE, 'witnesses.json'))));
    return 0;
  }
  const o = options(args);
  mkdirSync(o.out, {recursive: true});
  const resultsPath = join(o.out, o.witnesses ? 'witnesses.json' : 'results.json');
  require(!existsSync(resultsPath), 'results exist: ' + resultsPath);
  const witnesses = o.witnesses ? json(join(HERE, 'witnesses.json')) : null;
  process.env.LAKE_CACHE_DIR = join(o.out, 'cache'); // inherited by every build and replay
  const tree = prepareTree(o.out), ops = join(tree, OPS), original = readFileSync(ops, 'utf8');
  const known = json(join(tree, MUTANTS)).filter(m => m.path === OPS);
  const ids = o.ids ?? (witnesses ?? known).map(m => m.id);
  const selected = ids.map(id => known.find(m => m.id === id));
  require(selected.every(Boolean), 'unknown mutant id (only those of ' + OPS + ')');
  const {pins, replay, witness} = await oracle(tree, o.compiler);
  const limit = o.minutes * 60000, results = [];
  const work = name => {const d = join(o.out, 'work', name); rmSync(d, {recursive: true, force: true}); mkdirSync(d, {recursive: true}); return d;};
  const pristine = build(tree, limit);
  let baseline;
  if (witnesses) {
    for (const w of witnesses.filter(w => ids.includes(w.id))) {
      const row = await witness(w, work('baseline'));
      require(row.observed === 'agree', `${w.id}: the unmutated model does not agree with solc: ${JSON.stringify(row)}`);
    }
    baseline = 'witnesses agree';
  } else {
    baseline = await judge(pins, replay(null, work('baseline'), o.jobs, performance.now() + limit), {all: true});
    save(join(o.out, 'baseline.json'), baseline);
    require(baseline.verdict === 'survived', 'the unmutated tree does not agree with the manifest: ' +
      JSON.stringify(baseline).slice(0, 2000));
  }
  console.log(JSON.stringify({baseline}));
  for (const m of selected) {
    const start = performance.now();
    let result;
    try {
      writeFileSync(ops, apply(original, m));
      let olean;
      try { olean = build(tree, limit); }
      catch (e) { result = {verdict: 'not-run', reason: buildError(e.stdout || e.message)}; }
      if (!result) {
        require(olean !== pristine, m.id + ': the built Ops.olean is the unmutated one');
        if (witnesses) {
          const row = await witness(witnesses.find(w => w.id === m.id), work(m.id));
          result = {verdict: row.observed === 'mismatch' ? 'confirmed' : 'unconfirmed', row};
        } else result = await judge(pins, replay(m, work(m.id), o.jobs, performance.now() + limit));
      }
    } catch (e) {
      result = {verdict: 'not-run', reason: String(e.message)};
    } finally { writeFileSync(ops, original); }
    results.push({id: m.id, ...result, seconds: Math.round((performance.now() - start) / 1000)});
    save(resultsPath, {baseline, results});
    console.log(JSON.stringify(results.at(-1)).slice(0, 700));
  }
  return witnesses && results.some(r => r.verdict !== 'confirmed') ? 1 : 0;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url))
  main(process.argv.slice(2)).then(c => { process.exitCode = c; }).catch(e => { console.error(e); process.exitCode = 2; });
