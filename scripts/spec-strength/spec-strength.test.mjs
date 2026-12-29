// Tests for the spec-strength mutator and verdicts (plan step ag2-spec-strength).
// Compiler-backed tests need the pinned soljson (SOLJSON_DIR or the solkey checkout's
// build/soljson) and skip without it. SPEC_STRENGTH_LIVE=1 also reruns certified
// verification over the fixtures and compares with fixtures/report.json (minutes).
import test from 'node:test';
import assert from 'node:assert/strict';
import {existsSync, readFileSync, readdirSync, mkdtempSync, rmSync, mkdirSync, copyFileSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, basename} from 'node:path';
import {pathToFileURL} from 'node:url';
import {mutateSource, lineDiff, defaultValue, pinnedCompiler, mutantFile, solkeyRoot, soljsonDir} from './mutate.mjs';
import {verdict, functionStatus, rowMatches, leanBlock, replaceLeanBlock, leanVerdict, specStrength,
  FIXTURES, LEAN_GOAL} from './spec-strength.mjs';

let compiler = null;
try { compiler = pinnedCompiler(); } catch { /* skipped below */ }
const needsSolc = compiler ? {} : {skip: 'pinned soljson not available'};

const expected = JSON.parse(readFileSync(join(FIXTURES, 'expected.json'), 'utf8'));
const report = JSON.parse(readFileSync(join(FIXTURES, 'report.json'), 'utf8'));
const fixtures = readdirSync(FIXTURES).filter(f => f.endsWith('.sol')).sort();

test('verdicts: vacuous first, unproved originals have none, survivors make weak', () => {
  const m = (id, status) => ({id, operator: 'delete-statement', diff: 'd', status});
  assert.equal(verdict({preconditions: 'impossible', original: 'proved', mutants: [m('a', 'proved')]}).strength, 'vacuous');
  assert.equal(verdict({preconditions: 'possible', original: 'open', mutants: []}).strength, 'unproved');
  assert.deepEqual(verdict({preconditions: 'notApplicable', original: 'proved', mutants: [m('a', 'pending'), m('b', 'refuted')]}),
    {strength: 'strong', survivors: []});
  assert.deepEqual(verdict({original: 'proved', mutants: [m('a', 'pending'), m('b', 'proved')]}),
    {strength: 'weak', survivors: [{id: 'b', operator: 'delete-statement', diff: 'd'}]});
});

test('a mutant the tool did not check is neither a survivor nor a kill', () => {
  const m = (id, status) => ({id, operator: 'delete-statement', diff: 'd', status});
  for (const status of ['unsupported', 'excluded', 'notRun', 'skip', 'skipped', 'internal', 'refused', 'error', 'missing']) {
    assert.equal(functionStatus({results: [{contract: 'C', function: 'f', status}, {contract: 'C', function: 'f', status: 'pending'}], errors: []}, 'C', 'f'), status);
    assert.deepEqual(verdict({original: 'proved', mutants: [m('a', 'refuted'), m('b', status)]}), {strength: 'incomplete', survivors: []});
  }
  assert.equal(verdict({original: 'proved', mutants: [m('a', 'unsupported'), m('b', 'proved')]}).strength, 'weak');
  assert.equal(verdict({original: 'proved', mutants: [m('a', 'pending'), m('b', 'refuted')]}).strength, 'strong');
  // No mutant checked at all is no evidence of strength.
  assert.deepEqual(verdict({preconditions: 'possible', original: 'proved', mutants: []}), {strength: 'incomplete', survivors: []});
});

test('overloads are selected by signature', () => {
  const row = (signature, status) => ({contract: 'C', function: 'f', signature, status});
  const report = {results: [row('f(uint)', 'proved'), row('f(address)', 'refuted')], errors: []};
  assert.ok(rowMatches(row('f(uint)'), 'C', 'f(uint256)'));
  assert.ok(!rowMatches(row('f(address)'), 'C', 'f(uint256)'));
  assert.equal(functionStatus(report, 'C', 'f(uint256)'), 'proved');
  assert.equal(functionStatus(report, 'C', 'f(address)'), 'refuted');
  assert.equal(functionStatus(report, 'C', 'f'), 'refuted');
});

test('a function proves only when every row proves', () => {
  const r = (status, fn = 'f') => ({contract: 'C', function: fn, status});
  assert.equal(functionStatus({results: [r('proved'), r('proved')], errors: []}, 'C', 'f'), 'proved');
  assert.equal(functionStatus({results: [r('proved'), r('open')], errors: []}, 'C', 'f'), 'open');
  assert.equal(functionStatus({results: [r('proved', 'g')], errors: []}, 'C', 'f'), 'missing');
  assert.equal(functionStatus({results: [], errors: [{reason: 'x'}]}, 'C', 'f'), 'error');
});

test('line diffs and default values', () => {
  assert.equal(lineDiff('a\nb\nc', 'a\nx\nc'), '@@ -2,1 +2,1 @@\n-b\n+x');
  assert.equal(defaultValue('uint256'), '0');
  assert.equal(defaultValue('bool'), 'false');
  assert.equal(defaultValue('address'), 'address(0)');
  assert.equal(defaultValue('string'), null);
  assert.equal(leanVerdict({strength: 'weak', survivors: [{id: 'C.f/x-1'}]}), '.weak ["C.f/x-1"]');
  assert.throws(() => leanVerdict({strength: 'unproved'}), /no Lean verdict/);
});

const SAMPLE = `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract S {
    struct P { uint256 a; uint256 b; }
    mapping(uint256 => P) ps;
    uint256 x;
    uint256 y;
    /// @custom:key ensures true
    function f(uint256 k, uint256 n) public returns (uint256) {
        require(n < 10);
        if (k == 0) { return 1; }
        P storage p = ps[k];
        p.a += n;
        x = y;
        y = x + n;
        return n - 1;
    }
    /// @custom:key ensures true
    function g() public { x = 1; y = 2; }
    function unspecified() public { x = 3; }
}
`;

test('every operator fires on a sample, and every mutant compiles', needsSolc, () => {
  const {functions} = mutateSource('S.sol', SAMPLE);
  assert.deepEqual(functions.map(f => f.function), ['f', 'g']);
  const ops = new Set(functions.flatMap(f => f.mutants.map(m => m.operator)));
  for (const op of ['comparison-off-by-one', 'bound-off-by-one', 'drop-require', 'drop-if-guard',
    'swap-operands', 'unchecked', 'storage-to-memory', 'delete-statement', 'compound-to-assign',
    'swap-state-writes', 'early-return', 'empty-body', 'default-return'])
    assert.ok(ops.has(op), `operator ${op} produced no compiling mutant`);
  for (const f of functions) for (const m of f.mutants) {
    assert.notEqual(m.text, SAMPLE);
    assert.ok(m.id.startsWith(`S.${f.function}/${m.operator}-`));
  }
  // `x = 1; y = 2;` writes independent variables: swapping them is equivalent, so not generated.
  assert.ok(!functions[1].mutants.some(m => m.operator === 'swap-state-writes'));
  // The unspecified function is never mutated.
  assert.ok(functions.every(f => f.mutants.every(m => !m.diff.includes('x = 3'))));
});

test('candidates that do not compile are discarded', needsSolc, () => {
  const {functions, discarded} = mutateSource('S.sol', SAMPLE);
  const ids = new Set(functions.flatMap(f => f.mutants.map(m => m.id)));
  // Deleting the declaration of `p` leaves `p.a += n` unbound.
  assert.ok(discarded.some(d => d.reason === 'does not compile' && d.operator === 'delete-statement'));
  for (const d of discarded) assert.ok(!ids.has(d.id));
});

const EDGES = `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract E {
    uint256 x;
    /// @custom:key ensures true
    function f(uint256 v) public payable returns (uint256 r) {
        require(msg.value < 1 ether);
        x += v /* note */ ;
        r = x;
    }
}
`;

test('named results, units and comments before a semicolon', needsSolc, () => {
  const [f] = mutateSource('E.sol', EDGES).functions;
  const by = op => f.mutants.filter(m => m.operator === op);
  assert.ok(by('early-return').some(m => m.text.includes('return r; x += v')));
  assert.ok(!by('bound-off-by-one').length, 'a literal with a unit is not shifted');
  assert.ok(by('delete-statement').some(m => !m.text.includes('x += v') && !m.text.includes('note')));
  assert.ok(by('unchecked').some(m => m.text.includes('unchecked { x += v /* note */ ; }')));
});

const OVERLOADS = `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract O {
    uint256 x;
    /// @custom:key ensures x == v
    function f(uint256 v) public { x = v; }
    /// @custom:key ensures x == 1
    function f(address a) public { x = 1; }
}
`;

test('drop-if-guard keeps the guarded statement; an empty body yields no body mutant', needsSolc, () => {
  const src = `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract G {
    uint256 x;
    /// @custom:key ensures true
    function f(bool ok) public {
        if (ok) { x = 1; }
        if (!ok) x = 2;
    }
    /// @custom:key ensures true
    function g() public {}
}
`;
  const [f, g] = mutateSource('G.sol', src).functions;
  const drops = f.mutants.filter(m => m.operator === 'drop-if-guard').map(m => m.diff.split('\n').slice(-1)[0].slice(1).trim());
  assert.deepEqual(drops, ['{ x = 1; }', 'x = 2;']);
  assert.ok(f.mutants.some(m => m.operator === 'delete-statement' && !m.text.includes('x = 1')));
  assert.deepEqual(g.mutants, []);
});

test('overloaded functions get distinct ids, files and selectors', needsSolc, () => {
  const {functions} = mutateSource('O.sol', OVERLOADS);
  assert.deepEqual(functions.map(f => f.selector), ['f(uint256)', 'f(address)']);
  assert.deepEqual(functions.map(f => f.key), ['O.f(uint256)', 'O.f(address)']);
  const ids = functions.flatMap(f => f.mutants.map(m => m.id));
  assert.equal(new Set(ids).size, ids.length);
  assert.equal(new Set(ids.map(mutantFile)).size, ids.length);
  assert.ok(ids.includes('O.f(uint256)/empty-body-1') && ids.includes('O.f(address)/empty-body-1'));
  assert.equal(mutantFile('O.f(uint256)/empty-body-1'), 'O.f_uint256___empty-body-1.sol');
});

test('committed mutants are exactly the mutator output', needsSolc, () => {
  for (const file of fixtures) {
    const {functions} = mutateSource(file, readFileSync(join(FIXTURES, file), 'utf8'));
    const dir = join(FIXTURES, 'mutants', basename(file, '.sol'));
    const want = functions.flatMap(f => f.mutants).map(m => [mutantFile(m.id), m.text]).sort();
    const have = readdirSync(dir).sort().map(n => [n, readFileSync(join(dir, n), 'utf8')]);
    assert.deepEqual(have, want, file);
  }
});

test('the report covers every fixture function and agrees with the recorded verdicts', () => {
  const key = r => `${r.source} ${r.name}`;
  assert.deepEqual(report.functions.map(key), expected.map(key));
  assert.deepEqual(report.errors, []);
  for (const [i, f] of report.functions.entries()) {
    assert.equal(f.strength, expected[i].strength, key(f));
    assert.deepEqual(f.survivors.map(s => s.id), expected[i].survivors, key(f));
    for (const s of f.survivors)
      assert.ok(existsSync(join(FIXTURES, 'mutants', basename(f.source, '.sol'), mutantFile(s.id))), s.id);
  }
});

test('the goal module carries the generated tables', () => {
  const text = readFileSync(LEAN_GOAL, 'utf8');
  assert.equal(replaceLeanBlock(text, leanBlock(expected, report)), text);
});

const live = process.env.SPEC_STRENGTH_LIVE === '1' && compiler ? {timeout: 3_600_000}
  : {skip: 'set SPEC_STRENGTH_LIVE=1 (needs Lean and soljson)'};
test('a fresh run reproduces the committed report', live, async () => {
  const scratch = mkdtempSync(join(tmpdir(), 'spec-strength-test-'));
  try {
    const fresh = await specStrength(fixtures.map(f => join(FIXTURES, f)), {mutants: scratch, jobs: 3});
    const strip = r => r.functions.map(({source, name, strength, survivors, killed}) =>
      ({source, name, strength, survivors, killed}));
    assert.deepEqual(fresh.errors, []);
    assert.deepEqual(strip(fresh), strip(report));
  } finally { rmSync(scratch, {recursive: true, force: true}); }
});

// Mutation kills: each test below fails under a one-change mutant of spec-strength.mjs
// that the tests above accept.

test('an impossible precondition is vacuous even when the original is unproved', () => {
  assert.equal(verdict({preconditions: 'impossible', original: 'open', mutants: []}).strength, 'vacuous');
});

test('a refuted row wins over a pending one', () => {
  const r = status => ({contract: 'C', function: 'f', status});
  assert.equal(functionStatus({results: [r('pending'), r('refuted')], errors: []}, 'C', 'f'), 'refuted');
});

test('rows match on the contract, and int256 is int', () => {
  const row = {contract: 'C', function: 'f', signature: 'f(int)', status: 'proved'};
  assert.ok(!rowMatches(row, 'D', 'f'));
  assert.ok(rowMatches(row, 'C', 'f(int256)'));
});

test('each generated table comes from its own source, and a missing block is refused', () => {
  const row = strength => ({source: 'A.sol', name: 'A.f', strength, survivors: []});
  const [recorded, reported] = leanBlock([row('strong')], {functions: [row('vacuous')]}).split('def reported');
  assert.match(recorded, /"A\.f", \.strong⟩/);
  assert.match(reported, /"A\.f", \.vacuous⟩/);
  assert.throws(() => replaceLeanBlock('no block', 'x'), /no generated block/);
});

const FAULTY = `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;
contract C {
    uint256 x;
    /// @custom:key ensures x == 1
    function f() public { x = 1; }
    /// @custom:key ensures true
    function g() public {}
}
`;

// Stands in for verify.mjs and test-solidity.mjs: the original proves and every mutant is
// pending, except for the injected fault.
const verifierStub = fault => `
const fault = ${JSON.stringify(fault)}, args = process.argv.slice(2);
const stage = args.includes('--audit-preconditions') ? 'audit' : args.includes('--function') ? 'mutant' : 'original';
if (fault === stage + '-crash') process.exit(1);
const status = fault === stage + '-open' ? 'open' : fault === stage + '-unsupported' ? 'unsupported'
  : stage === 'mutant' ? 'pending' : 'proved';
const results = ['f', 'g'].map(f => ({contract: 'C', function: f, status, preconditions: 'possible'}));
console.log(JSON.stringify({results, errors: fault === stage + '-errors' ? [{reason: 'injected'}] : []}));
`;

/** Run `use(tool, file, options)` on a copy of the tool whose verifier has `fault`. */
async function withFault(fault, source, use) {
  const root = mkdtempSync(join(tmpdir(), 'spec-strength-fault-'));
  try {
    const dir = join(root, 'scripts/spec-strength');
    mkdirSync(dir, {recursive: true});
    for (const f of ['spec-strength.mjs', 'mutate.mjs']) copyFileSync(new URL(f, import.meta.url), join(dir, f));
    for (const f of ['verify.mjs', 'test-solidity.mjs']) writeFileSync(join(root, 'scripts', f), verifierStub(fault));
    const file = join(root, 'C.sol');
    writeFileSync(file, source);
    const tool = await import(pathToFileURL(join(dir, 'spec-strength.mjs')).href);
    return await use(tool, file, {solkey: solkeyRoot(), soljson: soljsonDir(), out: join(root, 'out.json')});
  } finally { rmSync(root, {recursive: true, force: true}); }
}
const ONLY_F = FAULTY.replace(/ {4}\/\/\/ @custom:key ensures true\n.*\n/, '');
const faultyReport = fault => withFault(fault, ONLY_F, (tool, file, options) => tool.specStrength([file], options));
const exitCode = (fault, source = ONLY_F) => withFault(fault, source, (tool, file, o) =>
  tool.main([file, '--solkey', o.solkey, '--soljson', o.soljson, '--out', o.out]));

test('without a fault, pending kills are counted as pending and the run exits 0', needsSolc, async () => {
  const {functions: [f], errors} = await faultyReport('none');
  assert.deepEqual(errors, []);
  assert.ok(f.mutants > 0);
  assert.deepEqual([f.strength, f.refuted, f.pending, f.unchecked], ['strong', 0, f.mutants, 0]);
  assert.equal(await exitCode('none'), 0);
});

test('an unproved original is not mutated, and the run exits 1', needsSolc, async () => {
  const {functions: [f], errors} = await faultyReport('original-open');
  assert.deepEqual(errors, []);
  assert.deepEqual([f.strength, f.original, f.pending, f.killed], ['unproved', 'open', 0, {}]);
  assert.equal(await exitCode('original-open'), 1);
});

test('an unchecked mutant is counted and reported', needsSolc, async () => {
  const {functions: [f], errors} = await faultyReport('mutant-unsupported');
  assert.deepEqual([f.strength, f.unchecked, f.killed], ['incomplete', f.mutants, {}]);
  assert.equal(errors.length, f.mutants);
  assert.ok(errors.every(e => e.stage === 'mutant' && e.reason === 'mutant not checked: unsupported'));
});

test('a mutant whose verifier crashes is an error, not a kill', needsSolc, async () => {
  const {functions: [f], errors} = await faultyReport('mutant-crash');
  assert.deepEqual([f.strength, f.pending, f.unchecked], ['incomplete', 0, f.mutants]);
  assert.equal(errors.length, f.mutants);
});

test('verifier errors are reported at every stage, and the run exits 1', needsSolc, async () => {
  for (const stage of ['audit', 'original', 'mutant']) {
    const {functions: [f], errors} = await faultyReport(`${stage}-errors`);
    assert.equal(f.strength, 'strong', stage);
    assert.equal(errors.length, stage === 'mutant' ? f.mutants : 1, stage);
    assert.ok(errors.every(e => e.stage === stage && e.reason === 'injected'), stage);
  }
  assert.equal(await exitCode('audit-errors'), 1);
});

test('a function without mutants is incomplete, and the run exits 1', needsSolc, async () => {
  const report = await withFault('none', FAULTY, (tool, file, options) => tool.specStrength([file], options));
  assert.deepEqual(report.errors, []);
  assert.deepEqual(report.functions.map(f => f.strength), ['strong', 'incomplete']);
  assert.equal(await exitCode('none', FAULTY), 1);
});
