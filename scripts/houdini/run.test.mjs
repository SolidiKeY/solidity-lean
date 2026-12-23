import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync, writeFileSync, rmSync} from 'node:fs';
import {join, resolve, dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {candidate, coverageErrors, failures, houdini, instrument, main, natspecCandidates, obligations, run} from './run.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const fixture = resolve(here, 'Counter.sol');
const verify = `node ${resolve(here, 'fake-verify.mjs')}`;
const cands = () => ['x == y', '/// @custom:key invariant z == 2', 'z == 1'].map(candidate);

test('candidates: NatSpec lines, expressions and loop objects', () => {
  assert.deepEqual(candidate('/// @custom:key invariant x == y'), {text: 'x == y'});
  assert.deepEqual(candidate(' x == y '), {text: 'x == y'});
  assert.deepEqual(candidate({text: 'i <= n', loop: 12}), {text: 'i <= n', loop: 12});
  assert.throws(() => candidate(3));
  assert.deepEqual(natspecCandidates(readFileSync(fixture, 'utf8'), 'Counter'),
    [{text: 'x == y'}, {text: 'z == 2'}, {text: 'z == 1'}]);
});

test('the result is a set the check accepted as a whole', () => {
  const [a, b, c] = ['a', 'b', 'c'].map(text => ({text}));
  const fail = [{function: 'f', status: 'pending'}];
  // b fails alone; {a, c} fails as a whole though each passes alone.
  const check = set => set.includes(b) || (set.includes(a) && set.includes(c)) ? fail : [];
  const r = houdini([a, b, c], check);
  assert.deepEqual(r.kept, [a]);
  assert.deepEqual(r.dropped.map(d => [d.candidate.text, d.round]), [['b', 1], ['c', 2]]);
  assert.equal(check(r.kept).length, 0);
  assert.equal(houdini([a, b, c], check, 1).kept, null);
  assert.deepEqual(houdini([], () => []).kept, []);
  const empty = houdini([], () => fail);
  assert.equal(empty.kept, null);
  assert.equal(empty.fixpoint, false);
});

test('instrumenting changes only the invariants and adds a missing constructor', () => {
  const src = readFileSync(fixture, 'utf8');
  const out = instrument(src, 'Counter', [{text: 'x == y'}, {text: 'i <= 3', loop: 25}]);
  assert.equal(out.match(/@custom:key invariant/g).length, 2);
  assert.match(out, /\/\/\/ @custom:key invariant x == y\ncontract Counter/);
  assert.match(out, /\/\/\/ @custom:key invariant i <= 3\n\s*for \(uint i = 0; i < 3; i\+\+\)/);
  assert.doesNotMatch(out, /requires/);
  assert.equal(out.replace(/^.*@custom:key invariant.*\n/gm, ''), src.replace(/^.*@custom:key invariant.*\n/gm, ''));
  assert.throws(() => instrument(src, 'Counter', [{text: 'z <= 2', loop: 20}]), /does not start a loop/);
  const q = instrument('contract Q {\n    uint x;\n    function f(uint x /* c */) public {}\n}', 'Q', [{text: 'x == 1'}]);
  assert.equal(q, '/// @custom:key invariant x == 1\ncontract Q {\n    constructor() {}\n    uint x;\n    function f(uint x /* c */) public {}\n}');
  const hidden = '/* contract Q {\n} */\n// contract Q {}\ncontract Q {\n    constructor() {}\n}';
  assert.match(instrument(hidden, 'Q', [{text: 'x == 1'}]), /\/\/\/ @custom:key invariant x == 1\ncontract Q \{\n    constructor/);
  assert.throws(() => instrument('/** @custom:key invariant w == 0 */\ncontract Q {\n    constructor() {}\n}', 'Q', [{text: 'x == 1'}]),
    /does not manage/);
  const body = 'contract Q is B {\n    constructor() {}\n}';
  assert.throws(() => instrument(body, 'Q', [{text: 'x == 1'}]), /inherits/);
  assert.throws(() => instrument('/** @dev c */ contract Q {\n    constructor() {}\n}', 'Q', [{text: 'x == 1'}]), /must start its line/);
  assert.throws(() => instrument('/// @custom:key\n///   invariant w == 0\ncontract Q {\n    constructor() {}\n}', 'Q', [{text: 'x == 1'}]),
    /does not manage/);
  const loop = 'contract Q {\n    constructor() {}\n    function f() public {\n        /* c */ for (;;) {}\n    }\n}';
  assert.throws(() => instrument(loop, 'Q', [{text: 'x == 1', loop: 4}]), /does not start a loop/);
});

test('every entry point must have a row; verify may not select functions', () => {
  const src = readFileSync(fixture, 'utf8');
  assert.deepEqual(obligations(src, 'Counter'), ['constructor', 'copy', 'set', 'poke', 'spin']);
  assert.deepEqual(obligations('contract Q { function f(function() internal cb) public {} }', 'Q'),
    ['constructor', 'f']);
  const special = 'contract R {\n    uint x;\n    receive() external payable { x = 1; }\n    function g(\n        uint a // internal\n    ) {}\n    function h() private {}\n}';
  assert.deepEqual(obligations(special, 'R'), ['constructor', 'receive', 'g']);
  assert.deepEqual(obligations('contract I { uint x; function g() public {} string s = "function k() public"; }', 'I'),
    ['constructor', 'g']);
  assert.deepEqual(failures([{function: 'constructor', status: 'proved'}], new Set(), ['constructor', 'f']),
    [{function: 'f', status: 'missing'}]);
  assert.throws(() => main([fixture, '--contract', 'Counter', '--natspec', '--', '--function', 'constructor']),
    /cannot be passed to verify/);
});

test('Houdini over verify keeps only the true and inductive candidate', () => {
  const result = run(fixture, 'Counter', cands(), {verify});
  assert.deepEqual(result.kept, [{text: 'x == y'}]);
  assert.deepEqual(result.dropped.map(d => [d.candidate.text, d.round, d.row.function]),
    [['z == 2', 1, 'constructor'], ['z == 1', 2, 'poke']]);
  assert.equal(result.fixpoint, true);
  assert.deepEqual(result.unchecked, []);
});

test('a function failing with no candidate drops every candidate unless --allow-unchecked', () => {
  const src = readFileSync(fixture, 'utf8').replace('    function helper()', '    function broken() public pure { assert(false); }\n\n    function helper()');
  const file = join(here, '.houdini-test-Broken.sol');
  writeFileSync(file, src);
  try {
    const plain = run(file, 'Counter', cands(), {verify});
    assert.equal(plain.kept, null);
    assert.equal(plain.fixpoint, false);
    const opted = run(file, 'Counter', cands(), {verify, allowUnchecked: true});
    assert.equal(opted.kept, null);
    assert.equal(opted.fixpoint, false);
    assert.deepEqual(opted.remaining, [{text: 'x == y'}]);
    assert.deepEqual(opted.unchecked, ['broken']);
  } finally { rmSync(file, {force: true}); }
});

test('H10387 mixed comments leave the shadowing parameter and assignment intact', () => {
  const src = readFileSync(join(here, 'Binding.sol'), 'utf8');
  const body = src.slice(src.indexOf('contract Binding'));
  const out = instrument(src, 'Binding', [candidate('x == y')]);
  assert.ok(body.includes('uint // /*\n        x /* parameter */'));
  assert.ok(out.endsWith(body));
  assert.deepEqual(obligations(out, 'Binding'), ['constructor', 'copy', 'set', 'poke', 'shadow']);
  assert.throws(() => instrument(src, 'Binding', [candidate('true\n/// @custom:key requires false')]));
  assert.throws(() => run(fixture, 'Counter', [], {verifyArgs: ['--contract', 'Other']}));
  assert.deepEqual(failures([{function: 'fallback', status: 'internal'}], new Set(), ['fallback']),
    [{function: 'fallback', status: 'missing'}]);
});

test('loop candidates come from checked loops, never comments or internal helpers', () => {
  const src = 'contract Q {\n function f() public {\n /// @custom:key invariant x == y\n while (x < y) {}\n }\n}';
  assert.deepEqual(natspecCandidates(src, 'Q'), [{text: 'x == y', loop: 4}]);
  for (const bad of [src.replace('public', 'private'), src.replace('///', '/*').replace('{}', '{} */')])
    assert.throws(() => instrument(bad, 'Q', [{text: 'true', loop: 4}]));
});

test('mutually supporting candidates survive a failed constructor or step', () => {
  for (const fn of ['constructor', 'swap']) {
    const result = houdini(['x', 'y', 'bad'], set => {
      if (set.includes('bad')) return [{function: fn, status: 'refuted'}];
      if (set.length === 1) return [{function: 'swap', status: 'refuted'}];
      return [];
    });
    assert.deepEqual(result.kept, ['x', 'y']);
  }
  assert.deepEqual(houdini(['bad'], set => set.map(() => ({function: 'f'})), 1).kept, []);
});

test('a public overload cannot license an unchecked loop in an internal function', () => {
  const src = 'contract Q {\n function f() public {}\n function f(uint x) internal {\n while (x == 0) {}\n }\n}';
  assert.throws(() => instrument(src, 'Q', [{text: 'false', loop: 4}]), /checked entry point/);
});

test('two failed clauses cannot hide an inductive pair on the same row', () => {
  const check = set => set.includes('b') || set.includes('c') || set.includes('x') !== set.includes('y')
    ? [{function: 'swap', status: 'pending'}] : [];
  assert.deepEqual(houdini(['x', 'y', 'b', 'c'], check).kept, ['x', 'y']);
});

test('different functions reject independent candidates in the same round', () => {
  const check = set => ['left', 'right'].flatMap(fn =>
    set.includes(fn) ? [{function: fn, status: 'pending'}] : []);
  const result = houdini(['left', 'keep', 'right'], check, 2);
  assert.deepEqual(result.kept, ['keep']);
  assert.deepEqual(result.dropped.map(d => [d.candidate, d.round, d.row.function]),
    [['left', 1, 'left'], ['right', 1, 'right']]);
});

test('each obligation needs its own certified declaration and specification', () => {
  const names = ['constructor', 'copy', 'set', 'poke', 'shadow'];
  const nodes = names.map((name, id) => ({name, id: id + 1, nodeType: 'FunctionDefinition',
    kind: id ? 'function' : 'constructor', visibility: id === 2 ? 'external' : 'public'}));
  const snapshot = {compiled: {ast: {nodes: [{nodeType: 'ContractDefinition', name: 'Binding', nodes,
    documentation: {text: cands().map(c => '@custom:key invariant ' + c.text).join('\n')}}]}},
    sourceSha256: 'source', compilationSha256: 'inputs'};
  const rows = nodes.map(f => ({function: f.name, sourceId: f.id, contract: 'Binding',
    sourceHash: 'source', compilationSha256: 'inputs', verification: 'certified', status: 'proved', tag: 'specified'}));
  const errors = rs => coverageErrors(snapshot, 'Binding', cands(), rs);
  assert.deepEqual(errors(rows), []);
  for (const row of rows) {
    const rest = rows.filter(r => r !== row);
    assert.deepEqual(failures(rest, new Set(), names), [{function: row.function, status: 'missing'}]);
    assert.equal(errors(rest)[0].function, row.function);
    assert.equal(errors([...rows, row])[0].function, row.function);
    for (const change of [{tag: 'diamond'}, {sourceId: -1}, {contract: 'Other'}, {verification: 'fast'},
      {function: 'other'}, {sourceHash: 'wrong'}, {compilationSha256: 'wrong'}, {status: 'internal'}])
      assert.equal(errors([...rest, {...row, ...change}])[0].function, row.function);
  }
  assert.throws(() => coverageErrors(snapshot, 'Binding', [...cands(), {loop: 4, text: 'true'}], rows), /loop invariant/);
});

test('refuse to truncate continued invariant clauses', () => {
  const doc = '/// @custom:key invariant true\n/// && false\n';
  for (const src of [doc + 'contract Q {\n constructor() {}\n}',
    'contract Q {\n function f() public {\n' + doc + ' while (false) {}\n }\n}']) {
    assert.throws(() => natspecCandidates(src, 'Q'), /multiline/);
    assert.throws(() => instrument(src, 'Q', []), /multiline/);
  }
  assert.deepEqual(obligations('contract Q {\n function f(uint internal$x) public {}\n}', 'Q'), ['constructor', 'f']);
});
