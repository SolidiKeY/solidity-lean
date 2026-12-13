import {test} from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync, writeFileSync, mkdtempSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve, dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {candidate, failures, houdini, instrument, natspecCandidates, run} from './run.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const fixture = resolve(here, 'Counter.sol');
const verify = `node ${resolve(here, 'fake-verify.mjs')}`;

test('candidates: NatSpec lines, expressions and loop objects', () => {
  assert.deepEqual(candidate('/// @custom:key invariant x == y'), {text: 'x == y'});
  assert.deepEqual(candidate(' x == y '), {text: 'x == y'});
  assert.deepEqual(candidate({text: 'i <= n', loop: 12}), {text: 'i <= n', loop: 12});
  assert.throws(() => candidate(3));
  assert.deepEqual(natspecCandidates(readFileSync(fixture, 'utf8'), 'Counter'),
    [{text: 'x == y'}, {text: 'z == 2'}, {text: 'z == 1'}]);
});

test('the filter drops to the fixpoint, within the rounds', () => {
  const [a, b, c] = ['a', 'b', 'c'].map(text => ({text}));
  // b fails at once; c fails only once b is gone.
  const check = (x, kept) => x === b || (x === c && !kept.includes(b)) ? [{function: 'f', status: 'pending'}] : [];
  assert.deepEqual(houdini([a, b, c], check),
    {kept: [a], dropped: [{candidate: b, round: 1, row: {function: 'f', status: 'pending'}},
      {candidate: c, round: 2, row: {function: 'f', status: 'pending'}}], rounds: 3, fixpoint: true});
  assert.deepEqual(houdini([a, b, c], check, 2).kept, null);
  assert.deepEqual(houdini([a, b, c], check, 2).remaining, [a]);
});

test('instrumenting: one invariant, the other kept candidates required by exposed functions', () => {
  const src = readFileSync(fixture, 'utf8');
  const [xy, z2] = [{text: 'x == y'}, {text: 'z == 2'}];
  const out = instrument(src, 'Counter', xy, [xy, z2]);
  assert.equal(out.match(/@custom:key invariant/g).length, 1);
  assert.match(out, /\/\/\/ @custom:key invariant x == y\ncontract Counter/);
  assert.equal(out.match(/@custom:key requires z == 2/g).length, 4);
  assert.doesNotMatch(out, /requires z == 2\n\s*function helper/);
  assert.doesNotMatch(out, /requires z == 2\n\s*constructor/);
  assert.throws(() => instrument(src, 'Counter', {text: 'z <= 2', loop: 20}, [xy]), /does not start a loop/);
  const loop = instrument(src, 'Counter', {text: 'i <= 3', loop: 25}, [xy]);
  assert.match(loop, /\/\/\/ @custom:key invariant i <= 3\n\s*for \(uint i = 0; i < 3; i\+\+\)/);
  assert.doesNotMatch(loop, /invariant x == y/);
});

test('Houdini over verify keeps only the true and inductive candidate', () => {
  const dir = mkdtempSync(join(tmpdir(), 'houdini-test-'));
  try {
    const cands = join(dir, 'c.json');
    writeFileSync(cands, JSON.stringify(['x == y', '/// @custom:key invariant z == 2', 'z == 1']));
    const result = run(fixture, 'Counter', JSON.parse(readFileSync(cands, 'utf8')).map(candidate), {verify});
    assert.deepEqual(result.kept, [{text: 'x == y'}]);
    assert.deepEqual(result.dropped.map(d => [d.candidate.text, d.round, d.row.function]),
      [['z == 2', 1, 'constructor'], ['z == 1', 2, 'poke']]);
    assert.equal(result.fixpoint, true);
    assert.deepEqual(result.unchecked, []);
  } finally { rmSync(dir, {recursive: true, force: true}); }
});

test('a parameter that shadows a candidate keeps it from being required there', () => {
  const src = 'contract P {\n    uint x;\n    uint y;\n    constructor() {}\n    function f(uint x) public { y = x; }\n    function g(uint z) public {}\n}';
  const [x0, y0] = [{text: 'x == 0'}, {text: 'y == 0'}];
  const out = instrument(src, 'P', y0, [x0, y0]);
  assert.doesNotMatch(out, /requires x == 0\n\s*function f/);
  assert.match(out, /requires x == 0\n\s*function g/);
});

test('a contract with no constructor is given the empty one; a missing constructor row fails', () => {
  const out = instrument('contract Q {\n    uint x;\n    function f() public {}\n}', 'Q', {text: 'x == 1'}, []);
  assert.match(out, /contract Q \{\n    constructor\(\) \{\}\n/);
  assert.deepEqual(failures([{function: 'f', status: 'proved'}]), [{function: 'constructor', status: 'missing'}]);
  assert.deepEqual(failures([{function: 'constructor', status: 'proved'}]), []);
});

test('a function failing with no candidate drops every candidate unless --allow-unchecked', () => {
  const src = readFileSync(fixture, 'utf8').replace('    function helper()', '    function broken() public pure { assert(false); }\n\n    function helper()');
  const file = join(here, '.houdini-test-Broken.sol');
  writeFileSync(file, src);
  try {
    const cands = ['x == y', 'z == 2', 'z == 1'].map(candidate);
    assert.deepEqual(run(file, 'Counter', cands, {verify}).kept, []);
    const opted = run(file, 'Counter', cands, {verify, allowUnchecked: true});
    assert.deepEqual(opted.kept, [{text: 'x == y'}]);
    assert.deepEqual(opted.unchecked, ['broken']);
  } finally { rmSync(file, {force: true}); }
});
