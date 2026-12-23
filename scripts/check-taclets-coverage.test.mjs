import test from 'node:test';
import assert from 'node:assert/strict';
import {CLASSES, coverage, exitCode, render} from './check-taclets-coverage.mjs';

// ids and positions are fresh for every node, so that no two fixtures share them
let next = 1;
const at = (n) => ({...n, id: next++, src: `${next * 7}:5:0`, line: next});
const type = (typeString) => ({typeDescriptions: {typeString}});
const param = (name, t = 'uint256') => at({nodeType: 'VariableDeclaration', name, ...type(t)});
const num = (value) => ({nodeType: 'Literal', kind: 'number', value, src: `${next++}:1:0`, ...type(`int_const ${value}`)});
const use = (d, t = 'uint256') => ({nodeType: 'Identifier', name: d.name, referencedDeclaration: d.id, ...type(t)});
const ret = (expression) => at({nodeType: 'Return', expression});
const fn = (name, value, {params = [], doc, visibility = 'public', body} = {}) => at({
  nodeType: 'FunctionDefinition', kind: 'function', name, visibility, stateMutability: 'pure',
  parameters: {nodeType: 'ParameterList', parameters: params},
  returnParameters: {nodeType: 'ParameterList', parameters: []},
  body: {nodeType: 'Block', src: `${next++}:9:0`, statements: body ?? [ret(num(value))]},
  ...(doc ? {documentation: at({nodeType: 'StructuredDocumentation', text: doc})} : {})});
const fixture = (name, nodes) => ({ast: {nodes: [at({nodeType: 'ContractDefinition', name, nodes})]}});
const rows = (o) => Object.entries(o).flatMap(([file, fs]) => Object.entries(fs)
  .map(([f, status]) => ['taclets', file, f, status, 'diamond', ''].join('\t'))).join('\n') + '\n';
/** Runs one TestSuite function `f` against the functions of the taclets file `A`. */
const one = (suite, taclet, there, here = 'derived') => coverage(
  {TestSuite: fixture('TestSuite', [suite]), A: fixture('A', taclet)},
  rows({TestSuite: {f: here}, A: there}))[0];

test('same body with the same status, whatever the ids, positions and prose', () => {
  const r = one(fn('f', '1', {doc: 'One prose.\n@custom:key box'}), [fn('f', '1', {doc: '@custom:key box'})], {f: 'derived'});
  assert.equal(r.class, 'same-status');
  assert.equal(r.lost, false);
  assert.equal(one(fn('f', '1'), [fn('f', '1')], {f: 'refuted'}, 'refuted').class, 'same-status');
});

test('same body with a different status names both', () => {
  const r = one(fn('f', '1'), [fn('f', '1')], {f: 'refuted'});
  assert.equal(r.class, 'different-status');
  assert.equal(r.lost, true);
  assert.match(render([r]), /f\(\): TestSuite derived; A\.f refuted/);
  assert.equal(one(fn('f', '1'), [fn('f', '1')], {f: 'derived'}, 'refuted').class, 'different-status');
});

test('a changed body or tag is no counterpart, even when derived', () => {
  const body = one(fn('f', '1'), [fn('f', '2')], {f: 'derived'});
  assert.equal(body.class, 'changed');
  assert.deepEqual(body.matches[0].changes, ['body']);
  assert.equal(body.lost, false);
  const tag = one(fn('f', '1', {doc: '@custom:key box'}), [fn('f', '1')], {f: 'derived'});
  assert.equal(tag.class, 'changed');
  assert.deepEqual(tag.matches[0].changes, ['tag']);
  assert.equal(one(fn('f', '1'), [fn('f', '2')], {f: 'pending'}).class, 'changed');
  assert.equal(one(fn('f', '1'), [fn('f', '2')], {f: 'pending'}).lost, true);
});

test('pending in taclets', () => {
  const r = one(fn('f', '1'), [fn('f', '1')], {f: 'pending'});
  assert.equal(r.class, 'pending');
  assert.equal(r.lost, true);
  assert.equal(one(fn('f', '1'), [fn('f', '1')], {f: 'pending'}, 'refuted').lost, false);
});

test('unsupported, excluded, skipped or internal in taclets', () => {
  for (const status of ['unsupported', 'excluded', 'skip'])
    assert.equal(one(fn('f', '1'), [fn('f', '1')], {f: status}).class, 'not-stated');
  const r = one(fn('f', '1'), [fn('f', '1', {visibility: 'internal'})], {});
  assert.equal(r.class, 'not-stated');
  assert.equal(r.matches[0].status, 'internal');
  assert.equal(r.lost, true);
});

test('absent upstream: a rename with the same body is not guessed', () => {
  const r = one(fn('f', '1'), [fn('g', '1')], {g: 'derived'});
  assert.equal(r.class, 'absent');
  assert.equal(r.lost, false);
  assert.match(render([r]), /f\(\): TestSuite derived; no match/);
});

test('an overload is matched by its parameter types and its __solc name', () => {
  const [a, b] = [fn('f', '1', {params: [param('x')]}), fn('f', '2', {params: [param('x', 'bool')]})];
  const [c, d] = [fn('f', '2', {params: [param('x', 'bool')]}), fn('f', '1', {params: [param('x')]})];
  const results = coverage({TestSuite: fixture('TestSuite', [a, b]), A: fixture('A', [c, d])}, rows({
    TestSuite: {[`f__solc${a.id}`]: 'derived', [`f__solc${b.id}`]: 'derived'},
    A: {[`f__solc${c.id}`]: 'pending', [`f__solc${d.id}`]: 'derived'}}));
  assert.deepEqual(results.map((r) => [r.signature, r.class, r.matches.map((m) => m.lean)]),
    [['f(uint256)', 'same-status', [`f__solc${d.id}`]], ['f(bool)', 'pending', [`f__solc${c.id}`]]]);
  const other = one(fn('f', '1', {params: [param('x')]}), [fn('f', '1', {params: [param('x', 'bool')]})], {f: 'derived'});
  assert.equal(other.class, 'absent');
  assert.deepEqual(other.overloads, ['A.f(bool)']);
});

test('a match in two files lists both, and an unchanged one decides', () => {
  const run = (statusA, bodyB, statusB) => coverage({TestSuite: fixture('TestSuite', [fn('f', '1')]),
    A: fixture('A', [fn('f', '1')]), B: fixture('B', [fn('f', bodyB)])},
  rows({TestSuite: {f: 'derived'}, A: {f: statusA}, B: {f: statusB}}))[0];
  const both = run('pending', '1', 'derived');
  assert.equal(both.class, 'same-status');
  assert.equal(both.lost, false);
  assert.match(render([both]), /A\.f pending; B\.f derived/);
  const changed = run('pending', '2', 'derived');
  assert.equal(changed.class, 'pending');
  assert.equal(changed.lost, true); // B's theorem is about another body
  assert.match(render([changed]), /A\.f pending; B\.f derived \[changed body\]/);
});

test('the contract\'s own name and the metadata of one fixture format are no change', () => {
  const suite = fn('f', '1', {body: [ret({nodeType: 'Identifier', name: 'p', ...type('struct TestSuite.P storage ref')})]});
  const there = fn('f', '1', {body: [ret({nodeType: 'Identifier', name: 'p', commonType: {},
    typeDescriptions: {typeString: 'struct A.P storage ref', typeIdentifier: 't_struct$_P_$9'}})]});
  assert.equal(one(suite, [there], {f: 'derived'}).class, 'same-status');
  const text = (value, more) => fn('f', '1', {body: [ret({nodeType: 'Literal', kind: 'string', value, ...more})]});
  assert.equal(one(text('a'), [text('a', {hexValue: '61'})], {f: 'derived'}).class, 'same-status');
  assert.equal(one(text(undefined, {hexValue: 'ff'}), [text(undefined, {hexValue: 'fe'})], {f: 'derived'}).class, 'changed');
});

test('a changed helper under an unchanged body is noted', () => {
  const file = (name, value) => {
    const h = fn('h', value, {visibility: 'internal'});
    return fixture(name, [h, fn('f', '1', {body: [ret(use(h))]})]);
  };
  const run = (value) => coverage({TestSuite: file('TestSuite', '1'), A: file('A', value)},
    rows({TestSuite: {f: 'derived'}, A: {f: 'derived'}}))[0];
  assert.deepEqual(run('1').matches[0].uses, []);
  assert.deepEqual(run('2').matches[0].uses, ['h()']);
  assert.match(render([run('2')]), /A\.f derived \[uses changed h\(\)\]/);
});

test('of two used declarations with one name, a change of either is noted', () => {
  const file = (name, first) => {
    const [a, b] = [fn('add', first, {visibility: 'internal'}), fn('add', '2', {visibility: 'internal'})];
    const lib = (l, d) => at({nodeType: 'ContractDefinition', contractKind: 'library', name: l, nodes: [d]});
    const f = fixture(name, [fn('f', '1', {body: [ret(use(a)), ret(use(b))]})]);
    f.ast.nodes.push(lib('L1', a), lib('L2', b));
    return f;
  };
  const uses = (first) => coverage({TestSuite: file('TestSuite', '1'), A: file('A', first)},
    rows({TestSuite: {f: 'derived'}, A: {f: 'derived'}}))[0].matches[0].uses;
  assert.deepEqual(uses('1'), []);
  assert.deepEqual(uses('3'), ['add()']);
});

test('modifiers, returns, payability, loop clauses and contract clauses count', () => {
  const changes = (more) => one(fn('f', '1'), [{...fn('f', '1'), ...more}], {f: 'derived'}).matches[0].changes;
  assert.deepEqual(changes({}), []);
  assert.deepEqual(changes({modifiers: [{nodeType: 'ModifierInvocation', modifierName: {name: 'm'}}]}), ['body']);
  assert.deepEqual(changes({returnParameters: {nodeType: 'ParameterList', parameters: [param('r')]}}), ['body']);
  assert.deepEqual(changes({stateMutability: 'payable'}), ['body']);
  const loop = (clause) => fn('f', '1', {body: [{nodeType: 'WhileStatement', loopSpec: [clause]}]});
  assert.equal(one(loop('invariant i <= n'), [loop('invariant i < n')], {f: 'derived'}).class, 'changed');
  const specified = fixture('A', [fn('f', '1')]);
  specified.ast.nodes[0].documentation = {text: '@custom:key invariant x == 0'};
  const r = coverage({TestSuite: fixture('TestSuite', [fn('f', '1')]), A: specified},
    rows({TestSuite: {f: 'derived'}, A: {f: 'derived'}}))[0];
  assert.deepEqual(r.matches[0].changes, ['tag']);
});

test('only --strict fails, and only on a surviving derived function', () => {
  const lost = [one(fn('f', '1'), [fn('f', '1')], {f: 'pending'})];
  const fine = [one(fn('f', '1'), [fn('f', '1')], {f: 'derived'}), one(fn('f', '1'), [], {})];
  assert.deepEqual([exitCode(lost, false), exitCode(lost, true), exitCode(fine, true)], [0, 1, 0]);
});

test('only derived and refuted functions are reported, and the counts end the report', () => {
  const results = coverage({TestSuite: fixture('TestSuite', [fn('f', '1'), fn('g', '1'), fn('s', '1')]),
    A: fixture('A', [fn('f', '1')])}, rows({TestSuite: {f: 'derived', g: 'refuted', s: 'skip'}, A: {f: 'derived'}}));
  assert.deepEqual(results.map((r) => r.name), ['f', 'g']);
  const counts = render(results).split('## count per class\n')[1].split('\n');
  assert.equal(counts.length, Object.keys(CLASSES).length + 2);
  assert.equal(counts[0], 'same body with the same status: 1 (1 derived, 0 refuted in TestSuite)');
  assert.equal(counts[5], 'absent upstream: 1 (0 derived, 1 refuted in TestSuite)');
  assert.equal(counts[6], 'total: 2');
});

test('rows and fixtures that disagree are an error', () => {
  assert.throws(() => one(fn('f', '1'), [fn('f', '1')], {}), /A\.f has no row/);
  assert.throws(() => one(fn('f', '1'), [fn('f', '1')], {f: 'derived', g: 'derived'}), /A\.g is in expected\.tsv but not/);
  assert.throws(() => one(fn('f', '1'), [fn('f', '1')], {f: 'proved'}), /unknown status/);
});
