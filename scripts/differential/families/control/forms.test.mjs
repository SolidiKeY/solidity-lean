import test from 'node:test';
import assert from 'node:assert/strict';
import {FORM_NAMES, MAX_SIZE, generate, generateForms, buildForm, declarationsFor, renderForms} from './forms.mjs';
import {seeded, minimize} from '../../generate.mjs';

// Each catalogue obligation and a text marker that only its form produces.
const MARKERS = {
  'error-none': 'revert FormNone();', 'error-one': 'revert FormOne(a);', 'error-two': 'revert FormTwo(a,',
  'error-helper': '= formRaise(', 'require-message': '"form require");', 'revert-message': 'revert("form revert");',
  'revert-bare': 'revert();', 'try-returns-one': 'returns (uint256 v) { a = (v + 1)',
  'try-returns-two': 'returns (uint256 v, uint256 w)', 'catch-error-reason': 'catch Error(string memory reason)',
  'catch-panic-code': 'catch Panic(uint256 code) { a = (a + code) % 257; } catch {',
  'catch-custom-bytes': 'bytes4(data) == FormTwo.selector', 'catch-all-clauses': 'code + 64',
  'catch-propagates': 'catch Error(string memory) { a = (a + 9) % 257; }',
  'assert-panic': 'this.formTarget(uint256(2), a +', 'chain': 'formChain',
  'multi-return': '(uint256 p, uint256 q) = formPair(', 'return-in-loop': 'formScan(',
  'return-in-if-else': 'formBranch(', 'return-in-try': 'formGuarded(', 'nested-for-for': 'for (uint256 j',
  'nested-while-do': 'do { j++;', 'modifier-stacked': 'formStacked(', 'modifier-arguments': 'formMarked(',
  'modifier-skip': 'formMaybe(', 'modifier-early-return': 'formStopped(', 'modifier-revert': 'formFenced(',
  'modifier-twice': 'formDoubled('
};

test('catalogue generation is deterministic for a fixed seed', () => {
  const a = seeded(1209), b = seeded(1209);
  for (let i = 0; i < 300; i++) {
    const size = 1 + (i % MAX_SIZE);
    assert.deepEqual(generateForms(a, size), generateForms(b, size));
  }
  assert.deepEqual(generate(seeded(5), 8), generate(seeded(5), 8));
  assert.notDeepEqual(generate(seeded(5), 8).statements, generate(seeded(6), 8).statements);
});

test('sizes are bounded and invalid sizes or selections are rejected', () => {
  const rng = seeded(1);
  for (const size of [1, 7, MAX_SIZE]) {
    const g = generateForms(rng, size);
    assert.equal(g.statements.length, size); assert.equal(g.forms.length, size);
  }
  for (const size of [0, -1, MAX_SIZE + 1, 1.5, NaN, '3', undefined]) assert.throws(() => generateForms(rng, size), /size/);
  assert.throws(() => generateForms(rng, 2, {only: []}));
  assert.throws(() => generateForms(rng, 2, {only: ['no-such-form']}), /unknown control form/);
  assert.throws(() => buildForm(rng, 'toString'), /unknown control form/);
  assert.throws(() => renderForms({a: '0', b: '0', modifier: 3, statements: []}), /modifier/);
});

test('every catalogue form appears within a fixed sample', () => {
  assert.deepEqual(Object.keys(MARKERS).sort(), [...FORM_NAMES].filter(f => f !== 'require-bare').sort());
  const rng = seeded(1209001), forms = new Set(), statements = [];
  for (let i = 0; i < 200; i++) {
    const g = generateForms(rng, 8);
    for (const f of g.forms) forms.add(f);
    statements.push(...g.statements);
  }
  assert.deepEqual([...forms].sort(), [...FORM_NAMES].sort());
  for (const [form, marker] of Object.entries(MARKERS)) assert.ok(statements.some(s => s.includes(marker)), form);
  assert.ok(statements.some(s => /^require\([^,;]+\);$/.test(s)), 'bare require');
  for (const depth of [1, 2, 3]) assert.ok(statements.some(s => s.includes(`formChain${depth}(`)), `chain ${depth}`);
  // The propagating try never catches custom errors, Panic or empty data,
  // and draws modes that fail with them.
  for (const s of statements.filter(s => s.includes('a = (a + 9) % 257;')))
    assert.doesNotMatch(s, /catch (Panic|\(|\{)/);
  assert.ok(statements.some(s => /formTarget\(uint256\([2-8]\), a\) returns \(uint256 v\) \{ a = v; \} catch Error\(string memory\) \{ a = \(a \+ 9\)/.test(s)), 'propagating mode');
});

test('declarations cover every name a statement uses and close over dependencies', () => {
  const helper = /\b(form[A-Z]\w*|Form[A-Z]\w*)\b/g;
  for (const form of FORM_NAMES) {
    const rng = seeded(FORM_NAMES.indexOf(form) + 1);
    const g = generateForms(rng, 4, {only: [form]});
    const declared = g.declarations.join('\n');
    for (const s of g.statements) for (const [name] of s.matchAll(helper))
      assert.match(declared, new RegExp(`(function|modifier|error) ${name}\\b|uint256 ${name};`), `${form}: ${name}`);
    for (const [name] of declared.matchAll(helper))
      assert.match(declared, new RegExp(`(function|modifier|error) ${name}\\b|uint256 ${name};`), `${form} declaration: ${name}`);
    assert.deepEqual(declarationsFor([form, form]), declarationsFor([form]));
  }
});

test('rendered programs keep their declarations when statements are deleted', async () => {
  const record = generate(seeded(1209002), 12);
  assert.ok(record.declarations.length > 0);
  const reduced = await minimize(record, async () => ({status: 'mismatch'}), renderForms);
  assert.equal(reduced.complete, true);
  assert.equal(reduced.record.statements.length, 0);
  assert.deepEqual(reduced.record.declarations, record.declarations);
  for (const declaration of record.declarations) assert.ok(reduced.record.program.includes(declaration));
  // A retained statement keeps its declarations while its literals shrink.
  for (const form of FORM_NAMES) {
    const one = renderForms({family: 'control', a: '9', b: '4', modifier: 0, ...generateForms(seeded(3), 1, {only: [form]})});
    const kept = await minimize(one, async c => ({status: c.statements.length ? 'mismatch' : 'agree'}), renderForms);
    assert.equal(kept.record.statements.length, 1, form);
    assert.deepEqual(kept.record.declarations, one.declarations, form);
  }
});

test('loops run under literal bounds below four and no helper recurses', () => {
  const rng = seeded(1209003);
  for (let i = 0; i < 200; i++) for (const s of generateForms(rng, 8).statements) {
    for (const [, n] of s.matchAll(/uint256 (?:outer|inner) = uint256\((\d+)\)/g)) assert.ok(Number(n) < 4, s);
    if (/\b(for|while|do)\b/.test(s)) assert.match(s, /uint256 (outer|inner) = uint256\(\d+\)/, s);
  }
  for (const declaration of declarationsFor(FORM_NAMES)) {
    for (const [, name, body] of declaration.matchAll(/function (\w+)\(([\s\S]*?)\n    \}/g))
      assert.ok(!new RegExp(`\\b${name}\\(`).test(body), `${name} recurses`);
    for (const [, bound] of declaration.matchAll(/bound = limit % (\d+);/g)) assert.ok(Number(bound) <= 6);
  }
});

// Opt-in solc check: every form compiles alone, after statement deletion and
// with every statement literal reduced to zero.
test('every form compiles under the pinned compiler', {skip: !process.env.CONTROL_SOLC}, async () => {
  const {compiler} = await import('../../../evm-reference/generated.mjs');
  const compile = compiler(process.env.CONTROL_SOLC);
  const check = record => {
    const out = compile({language: 'Solidity', sources: {'generated.sol': {content: record.program}},
      settings: {outputSelection: {'*': {'': ['ast']}}}});
    assert.deepEqual((out.errors ?? []).filter(e => e.severity === 'error'), [], record.program);
  };
  for (const [i, form] of FORM_NAMES.entries()) for (const modifier of [0, 1, 2]) {
    const record = renderForms({family: 'control', a: String(i % 17), b: '3', modifier,
      ...generateForms(seeded(i + 100 * modifier), 3, {only: [form]})});
    check(record);
    check(renderForms({...record, statements: []}));
    check(renderForms({...record, statements: record.statements.map(s => s.replace(/\((\d+)\)/g, '(0)'))}));
  }
});
