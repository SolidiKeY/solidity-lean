import test from 'node:test';
import assert from 'node:assert/strict';
import { importsOf, isOpen, layoutErrors, reaching, splitProof, stubErrors, theorems } from './statement-first.mjs';

const F = 'Solidity/Goals/Stubs/Step/A.lean', G = 'Solidity/Goals/Stubs/Step/B.lean';
const file = (theorem, { before = '', imports = 'import Solidity.Tools.Goal' } = {}) =>
  `${imports}\n\n/-! A \`sorry\` in a comment. -/\n\nnamespace Solidity.Goals.Stubs\n\nopen Nat\n${before}\n${theorem}\n\nend Solidity.Goals.Stubs\n`;
const stub = file('/-- Doc. -/\ntheorem a (n : Nat) :\n    n + 0 = n := by\n  sorry');
const layout = (base, head, changed = {}) =>
  layoutErrors(...[base, head, changed].map(x => new Map(Object.entries(x))));

test('stub form', () => {
  assert.deepEqual(stubErrors(stub), []);
  assert.deepEqual(stubErrors(file('theorem a : True := sorry')), []);
  assert.deepEqual(stubErrors(file('@[simp]\ntheorem a : True :=\n  sorry')), []);
  for (const bad of ['theorem a : True := by\n  have := (sorry : True)\n  exact this',
    'theorem a : (sorry : Prop) := by sorry', 'def a : Nat := sorry', 'theorem a : True := by sorry; sorry',
    'theorem a : True := by sorry\ntheorem b : True := by sorry', 'theorem a : True := by sorry\ntheorem b : True := trivial',
    'def P := True\ntheorem a : P := by sorry', '#eval 1\ntheorem a : True := by sorry',
    'theorem a : True := sorryAx _ true', 'instance : Inhabited Nat := by sorry',
    '  def helper : Nat := 0\ntheorem a : True := by sorry', 'set_option maxHeartbeats 0 in\ntheorem a : True := by sorry'])
    assert.notDeepEqual(stubErrors(file(bad)), [], bad);
});

test('only code counts as open', () => {
  assert.ok(isOpen(stub));
  assert.ok(!isOpen(file('theorem a : True := trivial')));
});

test('the statement ends at its own :=', () => {
  assert.deepEqual(splitProof('theorem a (x : Nat := 0) : let y := x; y = x := by sorry'),
    ['theorem a (x : Nat := 0) : let y := x; y = x', 'by sorry']);
});

test('a proof lands in the stub file, helpers and imports included', () => {
  const proved = file('theorem a (n : Nat) : n + 0 = n := rfl', {
    imports: 'import Solidity.Tools.Goal\nimport Solidity.Hashes',
    before: 'section\nvariable (m : Nat)\nprivate theorem help : m = m := rfl\nend\n' });
  assert.deepEqual(layout({ [F]: stub }, { [F]: proved }), []);
  assert.deepEqual(layout({}, { [F]: stub, [G]: file('theorem b : True := by sorry') }), []);
});

test('a fixed signature is refused any change', () => {
  for (const bad of [file('theorem a (n : Nat) : n = n := rfl'), file('theorem a (n : Nat) : n + 0 = n := rfl', { before: 'variable (h : False)\n' }),
    file('theorem a (n : Nat) : n + 0 = n := rfl', { before: 'open Classical\n' }), file('theorem a2 (n : Nat) : n + 0 = n := rfl')])
    assert.equal(layout({ [F]: stub }, { [F]: bad }).length, 1, bad);
  const literal = c => file(`theorem a : f 'x' r"${c}" /- /- ${c} -/ -/ := by sorry`);
  assert.equal(layout({ [F]: literal('p') }, { [F]: literal('q') }).length, 1);
  // Once proved, a stub is an ordinary theorem of the library.
  assert.deepEqual(layout({ [F]: file('theorem a : True := trivial') }, {}), []);
});

test('a stub is proved in its own file or withdrawn', () => {
  const elsewhere = file('theorem a : True := trivial');
  assert.equal(layout({ [F]: stub }, { [G]: elsewhere }).length, 1);
  assert.equal(layout({ [F]: stub }, {}, { 'Solidity/X.lean': elsewhere }).length, 1);
  assert.deepEqual(layout({ [F]: stub }, {}, { 'Solidity/X.lean': 'namespace Other\ntheorem a : True := trivial\nend Other' }), []);
  assert.deepEqual(layout({ [F]: stub }, {}), []);
});

test('names follow namespaces', () => {
  assert.deepEqual(theorems('namespace A\nnamespace B\ntheorem x : P := h\nend B\ntheorem y : P := h\ntheorem _root_.z : P := h\nend A\ntheorem w : P := h')
    .map(t => t.name), ['A.B.x', 'A.y', 'z', 'w']);
});

test('importers are followed transitively', () => {
  assert.deepEqual(reaching([['A', ['S']], ['B', ['A']], ['C', ['D']], ['S', []]], ['S']), ['A', 'B', 'S']);
  assert.deepEqual(importsOf('/- import X -/\nimport A.B\npublic import C -- D\n\ndef x := 1'), ['A.B', 'C']);
});
