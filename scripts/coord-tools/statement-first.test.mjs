import test from 'node:test';
import assert from 'node:assert/strict';
import { importsOf, isOpen, layoutErrors, reaching, stubErrors, withoutImports } from './statement-first.mjs';

// Lean-free half; statement-first-closure.test.mjs runs `closure`.
const F = 'Solidity/Goals/Stubs/Step/A.lean', G = 'Solidity/Goals/Stubs/Step/B.lean';
const file = theorem =>
  `import Solidity.Tools.Goal\n\n/-! A \`sorry\` in a comment. -/\n\nnamespace S\n\nopen Nat\n\n${theorem}\n\nend S\n`;
const stub = file('/-- Doc. -/\ntheorem a (n : Nat) :\n    n + 0 = n := by\n  sorry');
const proved = file('theorem a (n : Nat) : n + 0 = n := rfl');
const layout = (base, head, changed = {}) =>
  layoutErrors(...[base, head, changed].map(x => new Map(Object.entries(x))));

test('stub form', () => {
  assert.deepEqual(stubErrors(stub), []);
  for (const good of ['theorem a : True := sorry', '@[simp]\ntheorem a : True :=\n  sorry', '/-- D -/ theorem a : True := by sorry',
    '@[simp, instance]\ntheorem a : x.prefix = \u00abdef\u00bb.class := by sorry', 'universe u\nvariable {p : Prop}\n  (h : p)\n\nprotected theorem a : p := sorry',
    'theorem a : f "(x := 1" \'(\' = 1 := by sorry', 'theorem a (x : Nat := 0) : let y := x; y = x := by sorry'])
    assert.deepEqual(stubErrors(file(good)), [], good);
  for (const bad of ['theorem a : True := by\n  have := (sorry : True)\n  exact this',
    'theorem a : (sorry : Prop) := by sorry', 'def a : Nat := sorry', 'theorem a : True := by sorry; sorry',
    'theorem a : True := by sorry\ntheorem b : True := by sorry', 'theorem a : True := by sorry\ntheorem b : True := trivial',
    'def P := True\ntheorem a : P := by sorry', '  def helper : Nat := 0\ntheorem a : True := by sorry',
    '/- c -/ local notation "P" => True\ntheorem a : P := by sorry', '#eval 1\ntheorem a : True := by sorry',
    'theorem a : True := sorryAx _ true', 'theorem a : True := by admit', 'instance : Inhabited Nat := by sorry',
    'private theorem a : True := by sorry', 'theorem a (n : Nat) : n + 0 = n := h n\nwhere h (n : Nat) : n + 0 = n := by sorry',
    'set_option maxHeartbeats 0 in\ntheorem a : True := by sorry'])
    assert.notDeepEqual(stubErrors(file(bad)), [], bad);
});

test('only code counts as open', () => {
  assert.ok(isOpen(stub) && isOpen(file('theorem a : True := by admit')) && !isOpen(proved));
});

test('a stub is proved in its own file or withdrawn', () => {
  assert.deepEqual(layout({ [F]: stub }, { [F]: proved }), []);
  assert.deepEqual(layout({}, { [F]: stub, [G]: file('theorem b : True := by sorry') }), []);
  assert.equal(layout({ [F]: stub }, { [G]: proved }).length, 1);
  assert.equal(layout({ [F]: stub }, {}, { 'Solidity/X.lean': proved }).length, 1);
  assert.deepEqual(layout({ [F]: stub }, {}), []);
  assert.deepEqual(layout({ [F]: proved }, {}, { 'Solidity/X.lean': proved }), []);
});

test('importers are followed transitively', () => {
  assert.deepEqual(reaching([['A', ['S']], ['B', ['A']], ['C', ['D']], ['S', []]], ['S']), ['A', 'B', 'S']);
  assert.deepEqual(importsOf('/- import X -/\nimport A.B\npublic import C -- D\n\ndef x := 1'), ['A.B', 'C']);
  assert.equal(withoutImports('/- import X -/\nimport A.B\ndef x := 1'), '/- import X -/\n\ndef x := 1');
});
