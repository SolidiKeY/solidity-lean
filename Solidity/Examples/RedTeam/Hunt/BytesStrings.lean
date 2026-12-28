import Solidity.Examples.Tactics.SliceCopies

/-!
# Byte hunt: `bytesN`, `bytes`, strings and slices

The outside source is solc 0.8.38 (legacy and via-IR, optimizer off) run on `@ethereumjs/evm`. Every
theorem here is a run of the elaborated program. Sections 1 to 3 are wrong results that the
elaborator accepts; section 4 holds the points where the runs agree with solc.

## 1. A function's selector is not a `bytes4` (`Selector`)

**Claim.** `docs/semantic-gaps.md`, "Bytes and strings": a `bytesM` is padded on the right where a
wider `bytesN` is expected, by an implicit widening and by a conversion.

**Culprit.** `Solidity/Syntax/Elab/Values.lean:2350` (`fnPure`) replaces `this.f.selector` by a bare
number, and `h.selector` of a function value `h` by a difference of numbers (`:2360`).
`Solidity/Syntax/Elab/Arms.lean` runs that pass (`:1446`) before `bytesStmt` (`:1474`), whose
`bytesOf?` would have read the member as a `bytes4` (`Values.lean:1867`) but now sees a number
without a width.

**Outside source.** solc widens the selector `0x26121ff0` to `0x26121ff0000…0`; the `assert`s of
`widened`, `converted` and `compared` hold there, and `abi.encodePacked` of it has 4 bytes.

**Witness.** In the model each of these `assert`s panics, the word is `0x000…026121ff0` (`word`, and
`through` for a function value), and the packed encoding has 32 bytes (`packed`). `held_first` is
the control: held in a `bytes4` first, the selector is padded as in solc. `held`, `narrower` and
`first` are accepted by solc and refused here, a limit.

**Suggested fix.** Let `fnPure` keep the width of the lowered selector, or run the byte pass first.
The importer already writes `bytes4(…)` for other selectors, but keeps `this.f.selector` a number on
purpose, since a cast "introduces a capture into every function-value proof"
(`Solidity/Frontend/SolcJson/Body.lean:1233`); a fix has to cover that spelling too.

## 2. `"\xff"` is two bytes and `"\ud800"` is one (`Escapes`)

**Claim.** `Solidity/Syntax/Grammar.lean`: a string literal stands for its bytes.

**Culprit.** `Solidity/Syntax/Grammar.lean:630` takes the UTF-8 bytes of the literal as Lean decodes
it. Lean reads `\xNN` as the code point `NN`, so from `\x80` on it has two UTF-8 bytes, and reads a
surrogate `\uNNNN` as the code point 0.

**Outside source.** In solc `\xNN` is the byte `NN`, and `"\ud800"` is `0xeda080`. **Witness.**
`two_bytes`, `fixed`, `surrogate`; `ascii` is the control below `\x80`. **Suggested fix.** Decode
the token's own text, or refuse these escapes.

## 3. An escaped line end drops the spaces after it (`LineEnd`)

**Culprit.** The same line: Lean's string gap also skips the white space that starts the next line.
**Outside source.** solc removes the line end only: `"a\⏎  b"` has 4 bytes. **Witness.** `dropped`.
**Suggested fix.** As for 2.

The three concern programs written in `contract!{ … }` and `sol{ … }`; the import of a solc AST was
not run for any of them.

## 4. No difference found (`Agree`)

The values solc gives are the ones asserted. Its runs take the arguments of `prefix4`, `cut` and
`cutTwice` from the calldata of an external call; solc refuses the internal calls written here,
which stand in for it. Point 1: index 0 is the leftmost byte, and index `N` reverts (solc:
`Panic(0x32)`; the lost data is a documented limit) or, as a literal, is refused by both. Point 2:
`bytesN` is cut and padded on the right, an integer of the same width keeps its number. Point 3:
`bytes` is cut or zero-padded on the right. Point 4: a shift drops the bits that leave the `N`
bytes, a comparison and a mask pad the shorter side on the right. Point 5: in the
4-byte values the other bytes stay; in the 40-byte one the two next to the writes do, and the
Keccak-256 digest is that of the expected text.
Point 6: an empty part adds nothing. Point 7: equal bounds up to the length give an empty slice, the
other bounds revert, and a slice of a slice is checked against the inner length. Point 8: the
escapes `\n`, `\r`, `\t`, `\\`, `\"`, `\'` and `\u00e9`, `hex"…"`, and text that is not ASCII, by
its UTF-8 bytes; solc wants `unicode"…"` for that text, and the model takes it in a plain literal.

These are single runs, not general theorems. Implicit mixes of `bytesN` and integers are already
recorded in `Examples/RedTeam/Typing/BytesIntMix.lean`.
-/

namespace Solidity.HuntBytesStrings

open Semantics

def C : Contract := contract!{
  bytes st;
  function f() external { }
  function prefix4(bytes calldata x) returns (bytes4 r) { r = bytes4(x); }
  function cut(bytes calldata a, uint i, uint j) returns (bytes memory r) {
    bytes calldata t = a[i:j]; r = t; }
  function cutTwice(bytes calldata a, uint i, uint j) returns (bytes memory r) {
    bytes calldata t = a[1:4]; bytes calldata u = t[i:j]; r = u; } }

def ok {H Δ} : TRes (Out C H Δ) → Bool | .ok _ => true | _ => false
def panics {H Δ} : TRes (Out C H Δ) → Bool | .error .panic => true | _ => false
def reverts {H Δ} : TRes (Out C H Δ) → Bool | .error .revert => true | _ => false

/-- The run of `P` from the fresh state is seen by `observe`. -/
abbrev Sees (observe : ∀ {H Δ}, TRes (Out C H Δ) → Bool) {Δ : Ctx} (P : Prog C [] Δ) : Prop :=
  observe (Prog.run (State.init C) P) = true

/-- Check a run by the kernel, with each loop entered at most 40 times. -/
local macro "run_bytes" : tactic => `(tactic|
  (refine Examples.Tactics.SliceCopies.observe_run_of_fuel _ _ 40 _ rfl ?_; decide +kernel))

namespace Selector

/-- Expected: the `assert` holds. Actual: the selector is widened on the left. -/
theorem widened : Sees panics sol[C]{
    bytes4 b = this.f.selector; bytes32 v = b; bytes32 w = this.f.selector; assert(v == w); } := by
  run_bytes

theorem converted : Sees panics sol[C]{
    bytes4 b = this.f.selector; bytes32 w = bytes32(this.f.selector); assert(w == b); } := by
  run_bytes

theorem compared : Sees panics sol[C]{
    bytes4 b = this.f.selector; bytes32 v = b; assert(v == this.f.selector); } := by
  run_bytes

/-- Actual, for a function value: the word solc gives is `0x26121ff0` followed by zeros. -/
theorem through : Sees ok sol[C]{
    function() external h = this.f; bytes32 w = h.selector; assert(uint(w) == 0x26121ff0); } := by
  run_bytes

/-- Actual: the word holds the selector in its last four bytes. -/
theorem word : Sees ok sol[C]{
    bytes32 w = this.f.selector; assert(uint(w) == 0x26121ff0); } := by run_bytes

/-- Actual: 32 bytes. Expected: 4. -/
theorem packed : Sees ok sol[C]{
    bytes memory b = abi.encodePacked(this.f.selector); assert(b.length == 32); } := by run_bytes

/-- Control: through a `bytes4` local the selector is padded on the right. -/
theorem held_first : Sees ok sol[C]{
    bytes4 b = this.f.selector; bytes32 w = b;
    assert(uint(w) == 0x26121ff000000000000000000000000000000000000000000000000000000000); } := by
  run_bytes

/-- error: Solidity elaboration failed: a uint where a uint32 is expected: write uint32(…) -/
#guard_msgs in #check sol[C]{ function() external h = this.f; bytes4 held = h.selector; }

/-- error: Solidity elaboration failed: 638722032 does not fit uint16 -/
#guard_msgs in #check sol[C]{ bytes2 narrower = bytes2(this.f.selector); }

/-- error: Solidity elaboration failed: 638722032 is indexed, but it is a uint, not a mapping or an array -/
#guard_msgs in #check sol[C]{ bytes1 first = this.f.selector[0]; }

end Selector

namespace Escapes

/-- Expected: one byte, `0xff`. Actual: the UTF-8 encoding of U+00FF. -/
theorem two_bytes : Sees ok sol[C]{
    bytes memory b = "\xff"; assert(b.length == 2 && b[0] == 0xc3 && b[1] == 0xbf); } := by
  run_bytes

/-- Expected: `0xff00`. -/
theorem fixed : Sees ok sol[C]{ bytes2 b = "\xff"; assert(b == 0xc3bf); } := by run_bytes

/-- Expected: `0xeda080`. Actual: one zero byte. -/
theorem surrogate : Sees ok sol[C]{
    bytes memory b = "\ud800"; assert(b.length == 1 && b[0] == 0x00); } := by run_bytes

theorem ascii : Sees ok sol[C]{
    bytes memory b = "\x7f"; assert(b.length == 1 && b[0] == 0x7f); } := by run_bytes

end Escapes

namespace LineEnd

/-- Expected: `a`, six spaces, `b`. Actual: `ab`. -/
theorem dropped : Sees ok sol[C]{
    bytes memory b = "a\
      b"; assert(b.length == 2 && b[0] == "a" && b[1] == "b"); } := by run_bytes

end LineEnd

namespace Agree

theorem index : Sees ok sol[C]{
    bytes4 b = 0x01020304; uint i = 0; bytes1 x = b[i]; i = 3; bytes1 y = b[i];
    assert(x == 0x01 && y == 0x04); } := by run_bytes

theorem index_past : Sees reverts sol[C]{
    bytes4 b = 0x01020304; uint i = 4; bytes1 x = b[i]; } := by run_bytes

/-- error: Solidity elaboration failed: index 4 out of range of a bytes4 -/
#guard_msgs in #check sol[C]{ bytes4 b = 0x01020304; bytes1 x = b[4]; }

theorem conversions : Sees ok sol[C]{
    bytes4 b = 0x01020304; bytes2 c = bytes2(b); bytes4 d = c; bytes2 e = bytes2(uint16(0x0102));
    assert(c == 0x0102 && d == 0x01020000 && e == 0x0102);
    assert(uint16(c) == 0x0102 && uint32(b) == 0x01020304); } := by run_bytes

theorem prefixes : Sees ok sol[C]{
    bytes4 a = prefix4(hex""); bytes4 b = prefix4(hex"0102"); bytes4 c = prefix4(hex"0102030405");
    assert(a == 0x00000000 && b == 0x01020000 && c == 0x01020304); } := by run_bytes

theorem operators : Sees ok sol[C]{
    bytes2 a = 0x1234; bytes1 m = 0xf0;
    assert(a << 4 == 0x2340 && a >> 4 == 0x0123 && a & m == 0x1000 && ~a == 0xedcb);
    assert(m > a && bytes2(0x1200) == bytes1(0x12));
    assert(a << 16 == 0x0000 && a >> 16 == 0x0000 && a << 300 == 0x0000); } := by run_bytes

theorem memory_write : Sees ok sol[C]{
    bytes memory m = "abcd"; m[1] = "X";
    assert(m.length == 4 && m[0] == "a" && m[1] == "X" && m[2] == "c" && m[3] == "d"); } := by
  run_bytes

theorem storage_write_short : Sees ok sol[C]{
    st = "abcd"; st[2] = "Y";
    assert(st.length == 4 && st[0] == "a" && st[1] == "b" && st[2] == "Y" && st[3] == "d"); } := by
  run_bytes

/-- Around the end of the first word of a long value: the four bytes there and the digest of the
whole value, not each byte. -/
theorem storage_write_long : Sees ok sol[C]{
    st = "0123456789012345678901234567890123456789"; st[31] = "X"; st[32] = "Y";
    assert(st.length == 40 && st[30] == "0" && st[31] == "X" && st[32] == "Y" && st[33] == "3");
    bytes memory m = st;
    bytes32 h = keccak256(m); bytes32 e = keccak256("0123456789012345678901234567890XY3456789");
    assert(h == e); } := by run_bytes

theorem concat_empty : Sees ok sol[C]{
    bytes memory e = hex""; bytes memory z = bytes.concat(e, e);
    bytes memory l = bytes.concat(e, "b"); bytes memory r = bytes.concat("a", e);
    assert(z.length == 0 && l.length == 1 && l[0] == "b" && r.length == 1 && r[0] == "a"); } := by
  run_bytes

/-- 31 and 3 bytes: the second part crosses byte 32. -/
theorem concat_across : Sees ok sol[C]{
    bytes memory a = "0123456789012345678901234567890"; bytes memory b = "xyz";
    bytes memory c = bytes.concat(a, b);
    assert(c.length == 34 && c[0] == "0" && c[30] == "0" && c[31] == "x" && c[32] == "y" &&
      c[33] == "z"); } := by run_bytes

theorem string_concat : Sees ok sol[C]{
    string memory a = "0123456789012345678901234567890"; string memory b = "xyz";
    string memory e = ""; bytes memory c = bytes(string.concat(a, e, b));
    assert(c.length == 34 && c[30] == "0" && c[31] == "x" && c[32] == "y" && c[33] == "z"); } := by
  run_bytes

theorem slices : Sees ok sol[C]{
    bytes memory a = hex"0102030405"; bytes memory b = cut(a, 2, 2); bytes memory c = cut(a, 5, 5);
    bytes memory d = cutTwice(a, 1, 3); bytes memory e = cutTwice(a, 3, 3);
    assert(b.length == 0 && c.length == 0 && e.length == 0);
    assert(d.length == 2 && d[0] == 0x03 && d[1] == 0x04); } := by run_bytes

theorem slice_crossed : Sees reverts sol[C]{
    bytes memory a = hex"0102030405"; bytes memory b = cut(a, 3, 2); } := by run_bytes

theorem slice_end_past : Sees reverts sol[C]{
    bytes memory a = hex"0102030405"; bytes memory b = cut(a, 0, 6); } := by run_bytes

theorem slice_start_past : Sees reverts sol[C]{
    bytes memory a = hex"0102030405"; bytes memory b = cut(a, 6, 6); } := by run_bytes

/-- Inside `a`, but past the inner slice. -/
theorem slice_inner_past : Sees reverts sol[C]{
    bytes memory a = hex"0102030405"; bytes memory b = cutTwice(a, 0, 4); } := by run_bytes

theorem literals : Sees ok sol[C]{
    bytes memory b = "a\n\t\\\"\'\r"; bytes memory u = "\u00e9"; bytes memory t = "é€";
    bytes memory h = hex"00_ff";
    assert(b.length == 7 && b[1] == 0x0a && b[2] == 0x09 && b[3] == 0x5c && b[4] == 0x22 &&
      b[5] == 0x27 && b[6] == 0x0d);
    assert(u.length == 2 && u[0] == 0xc3 && u[1] == 0xa9);
    assert(t.length == 5 && t[0] == 0xc3 && t[1] == 0xa9 && t[2] == 0xe2 && t[3] == 0x82 &&
      t[4] == 0xac);
    assert(h.length == 2 && h[0] == 0x00 && h[1] == 0xff); } := by run_bytes

end Agree

open Lean Elab Command in
run_elab do
  for target in [``Selector.widened, ``Selector.converted, ``Selector.compared, ``Selector.through,
      ``Selector.word, ``Selector.packed, ``Selector.held_first, ``Escapes.two_bytes,
      ``Escapes.fixed, ``Escapes.surrogate,
      ``Escapes.ascii, ``LineEnd.dropped, ``Agree.index, ``Agree.index_past,
      ``Agree.conversions, ``Agree.prefixes, ``Agree.operators, ``Agree.memory_write,
      ``Agree.storage_write_short, ``Agree.storage_write_long, ``Agree.concat_empty,
      ``Agree.concat_across, ``Agree.string_concat, ``Agree.slices, ``Agree.slice_crossed,
      ``Agree.slice_end_past, ``Agree.slice_start_past, ``Agree.slice_inner_past,
      ``Agree.literals] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntBytesStrings
