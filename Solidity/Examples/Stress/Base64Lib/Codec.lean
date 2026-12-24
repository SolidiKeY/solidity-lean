import Solidity.Examples.Stress.Base64Lib.Import
import Solidity.Examples.Stress.Base64Lib.Reference
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Closers

/-!
# `Base64Lib`: the functions over byte strings

`encode`, `decode`, `publish` and `textOf` return or take `bytes memory`.
What holds of the contract here:

* the output length and the round trip `decode(encode(d)) == d`, by kernel
  evaluation of the contract from its initial state, on the seven test vectors of RFC 4648 (lengths
  0 to 6), not for arbitrary bytes;
* `publish`'s reverts for every length and state, and its effect on every state
  for the input `"f"`;
* `decode`'s reverts on three given texts; `textOf`'s revert on every unknown id
  and the length of what it returns.

`Reference.lean` proves the length and the round trip for every byte list, of
a list function and not of the contract; `vectors_reference` checks that both
give the same texts on the vectors.
-/

namespace Solidity.Examples.Stress.Base64Lib
local instance : InContract := ⟨Base64Lib⟩
open scoped Scoped

private theorem isOk_of_runF {C : Contract} {Γ Δ : Ctx} (n : Nat) {P : Prog C Γ Δ} {σ : State C Γ}
    (h : (Prog.runF n P σ).isOk = true) : (Prog.run σ P).isOk = true := by
  have hd : Prog.runF n P σ ≠ .error .diverge := by
    intro he
    rw [he] at h
    cases h
  change (Prog.runR P σ).isOk = true
  rwa [← (Prog.runF_approx n P σ).eq hd]

/-! ## Length and round trip on the RFC's vectors -/

set_option hygiene false in
/-- `rfc_vector n "d" d.length "x" x.length`: from the initial state, `encode("d")` is `"x"`
and `decode("x")` is `"d"`, in length and at every character. -/
local macro "rfc_vector " n:ident d:sol_expr:max nd:sol_expr:max x:sol_expr:max nx:sol_expr:max : command => `(
  theorem $n : (Prog.run (State.init Base64Lib) sol[Base64Lib]{
    bytes memory d = $d; bytes memory x = $x; bytes memory e = bytes(encode(d));
    assert(e.length == $nx);
    /// @custom:key unwind 9
    for (uint i = 0; i < $nx; i++) { assert(e[i] == x[i]); }
    bytes memory b = decode(string(e)); assert(b.length == $nd);
    /// @custom:key unwind 9
    for (uint i = 0; i < $nd; i++) { assert(b[i] == d[i]); }
  }).isOk = true := by
    apply isOk_of_runF 12
    decide +kernel)

rfc_vector vector0 "" 0 "" 0
rfc_vector vector1 "f" 1 "Zg==" 4
rfc_vector vector2 "fo" 2 "Zm8=" 4
rfc_vector vector3 "foo" 3 "Zm9v" 4
rfc_vector vector4 "foob" 4 "Zm9vYg==" 8
rfc_vector vector5 "fooba" 5 "Zm9vYmE=" 8
rfc_vector vector6 "foobar" 6 "Zm9vYmFy" 8

/-- The reference encoder gives the RFC's texts too. -/
theorem vectors_reference : [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"),
    ("foob", "Zm9vYg=="), ("fooba", "Zm9vYmE="), ("foobar", "Zm9vYmFy")].all (fun (i, o) =>
      Reference.enc (i.toList.map Char.toNat) == o.toList.map Char.toNat) = true := by
  decide

/-! ## `decode` and `textOf`: reverts -/

/-- A length that 4 does not divide, a character outside the alphabet and `=`
before the last two places revert. -/
theorem decode_badLength : ⊢ dl!{ [ string memory s = "abc"; bytes memory r = decode(s); ] false } := by
  sol_prove
theorem decode_badCharacter : ⊢ dl!{ [ string memory s = "Zg-A"; bytes memory r = decode(s); ] false } := by
  sol_prove
theorem decode_innerPad : ⊢ dl!{ [ string memory s = "Zg=A"; bytes memory r = decode(s); ] false } := by
  sol_prove

/-- `textOf` reverts on an unknown id. -/
theorem textOf_unknown : ⊢ dl!{ i >= count → [ string memory s = textOf(i); ] false } := by
  sol_prove

/-- A returned text is as long as the stored one. -/
theorem textOf_length : ⊢ dl!{ [ string memory s = textOf(i); uint l = bytes(s).length; ]
    l = texts[i].length } := by sol_prove

/-! ## `publish` -/

/-- While paused, `publish` reverts, whatever the length. -/
theorem publish_paused : ⊢ dl!{ paused = true →
    [ bytes memory d = new bytes(k); uint256 id = publish(d); ] false } := by sol_prove

/-- Above the limit, `publish` reverts. -/
theorem publish_tooLong : ⊢ dl!{ k > maxInput →
    [ bytes memory d = new bytes(k); uint256 id = publish(d); ] false } := by sol_prove

/-- `publish("f")` from any state: the next id, its author, the owner kept. -/
theorem publish_one : ⊢ dl!{ { old := storage }
    [ bytes memory d = "f"; uint256 id = publish(d); ]
    (id = find(old, count) ∧ count = id + 1 ∧ authorOf[id] = msg.sender ∧
      owner = find(old, owner)) } := by sol_prove

/-- `publish("foo")` after `setMaxInput(3)` stores `"Zm9v"` under id 0. -/
theorem publish_stores : (Prog.run (State.init Base64Lib) sol[Base64Lib]{
  setMaxInput(3); bytes memory d = "foo"; uint256 id = publish(d);
  assert(id == 0); assert(count == 1); bytes memory s = bytes(textOf(id));
  bytes memory x = "Zm9v"; assert(s.length == 4);
  /// @custom:key unwind 9
  for (uint i = 0; i < 4; i++) { assert(s[i] == x[i]); }
}).isOk = true := by
  apply isOk_of_runF 8
  decide +kernel

/-- info: 'Solidity.Examples.Stress.Base64Lib.vector6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vector6
/-- info: 'Solidity.Examples.Stress.Base64Lib.publish_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms publish_one

end Solidity.Examples.Stress.Base64Lib
