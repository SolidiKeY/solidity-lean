import Solidity.Examples.Stress.Base64Lib.Import
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Closers

/-!
# `Base64Lib`: the functions over byte strings

`encode`, `decode` and `textOf` (`publish` is in `Publish.lean`). Proved of the contract:

* the output length and the round trip `decode(encode(d)) == d`, by kernel
  evaluation of the contract from its initial state, on the seven test vectors of RFC 4648 (lengths
  0 to 6), not for arbitrary bytes;
* `decode`'s reverts on three given texts, and one text it accepts although
  `encode` never writes it;
* `textOf`: it returns exactly on the known ids, and the length of the text.
-/

namespace Solidity.Examples.Stress.Base64Lib
local instance codecContract : InContract := ⟨Base64Lib⟩
open scoped Scoped

/-- A run that is fine with fuel `n` is fine: lets the kernel evaluate programs with loops. -/
theorem isOk_of_runF {C : Contract} {Γ Δ : Ctx} (n : Nat) {P : Prog C Γ Δ} {σ : State C Γ}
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

/-! ## `decode` and `textOf`: reverts -/

/-- Three texts that revert: 4 does not divide the length, `-` is not in the
alphabet, `=` stands in the second of four places. -/
theorem decode_badLength : ⊢ dl!{ [ string memory s = "abc"; bytes memory r = decode(s); ] false } := by
  sol_prove
theorem decode_badCharacter : ⊢ dl!{ [ string memory s = "Zg-A"; bytes memory r = decode(s); ] false } := by
  sol_prove
theorem decode_innerPad : ⊢ dl!{ [ string memory s = "Z=gA"; bytes memory r = decode(s); ] false } := by
  sol_prove

/-- `decode` drops the unused low bits: `"Zh=="` gives `"f"`, whose encoding is `"Zg=="`,
so `encode(decode(t)) == t` fails for some accepted `t`. -/
theorem decode_lenient : (Prog.run (State.init Base64Lib) sol[Base64Lib]{
  bytes memory b = decode("Zh=="); assert(b.length == 1); assert(b[0] == "f");
  bytes memory t = bytes(encode(b)); assert(t[1] == "g");
}).isOk = true := by
  apply isOk_of_runF 8
  decide +kernel

/-- `textOf` reverts on an unknown id and returns on a known one. -/
theorem textOf_unknown : ⊢ dl!{ i >= count → [ string memory s = textOf(i); ] false } := by
  sol_prove

theorem textOf_known : ⊨ᶠ dl!{ i < count → ⟨ string memory s = textOf(i); ⟩ true } := by
  sol_spec_try

/-- A returned text is as long as the stored one. -/
theorem textOf_length : ⊢ dl!{ [ string memory s = textOf(i); uint l = bytes(s).length; ]
    l = texts[i].length } := by sol_prove

/-- info: 'Solidity.Examples.Stress.Base64Lib.vector6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vector6

end Solidity.Examples.Stress.Base64Lib
