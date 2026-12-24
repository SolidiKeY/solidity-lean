import Solidity.Examples.Stress.Base64Lib.Specs
import Solidity.Examples.Stress.Base64Lib.Publish
import Solidity.Calculus.Decision

/-!
# Stress test: `Base64Lib`

A Base64 codec over `bytes memory` with an owned registry
(`Base64Lib/Base64Lib.sol`), read unchanged by the solc JSON import
(`Base64Lib/Import.lean`). Proofs: `Specs.lean` (functions over words),
`Codec.lean` (`encode`, `decode`, `textOf`) and `Publish.lean` there.

This file pins what stopped the rest: each refusal as the value the
specification compiler returns, each failure of a closer as a tactic that does
not prove a goal, next to a statement that is proved. `φ → φ := by still_open t`
says only that `t` fails on `φ`, not that `φ` is false.
-/

namespace Solidity.Examples.Stress.Base64Lib

/-- On a goal `φ → φ`: the tactic `t` does not prove `φ`. -/
local macro "still_open " t:tactic : tactic =>
  `(tactic| (intro h; (fail_if_success (clear h; $t:tactic; done)); exact h))

/-- What the specification compiler answers for `f`. -/
def specAnswer (C : Contract) (f : String) : String :=
  match specPieces C f with
  | .ok _ => "accepted"
  | .error e => e

/-- The smallest functions with the shapes that fail in `Base64Lib`. -/
def Small : Contract := contract!{
  ensures data.length <= 5;
  function ofBytes(bytes memory data) public pure { require(data.length <= 5); }
  ensures data.length <= 5;
  function ofBytes1(uint8[] memory data) public pure { require(data.length <= 5); }
  ensures data.length <= 5;
  function ofWords(uint[] memory data) public pure { require(data.length <= 5); }
  function fill(uint n) public pure returns (uint i) {
    uint[] memory a = new uint[](n); i = 0;
    /// @custom:key invariant i <= n
    /// @custom:key decreases n - i
    while (i < n) { a[i] = 1; i++; }
  }
  function scan(uint n) public pure returns (uint i) {
    uint[] memory a = new uint[](n); i = 0;
    /// @custom:key invariant i <= n
    /// @custom:key decreases n - i
    while (i < n) { i++; }
  }
}

/-! ## Specifications that cannot be stated -/

-- A function that returns memory has no `spec!` obligation (`refReturnMsg`): `encode`,
-- `decode`, `textOf`.
#guard ["encode", "decode", "textOf"].all fun f => specAnswer Base64Lib f ==
  f ++ " returns a reference (uint[]): a call's value is a value type"

-- A clause cannot name a parameter with narrow elements (`publish`'s `data`);
-- one with full-word elements it can. `SpecExpr.memPath` matches the shape `[]` only.
#guard ["ofBytes", "ofBytes1", "ofWords"].map (specAnswer Small) ==
  ["unknown name data", "unknown name data", "accepted"]

-- These two are accepted and not proved as a whole (see `scan`/`fill` and `sextet` below).
#guard ["publish", "sextet"].all fun f => specAnswer Base64Lib f == "accepted"

section OnSmall
local instance smallContract : InContract := ⟨Small⟩
open scoped Scoped

/-! ## Proofs the tactics do not find -/

/-- A loop with an invariant whose body writes memory has no frame (`encode`,
`decode`, `publish` at any length); the same loop without the write is proved. -/
example : ⊢ dl!{ [ uint r = fill(n); ] r = n } →
    ⊢ dl!{ [ uint r = fill(n); ] r = n } := by still_open sol_auto
example : ⊢ dl!{ [ uint r = scan(n); ] r = n } := by sol_auto

/-- The table lookup: a read at a symbolic index of a memory literal is left by
`sol_prove`. `sol_auto` splits it over the entries: two are proved here. -/
example : ⊢ dl!{ c < 2 → [ bytes memory t = "AB"; uint r = uint8(t[c]); ] r = 65 + c } →
    ⊢ dl!{ c < 2 → [ bytes memory t = "AB"; uint r = uint8(t[c]); ] r = 65 + c } := by
  still_open sol_prove
example : ⊢ dl!{ c < 2 → [ bytes memory t = "AB"; uint r = uint8(t[c]); ] r = 65 + c } := by
  sol_auto

/-- The table index `x & 63`: `sol_auto` finds no bound (for `x % 64` it does). The
decision procedure `decideLeaf`, which `sol_auto` does not call, answers `proved`. -/
example : ⊢ dl!{ [ uint r = x & 63; ] r < 64 } →
    ⊢ dl!{ [ uint r = x & 63; ] r < 64 } := by still_open sol_auto
example : ⊢ dl!{ [ uint r = x % 64; ] r < 64 } := by sol_auto
#guard match Decide.decideLeaf (C := Small) dl!{ ∀ uint x; [ uint r = x & 63; ] r < 64 } with
  | .proved => true
  | _ => false

/-- Premises that contradict each other through `% 256`: `sol_auto` does not close the
goal `false` (the leaves of `spec!{ sextet }`). Unfolded, `omega` does, once `tmod` is `%`. -/
example : ⊢ dl!{ c < 43 → [ uint d = uint8(c); require(d == 43); ] false } →
    ⊢ dl!{ c < 43 → [ uint d = uint8(c); require(d == 43); ] false } := by still_open sol_auto
example : ⊨ᶠ dl!{ c < 43 → [ uint d = uint8(c); require(d == 43); ] false } := by
  sol_spec_try
  all_goals simp only [Int.tmod_eq_emod_of_nonneg, *] at *
  all_goals omega

end OnSmall

local instance rootContract : InContract := ⟨Base64Lib⟩
open scoped Scoped

/-- The elements of a byte string in a mapping, unchanged: `sol_auto` leaves it open even
with nothing run; `frame_close` (`Specs.lean`) proves it. The lengths need no help. -/
example : ⊢ dl!{ (∀ uint j; j < texts[3].length → texts[3][j] = texts[3][j]) } →
    ⊢ dl!{ (∀ uint j; j < texts[3].length → texts[3][j] = texts[3][j]) } := by
  still_open sol_auto
example : ⊨ᶠ dl!{ (∀ uint j; j < texts[3].length → texts[3][j] = texts[3][j]) } := by
  sol_spec_try
  all_goals frame_close
example : ⊢ dl!{ { old := storage } [ setPaused(true); ]
    (∀ uint k; texts[k].length = find(old, texts[k].length)) } := by sol_prove

/-- `sol_prove` leaves the characters of the text `textOf` returns; its length is proved
(`textOf_length`). -/
example : ⊢ dl!{ [ string memory s = textOf(3); bytes1 c = bytes(s)[0]; ] c = texts[3][0] } →
    ⊢ dl!{ [ string memory s = textOf(3); bytes1 c = bytes(s)[0]; ] c = texts[3][0] } := by
  still_open sol_prove

-- A formula cannot call the getter of a `public` variable (it can read the variable).
/-- error: Solidity elaboration failed: this.owner(…): the callee is not a function value -/
#guard_msgs in example : Fml Base64Lib [] := dl!{ [ address o = this.owner(); ] o = owner }

end Solidity.Examples.Stress.Base64Lib
