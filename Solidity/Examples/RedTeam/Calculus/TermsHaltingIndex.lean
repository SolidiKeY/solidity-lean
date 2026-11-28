import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# A halting index reads slot `0`: `x = 0 → m[x - 1] = m[0]` is valid

**Claim.** In a formula, a read `find(storage, p[i])` whose index term `i` has
no value (checked `0 - 1`, `MAX + 1`) is not undefined: the Theory reads the
index as the type's default, `0`. So `x = 0 → m[x - 1] = m[0]` is valid in
every state (a clause's `==` is the same Theory `=`, so `ensures
m[a - 1] == m[0]` reads the same way; no spec theorem here), while
`x = 0 → ¬(x - 1 = 0)` is valid too. A KeY reader (total integers) reads
`m[-1] = m[0]`, a Solidity reader a panic; neither reads `m[0]`.
`docs/key-equality.md` says an equation of halting sides is reflexive and
"an equation of one halting side and one that returns is false"; it does not
say a halting *subterm* under a read is replaced by `0`, which makes such an
equation true. The theorems below are proved from the semantics, not by a
closer: a gap in what `Fml.Valid` means, not a derivation.

**Culprit.** `Solidity/Theory/Bridge/Denote.lean:64` (`Op2.denote`, `.at`:
`di.getD (PrimTy.dflt _)`), `:93` (`.atIn`); likewise `:42` (`.sval`: a
halting value is saved as `0`) and `:43` (`.newArr`).

**Witness.** `mapping_index` against `index_is_not_zero`.

**Suggested fix.** Let a location with a halting index denote no slot of the
storage (as `pvP` does for a dangling alias, `SLoc.dangling`), or have
`dl!{ }`/`ensures` reject an index that is not a local or a literal; and
state the default in `docs/key-equality.md`.
-/

namespace Solidity.Examples.RedTeam.Calculus.TermsHaltingIndex

def K : Contract := contract!{
  uint a;
  mapping(uint => uint) m;
  function g() { }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- Valid: the entry at the halting key `0 - 1` is the entry at `0`. -/
theorem mapping_index : ⊨ᶠ dl!{ ∀ uint x; x == 0 → m[x - 1] == m[0] } := by
  intro σ x h
  cases h
  rfl

/-- Valid as well: the index term itself is not `0` (it has no value). -/
theorem index_is_not_zero : ⊨ᶠ dl!{ ∀ uint x; x == 0 → ¬ (x - 1 == 0) } := by
  intro σ x h
  cases h
  intro h
  cases h

end Solidity.Examples.RedTeam.Calculus.TermsHaltingIndex
