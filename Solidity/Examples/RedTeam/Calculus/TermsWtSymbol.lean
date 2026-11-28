import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-!
# `wt(storage) = true` is valid in every state, `wt(storage)` is not

**Claim.** `dl!{ … }` accepts `wt(s)` both as the predicate (`Fml.wellFormed`,
KeY's `wellFormed(heap)`) and as a `bool` term (`Op1.wt`) under `=`. The
predicate tests the shape (`Storage.wtB`); the term *denotes* `some true` on
every storage, so the equation `wt(storage) = true` holds in every typed
state, also where the storage fails the test. Hence `wt(storage) = true` is
valid, `wt(storage)` is refuted, and `[ P ] wt(storage) = true` ("`P` keeps
the storage well formed") holds after every run that returns (by
`wtTerm_valid` at the state it ends in). The typed reading (`Op1.eval`, `Storage.wtT`) is
undefined on an ill-formed storage, so the two readings of the one symbol
disagree exactly there; `Tm.denote_eval` does not see it, since it only
compares where the reading returns.

**Culprit.** `Solidity/Theory/Bridge/Denote.lean:49` (`| .wt, _ => some true`);
compare `.cleanTail` on line 55, which tests its argument.

**Witness.** `wtTerm_valid`, `wtPredicate_not_valid`, `wtTerm_not_predicate`.

**Suggested fix.** Give `Op1.wt` the denotation that tests the storage's
observations (as `.cleanTail` does: `some true` where they are well formed,
`none` otherwise), or have `dl!{ }` reject `wt(s)` in term position.
-/

namespace Solidity.Examples.RedTeam.Calculus.TermsWtSymbol

def K : Contract := contract!{
  uint[] xs;
  function f(uint x) returns (uint r) { return x; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- A typed storage that is not well formed: `xs` has length `0` and a
nonzero slot past its end. -/
def dirty : Storage K := .cons (.array .nil (.cons (.prim ⟨99, rfl⟩) .nil) (by decide)) .nil

example : dirty.wtB = false := by decide +kernel

/-- The equation is valid: in every typed state, the dirty one included. -/
theorem wtTerm_valid : ⊨ᶠ dl!{ wt(storage) = true } := fun _ => rfl

/-- The predicate is not valid. -/
theorem wtPredicate_not_valid : ¬ (⊨ᶠ dl!{ wt(storage) }) := by
  intro h
  obtain ⟨st, hs, hw⟩ := h ((State.init K).withStorage dirty)
  cases hs
  revert hw
  decide +kernel

/-- So the equation does not give the predicate it is printed as. -/
theorem wtTerm_not_predicate : ¬ (⊨ᶠ dl!{ wt(storage) = true → wt(storage) }) :=
  fun h => wtPredicate_not_valid fun σ => h σ (wtTerm_valid σ)

end Solidity.Examples.RedTeam.Calculus.TermsWtSymbol
