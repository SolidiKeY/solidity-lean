import Solidity.Calculus.SpecPredicates.Print
import Solidity.Calculus.SpecPredicates.Lemmas
import Solidity.Calculus.Sound
import Solidity.Calculus.SurfaceNotation
import Solidity.Examples.SpecPredicates.Calls

/-!
# Proofs through a program with the predicate closed
-/

namespace Solidity.Examples.SpecPredicates

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred

local instance : InContract := ⟨StandardExample⟩

/-- For every predicate `P`, `∀ uint y; P(7) → [ y = 1; ] P(7)`: the write to
a local goes into the call's binding, which does not name it.  Nothing is
known of `P`'s body, so it cannot have been unfolded. -/
theorem keepsAny (P : Pred E [.val .uint]) :
    Fml.Valid dl![.box]{ ∀ uint y; ‹(dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]).toFml› →
      ⟨[ y = 1; ]⟩ ‹(dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]).toFml› } := by
  refine Proves.fmlValid (R := .all) (.allIntro (.intro (.update rfl (.closeHolds ?_ ?_))))
  · intro σ v h
    refine applyOnPred (η := { args := args![.val (lit 1)] }) rfl
      (dl{ pred P(args![.val (lit 7)]) } : Form E [.val .uint]) _ ?_
    exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `save(storage, total, 5)`. -/
def saved : Tm E [] .st :=
  .app3 .save (.app0 .storage) (.app0 (.root "total" rfl)) (.app1 .sval (lit 5))

/-- A storage write goes into the call's binding, the call closed: `P(7)`
after `total = 5;` is `P(7)` read in the storage written.  -/
theorem afterWrite (P : Pred E [.val .uint]) :
    Fml.Valid (.imp
      (dl{ pred P(args![.val (lit 7)]) @ saved, .net } : Form E []).toFml
      dl![.box]{ ⟨[ total = 5; ]⟩ ‹(dl{ pred P(args![.val (lit 7)]) } : Form E []).toFml› }) := by
  refine Proves.fmlValid (R := .all) (.intro (.update rfl (.closeHolds ?_ ?_)))
  · intro σ h
    refine applyOnPred (η := { st := saved, args := args![] }) rfl
      (dl{ pred P(args![.val (lit 7)]) } : Form E []) σ ?_
    exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

end Solidity.Examples.SpecPredicates
