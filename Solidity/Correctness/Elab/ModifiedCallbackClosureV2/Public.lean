import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Level

/-!
# The modified public triple at unreserved scopes

`publicTriple C` is one recursive triple for the modified public functional,
with no premise on the contract, the names or a rank.  Its equation holds for
the complete action of each entry, at every scope whose callable functions leave
`callValueName` unused.  At a scope that declares a function so named the triple
refuses with `reservedName`, so `publicTriple C = step C (publicTriple C)` as whole
functions fails there; whether another triple satisfies it at every scope is open.
That refusal can reach an unreserved scope: a constructor's or a recursive callee's body runs over
functions of `C.funs`.  The restriction is sufficient, not shown necessary.  No
uniqueness, and no agreement with the measured triple, is claimed.  A recursion that
does not return is the refusal `Stratified.diverged`: nothing here says that the
elaborator terminates, or that a rank of its queries exists.
-/

namespace Solidity.ElabRefine

open Semantics ModifiedCallbackClosureV2

variable [FreshNames] (C : Contract)

/-- The recursive triple of the modified public functional, refusing at a scope
that declares `callValueName`. -/
noncomputable def publicTriple : UncheckedPublicEntryV2.Callbacks C := fromKnot C (closedKnot C)

variable {C} {sc : ElabScope}

/-- The expression entry's closure equation. -/
theorem publicTriple_hoist (h : Unreserved sc = true) (e : RawExpr) :
    (publicTriple C).hoistCall e sc =
      (UncheckedPublicEntryV2.step C (publicTriple C)).hoistCall e sc := by
  unfold publicTriple; rw [step_fromKnot]; exact closedKnot_eq C (.hoist e) h

/-- The statement entry's closure equation. -/
theorem publicTriple_statement (h : Unreserved sc = true) (s : RawStmt) :
    (publicTriple C).statement s sc =
      (UncheckedPublicEntryV2.step C (publicTriple C)).statement s sc := by
  unfold publicTriple; rw [step_fromKnot]; exact closedKnot_eq C (.stmt s) h

/-- The call entry's closure equation. -/
theorem publicTriple_callRet (h : Unreserved sc = true) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c n sf : Bool) :
    (publicTriple C).callRet f args res w t c n sf sc =
      (UncheckedPublicEntryV2.step C (publicTriple C)).callRet f args res w t c n sf sc := by
  unfold publicTriple; rw [step_fromKnot]; exact closedKnot_eq C (.callRet f args res w t c n sf) h

end Solidity.ElabRefine
