import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Values
import Solidity.Source.Eval
import Solidity.Source.Hoare

/-! Explicit integer-value casts on retained scalars. This is not a general
conversion dispatcher or a reached-pending-execution correspondence theorem. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {D : Source.Layout} {declared : Source.IntTy}

/-- Explicit integer casts wrap the already evaluated mathematical integer at
this cast boundary. They neither inspect declared-type projection nor use the literal rule. -/
def explicitInteger (target : Source.IntTy) :
    SVal D (.int declared) → SVal D (.int target)
  | .original (.int z _) => embed (Source.intWrap target z)
  | .wideInt _ (.int z _) => embed (Source.intWrap target z)

/-- The explicit cast produces a bounded original scalar, even from a pending value. -/
theorem explicitInteger_projectable (target : Source.IntTy) (v : SVal D (.int declared)) :
    (project (explicitInteger target v)).isSome = true := by
  cases v with
  | original v =>
    cases v with
    | int _ _ => rfl
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | wideInt signed v =>
    cases v with
    | int _ _ => rfl
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h

/-- Original evaluated integer values follow Source's value branch with every
state field unchanged, for arbitrary helper horizon and frame. No expression-fuel law. -/
theorem explicitInteger_source {E : Source.Env} {Γ : Source.RCtx}
    (F : Source.Fr) (n : Nat) (target : Source.IntTy)
    (v : Source.Val E.layout (.int declared)) (s : Source.EMState E Γ) :
    let (r, after) := (Source.convExplicitRV F n (.int target) (.val v)).run s
    (r.map embedR, after) = (.ok (.val (explicitInteger target (embed v))), s) := by
  cases v with
  | int _ _ => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
