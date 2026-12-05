import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Final

namespace Solidity.Examples.ElabTotal.StmtTraceExistence.Final
open Semantics ElabV2 ElabAgree ElabAgree.StmtTraceExistence

private def contract : Contract :=
  { vars := [], funs := [("f", { params := [], body := [] })] }
private def scope : ElabScope := { funs := contract.funs }
private def refusing : DecodeKnot contract := fun _ _ _ _ => .error "bottom"
private def advancing : DecodeKnot contract
  | .callRet .. => fun _ st memo => .ok ((([], none, []), (st.1, st.2 + 1)), memo)
  | _ => fun _ _ _ => .error "bottom"
private def producer (k : DecodeKnot contract) :=
  (callBodyRec contract k).trySelfBody "f" (Γ := []) [] []
/-- The actual final-arm helper catches a refused self-call and returns none. -/
private theorem refusing_result : producer refusing scope ([], 0) {} =
    .ok ((none, ([], 0)), {}) := by rfl
/-- A successful empty callback output also returns none, retaining its state. -/
private theorem advancing_result : producer advancing scope ([], 0) {} =
    .ok ((none, ([], 1)), {}) := by rfl

/-- A production helper reached by the final arm is outside the frozen trace
relation: catching a refused callback violates successful-run independence. -/
theorem selfBody_trace_impossible :
    ¬ ∃ sites, DecodeTrace contract refusing producer scope ([], 0) {} sites := by
  rintro ⟨sites, traced⟩
  have same := trace_error_success_agree traced (by intros; rfl) advancing _ refusing_result
  rw [refusing_result, advancing_result] at same
  cases same

-- Executable production controls, not proofs of the complete final arm:
-- its catchBinder? is partial, so these checks do not replace the theorem above.
private def finalCounter (k : DecodeKnot contract) : Option Nat :=
  match (callBodyRec contract k).elabStmt1
      (.tryCall (.num 0) "f" [] [] [] [] none [] []) scope ([], 0) {} with
  | .ok ((_, st), _) => some st.2
  | .error _ => none

#guard finalCounter refusing == some 0
#guard finalCounter advancing == some 1

#print axioms selfBody_trace_impossible
end Solidity.Examples.ElabTotal.StmtTraceExistence.Final
