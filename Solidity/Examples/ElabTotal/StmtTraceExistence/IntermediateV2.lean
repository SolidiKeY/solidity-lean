import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.IntermediateV2

namespace Solidity.Examples.ElabTotal.StmtTraceExistence.IntermediateV2

open Semantics ElabV2 ElabAgree ElabAgree.StmtTraceExistence

private def contract : Contract :=
  { vars := [], funs := [("f", { params := [], body := [] })] }

private def refusing : DecodeKnot contract := fun _ _ _ _ => .error "callback refused"

private def later : DecodeKnot contract
  | .callRet .. => fun _ st memo => .ok ((([], none, []), (st.1, st.2 + 1)), memo)
  | _ => fun _ _ _ => .error "unexpected callback"

private def scope : ElabScope := { funs := contract.funs }

private def literalTarget : RawStmt := .assign (.call "#array" []) (.num 0)

private def sourceText : String := "an inline array literal is not an assignment or delete target"

private def fullStatement (k : DecodeKnot contract) := knotF contract k (.stmt literalTarget)

/-- The production statement's early refusal reaches no callback. A cut
that would reject every callback therefore preserves the exact error. -/
theorem literal_target_refuses_at_zero_cut :
    fullStatement refusing scope ([], 2) {} =
      fullStatement (cut (fun _ _ => (0 : Nat)) 0 refusing) scope ([], 2) {} ∧
    fullStatement refusing scope ([], 2) {} = .error sourceText := by
  have refuses (j : DecodeKnot contract) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
      fullStatement j sc st memo = .error sourceText :=
    StmtConditional.literalTarget_refusal contract j literalTarget (.assign [] (.num 0)) sc st memo
  have sameProducer :
      (fun K : DecodeKnot contract => knotF contract K (.stmt literalTarget)) =
      (fun _ _ _ _ => Except.error sourceText) := by
    funext j sc st memo
    exact refuses j sc st memo
  refine ⟨knotF_stmt_cut_intermediate_v2 contract (fun _ _ => (0 : Nat)) 0 refusing
    literalTarget scope ([], 2) {} ⟨[], ?_, by simp⟩, refuses refusing scope ([], 2) {}⟩
  rw [sameProducer]
  exact .ofV1 (.constant _ _ _ _)

private def selfBody (j : DecodeKnot contract) :=
  (callBodyRec contract j).trySelfBody "f" (Γ := []) [] []

/-- A real self-call attempt reaches the callback. Its refusal is caught at
the original snapshot. A successful alternative exposes the returned counter. -/
theorem caught_self_body_keeps_snapshot :
    selfBody refusing scope ([], 2) {} =
      selfBody (cut (fun _ _ => (0 : Nat)) 1 refusing) scope ([], 2) {} ∧
    selfBody refusing scope ([], 2) {} = .ok ((none, ([], 2)), {}) ∧
    selfBody later scope ([], 2) {} = .ok ((none, ([], 3)), {}) := by
  obtain ⟨sites, trace⟩ := trySelfBody_trace_v2 contract refusing "f" [] [] [] scope ([], 2) {}
  refine ⟨trace.cut_run (fun _ _ => (0 : Nat)) 1 ?_, rfl, rfl⟩
  intro _ _
  exact Nat.zero_lt_succ 0

#print axioms literal_target_refuses_at_zero_cut
#print axioms caught_self_body_keeps_snapshot

end Solidity.Examples.ElabTotal.StmtTraceExistence.IntermediateV2
