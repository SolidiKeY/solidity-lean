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

private def readerReturning : DecodeKnot contract
  | .stmt _ => fun sc st memo =>
      if sc.top then .error "branch reader not installed"
      else .ok (([], ([], if sc.unchecked then st.2 + 1 else st.2 * 2)), memo)
  | _ => fun _ _ _ => .error "unexpected callback"

/-- The production block `{ revert; }`, with a supplied child callback, installs
its branch reader and retains the incoming unchecked flag. The child returns a
new counter and clears locals; the production return restores the caller's
locals and preserves the exact memo. Calling the child at the original top-level
reader refuses, so the successful production results observe the reader change. -/
theorem production_block_reads_and_returns (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    knotF contract readerReturning (.stmt (.block [.revert]))
      {scope with unchecked := true} (Γ, n) memo = .ok (([], (Γ, n + 1)), memo) ∧
    knotF contract readerReturning (.stmt (.block [.revert]))
      scope (Γ, n) memo = .ok (([], (Γ, n * 2)), memo) ∧
    readerReturning (.stmt .revert) scope (Γ, n) memo =
      .error "branch reader not installed" := by
  refine ⟨?_, ?_, rfl⟩
  · exact (knotF_block contract readerReturning [.revert]
      {scope with unchecked := true} (Γ, n) memo).trans (by rfl)
  · exact (knotF_block contract readerReturning [.revert]
      scope (Γ, n) memo).trans (by rfl)

#print axioms production_block_reads_and_returns

#print axioms literal_target_refuses_at_zero_cut
#print axioms caught_self_body_keeps_snapshot

end Solidity.Examples.ElabTotal.StmtTraceExistence.IntermediateV2
