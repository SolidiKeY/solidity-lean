import Solidity.Semantics.Run
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Final

/-! Symbolic controls for the additive functional boundary; no recursive public
entry, Source simulation, or external runtime acceptance is claimed. -/
namespace Solidity.UncheckedNegationEntryV2.Controls
open Solidity.UncheckedNegationEntryV2
variable [FreshNames] (C : Contract)

-- The reviewable API includes every callback route and complete dispatch law.
#check closedStatement_eq
#check closedStatement_dispatch
#check closedStatement_cast
#check closedStatement_neg
#check callbacks_branch
#check callbacks_stmts
#check callbacks_scope
#check callbacks_dispatch
#check callbacks_memoryDispatch
#check panic_stmts
#check panic_scope
#check panic_call
#check callbacks_unchecked
#check functional_stmt
#check functional_hoist
#check functional_call
#check recursiveCallbacks_final
#check recursiveCallbacks_prepare
#check functional_twice_unchecked_neg
#check placedFunctional_twice_neg
#check functional_twice_neg_run

#check produceRaw_independent
#check closedStatement_neg_independent
#check functional_twice_neg_independent
#check trace_agree_sites
#check traceV2_agree_sites
#check uncheck_name_reflect
#check uncheck_height_le
#check uncheckStmts_height
#check unchecked_child_rank
#check functional_unchecked_rank_agree
#check opAssign_rank
#check functional_opAssign_rank_agree
#check functional_opAssign
#check functional_opAssign_output
#check functional_newArr_output_name
#check functional_incDec_output_name
#check functional_newArr_output_potential
#check functional_incDec_output_potential
#check functional_opAssign_output_potential
#check functional_packed_output_potential
#check functional_selector_output_potential
#check functional_publicDecode_output_potential
#check erc7201_output_potential
#check functional_erc7201_output_potential
#check functional_standardEncode_output_potential
#check recursiveCallbacks_memory_output_potential
#check erc7201_request_potential_lt
#check decode_request_potential_lt
#check functional_modifiedKnotF
#check functional_hash_output_potential
#check functional_internalDecode_output_potential
#check encode_output_potential
#check conversion_capture_output_potential
#check conversion_run_output_potential
#check hoist_conversion_output_potential
#check hoist_captured_conversion_output_potential
#check args_output_potential
#check foldConst_output_potential
#check named_output_potential
#check hoistWithCallbacks_output_potential
#check powerBodyWeights
#check powerBody_capture_potential_lt

/-- A preprocessing error propagates through the entire closed statement. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) (err : String)
    (failed : uncheckStmts ss = .error err) :
    functional C k (.stmt (.unchecked ss)) sc (Γ,n) memo = .error err := by
  rw [functional_unchecked, failed]
  rfl

/-- A caller-written conversion preserves the complete closed computation. -/
example (rc : ElabRec C) (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo)
    (l : RawExpr) (f : String) (args : List RawExpr) :
    closedStatement C rc (.assign l (.call f args)) sc (Γ,n) memo =
      elabStmtPClosedWith C rc (.assign l (.call f args)) sc (Γ,n) memo := by
  rw [closedStatement_cast]

/-- Scope exit restores locals while retaining the returned counter and memo. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss body : List RawStmt)
    (sc : ElabScope) (Γ finalΓ : ECtx) (n finalN : Nat) (memo finalMemo : CallMemo)
    (p : SProg C) (lowered : uncheckStmts ss = .ok body)
    (ran : elabStmtsPWith C (fun t => k (.stmt t)) body
      {sc with unchecked := true, top := false} (Γ,n) memo =
        .ok ((p,(finalΓ,finalN)),finalMemo)) :
    functional C k (.stmt (.unchecked ss)) sc (Γ,n) memo =
      .ok ((p,(Γ,finalN)),finalMemo) := by
  rw [functional_unchecked, lowered]
  change (do
    let ((p,(_,finalCounter)),finalMemo) ←
      elabStmtsPWith C (fun t => k (.stmt t)) body
        {sc with unchecked := true, top := false} (Γ,n) memo
    pure ((p,(Γ,finalCounter)),finalMemo)) = _
  rw [ran]
  rfl

/-- Distinct raw slots remain distinct even when their printed indices alias. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (tail : ECtx)
    (n m counter : Nat) (valid : n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256)
    (ra rd : List (String × Nat)) (sc : ElabScope) (memo : CallMemo) :
    let Γ : ECtx := ("se01",.val .int m rd)::("se1",.val .int n ra)::tail
    let scope := {sc with unchecked := true, top := false}
    let j := UncheckedNegationProducerV2.start C Γ scope "se01" "se1" counter
    let y := toString (Var.fresh "se" (j+1))
    let after : ECtx := (y,.val .int n)::(toString (Var.fresh "se" j),.val .uint 256)::Γ
    functional C (functional C k)
      (.stmt (.unchecked [.assign (.name "se01") (.unop .neg (.name "se1"))]))
      sc (Γ,counter) memo = (do
        fitCheck C after .int m (.name y)
        pure ((UncheckedNegationProducerV2.emitted C Γ n j (.there .here) .here,
          (Γ,j+2)),memo)) := by
  dsimp only
  exact functional_twice_neg_run C k (("se01",.val .int m rd)::("se1",.val .int n ra)::tail)
    "se01" "se1" n m counter valid ra rd
    (.there .here) .here (by rfl) (by rfl) sc memo

/-- An empty recognized byte literal still executes its generated allocation.
The original reader and advanced counter reach that callback; its state is retained. -/
private def materializationObserver (C : Contract) (P : SProg C) :
    ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .stmt _ => fun sc st memo =>
      .ok ((P, ([], st.2 + 2)),
        {memo with starts := ("materialized", if sc.unchecked then 1 else 0) :: memo.starts})
  | _ => throw "unexpected materialization entry"

example (P : SProg C) (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    functional C (materializationObserver C P) (.hoist (.call "#bytes" [])) sc (Γ,q) memo =
      .ok (((P, .name (toString (Var.fresh "mv" q))), ([],q+3)),
        {memo with starts := ("materialized", if sc.unchecked then 1 else 0) :: memo.starts}) := by
  rw [functional_bytesLiteral_run C _ "#bytes" [] [] rfl]
  change Except.map _ (Except.ok ((P ++ [], ([], q+1+2)),
    {memo with starts := ("materialized", if sc.unchecked then 1 else 0) :: memo.starts})) = _
  simp only [Except.map, List.append_nil, Nat.add_assoc]

/-- A generated callback failure remains the exact error, with no synthetic output. -/
example (err : String) (sc : ElabScope) (Γ : ECtx) (q : Nat) (memo : CallMemo) :
    functional C (fun _ => throw err) (.hoist (.call "#bytes" [])) sc (Γ,q) memo =
      .error err := by
  rw [functional_bytesLiteral_run C _ "#bytes" [] [] rfl]
  rfl

#check functional_array_output_potential
#check functional_array_run
#check functional_bytesLiteral_output_potential
#check structLiteral_output_potential
#check functional_structLiteral_output_potential

#check functional_sliceCopy_output_potential

end Solidity.UncheckedNegationEntryV2.Controls
