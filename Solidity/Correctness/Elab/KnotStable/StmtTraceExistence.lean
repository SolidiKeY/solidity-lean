import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.IntermediateV2

namespace Solidity.ElabAgree.StmtTraceExistence

open Semantics ElabV2 TraceToolsV2 TraceLetsV2

variable (C : Contract) [FreshNames]

/-- The landed preparation witness embeds without changing any callback site. -/
theorem hoistStmt_trace_v2 (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k
      (fun K => (callBodyRec C K).hoistStmt s) sc st memo sites := by
  obtain ⟨sites, traced⟩ := hoistStmt_trace C k s sc st memo
  exact ⟨sites, .ofV1 traced⟩

private theorem guard_trace_v2 (k : DecodeKnot C) {β : Type}
    (p : Prop) [Decidable p] (F G : DecodeKnot C → ElabM β)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (yes : p → ∃ sites, DecodeTraceV2 C k F sc st memo sites)
    (no : ¬p → ∃ sites, DecodeTraceV2 C k G sc st memo sites) :
    ∃ sites, DecodeTraceV2 C k (fun K => if p then F K else G K) sc st memo sites := by
  by_cases hp : p
  · simpa only [if_pos hp] using yes hp
  · simpa only [if_neg hp] using no hp

namespace ParentTraceTools
open Lean Meta Elab Tactic
/-- Inspect the production head before selecting a field or a guard rule. -/
elab "stmt_parent_field " hs:ident+ : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    let head := producer.consumeMData.getAppFn
    unless head.isProj || head.isConst && head.constName!.toString.startsWith "Solidity.ElabRec." do
      throwError "not a record callback"
    for h in hs do
      let saved ← saveState
      try evalTactic (← `(tactic| exact $h _ _ _ _)); return
      catch _ => saved.restore
    throwError "no callback trace"
/-- Split only a visible guard, without normalizing an entire suffix. -/
elab "stmt_parent_guard" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← g.getType
    unless t.isAppOfArity ``Exists 2 do throwError "not an existence goal"
    let body := t.getAppArgs[1]!.bindingBody!
    unless body.isAppOfArity ``DecodeTraceV2 8 do throwError "not a v2 trace"
    let .lam _ _ producer _ := body.getAppArgs[3]!.consumeMData |
      throwError "not a producer lambda"
    unless producer.consumeMData.getAppFn.isConstOf ``ite do throwError "not a guard"
    evalTactic (← `(tactic| apply guard_trace_v2))
end ParentTraceTools
open ParentTraceTools

/-- Both preprocessing passes retain actual successful outputs and refused prefixes. -/
private theorem stmtP_trace_v2 (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (hh : ∀ e sc st memo, ∃ sites, DecodeTraceV2 C k (fun K => (R K).hoist e) sc st memo sites)
    (hp : ∀ s sc st memo, ∃ sites, DecodeTraceV2 C k (fun K => (R K).elabStmtP s) sc st memo sites)
    (hb : ∀ ss sc st memo, ∃ sites, DecodeTraceV2 C k (fun K => (R K).elabStmtsP ss) sc st memo sites)
    (hs : ∀ s sc st memo, ∃ sites, DecodeTraceV2 C k (fun K => (R K).hoistStmt s) sc st memo sites)
    (hf : ∀ s sc st memo, ∃ sites, DecodeTraceV2 C k (fun K => (R K).elabStmt1 s) sc st memo sites)
    (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => elabStmtPWith C (R K) s) sc st memo sites := by
  unfold elabStmtPWith
  repeat' first
    | exact PUnit.unit
    | trace2_let
    | trace2_constant
    | trace2_local
    | stmt_parent_field hh hp hb hs hf
    | trace2_step
    | stmt_parent_guard
    | (intro v)
    | (dsimp -zeta only)
    | split
    | trace2_cases

/-- The actual closed statement computation has a full-domain ordered V2 trace.
This is trace existence only; selected-site correspondence and rank remain separate. -/
theorem knotF_stmt_trace_exists_v2 (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt s)) sc st memo sites := by
  have hh (e scope state store) := (decodeActualHoist_trace C k e scope state store).imp
    (fun _ traced => DecodeTraceV2.ofV1 traced)
  have hb (ss scope state store) := (decodeStmts_trace C k scope ss state store).imp
    (fun _ traced => DecodeTraceV2.ofV1 traced)
  have inner (t : RawStmt) (scope : ElabScope) (state : ECtx × Nat) (store : CallMemo) :=
    stmtP_trace_v2 C k (callBodyRec C) hh
      (fun t sc st memo => ⟨_, .ofV1 (.call (.stmt t) sc st memo)⟩)
      hb (hoistStmt_trace_v2 C k) (elabStmt1_trace_v2 C k) t scope state store
  exact stmtP_trace_v2 C k
    (fun K => {callBodyRec C K with elabStmtP := elabStmtPWith C (callBodyRec C K)})
    hh inner hb (hoistStmt_trace_v2 C k) (elabStmt1_trace_v2 C k) s sc st memo

/-- H7884 replacement: select one production-root V2 certificate before choosing
any rank. Cut agreement is conditional on strict decrease at that same list of
sites. This does not discharge the original V1 rank premise or assert a unique
operational callback history beyond the existing V2 trace interface. -/
theorem knotF_stmt_selected_trace_cut_v2 (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt s)) sc st memo sites ∧
      ∀ {α : Type} [WellFoundedRelation α]
        [DecidableRel (WellFoundedRelation.rel (α := α))]
        (μ : Call → ElabScope → α) (level : α),
        (∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) level) →
        knotF C k (.stmt s) sc st memo = knotF C (cut μ level k) (.stmt s) sc st memo := by
  obtain ⟨sites, traced⟩ := knotF_stmt_trace_exists_v2 C k s sc st memo
  refine ⟨sites, traced, ?_⟩
  intro α _ _ μ level decreases
  exact knotF_stmt_cut_intermediate_v2 C μ level k s sc st memo ⟨sites, traced, decreases⟩

#print axioms knotF_stmt_selected_trace_cut_v2

#print axioms knotF_stmt_trace_exists_v2

end Solidity.ElabAgree.StmtTraceExistence
