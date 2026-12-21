import Solidity.Syntax.Elab.KnotV2
import Solidity.Goals.ElabTotal

/-! Successful-run induction for the measured elaborator record. -/
namespace Solidity.Correctness.Elab.KnotLaws

open Semantics Goals

variable [FreshNames] {C : Contract}

private abbrev Kept (Q : ElabPreds C) (r : ElabRec C) : Prop :=
  ElabSat Q.hoist r.hoist ∧ ElabSat Q.hoistStmt r.hoistStmt ∧
    ElabSat Q.elabStmtP r.elabStmtP ∧ ElabSat Q.elabStmt1 r.elabStmt1 ∧
      ElabSat Q.elabStmtsP r.elabStmtsP

private abbrev Preserved (Q : ElabPreds C) : Prop :=
  ∀ r : ElabRec C, Kept Q r →
    ElabSat Q.hoist (hoistWith C r) ∧ ElabSat Q.hoistStmt (hoistStmtWith C r) ∧
      ElabSat Q.elabStmtP (elabStmtPWith C r) ∧
        ElabSat Q.elabStmt1 (elabStmt1With C r) ∧
          ElabSat Q.elabStmtsP (elabStmtsStep C r)

omit [FreshNames] in
private theorem sat_throw {α β : Type}
    (Q : α → ElabScope → ECtx × Nat → β → ECtx × Nat → Prop) :
    ElabSat Q (fun _ => throw "") := by
  intro a sc st b st' ⟨m, m', h⟩
  cases h

private def masked (r : ElabRec C) : ElabRec C :=
  { r with
    hoist := fun _ => throw ""
    hoistStmt := fun _ => throw ""
    elabStmtP := fun _ => throw ""
    elabStmt1 := fun _ => throw ""
    elabStmtsP := fun _ => throw "" }

private theorem list_kept (Q : ElabPreds C) (step : Preserved Q)
    (stmt : RawStmt → ElabM (SProg C)) (hp : ElabSat Q.elabStmtP stmt) :
    ElabSat Q.elabStmtsP (elabStmtsPWith C stmt) := by
  intro ss
  induction ss using (measure List.length).wf.induction with
  | h ss ih =>
    let tail : List RawStmt → ElabM (SProg C) := fun ts =>
      if ts.length < ss.length then elabStmtsPWith C stmt ts else throw ""
    have ht : ElabSat Q.elabStmtsP tail := by
      intro ts sc st b st' hr
      by_cases hlt : ts.length < ss.length
      · exact ih ts hlt sc st b st' (by simpa only [tail, if_pos hlt] using hr)
      · exact sat_throw Q.elabStmtsP ts sc st b st'
          (by simpa only [tail, if_neg hlt] using hr)
    let r : ElabRec C := {masked (default : ElabRec C) with
      elabStmtP := stmt, elabStmtsP := tail}
    have hk : Kept Q r := ⟨sat_throw _, sat_throw _, hp, sat_throw _, ht⟩
    have he : elabStmtsStep C r ss = elabStmtsPWith C stmt ss := by
      cases ss with
      | nil => rfl
      | cons s ss =>
        simp only [elabStmtsStep, elabStmtsPWith, r, tail, List.length_cons,
          Nat.lt_succ_self, ↓reduceIte]
    rw [← he]
    exact (step r hk).2.2.2.2 ss

private theorem hoistStmt_kept (Q : ElabPreds C) (step : Preserved Q)
    (r : ElabRec C) (hh : ElabSat Q.hoist r.hoist)
    (hl : ElabSat Q.elabStmtsP r.elabStmtsP) : ElabSat Q.hoistStmt (hoistStmtWith C r) := by
  let r' := { r with
    hoistStmt := fun _ => throw ""
    elabStmtP := fun _ => throw ""
    elabStmt1 := fun _ => throw "" }
  exact (step r' ⟨hh, sat_throw _, sat_throw _, sat_throw _, hl⟩).2.1

private theorem stmt1_kept (Q : ElabPreds C) (step : Preserved Q)
    (r : ElabRec C) (hh : ElabSat Q.hoist r.hoist)
    (hp : ElabSat Q.elabStmtP r.elabStmtP)
    (hl : ElabSat Q.elabStmtsP r.elabStmtsP) :
    ElabSat Q.elabStmt1 (elabStmt1ClosedWith C r) := by
  let r' := {r with hoistStmt := fun _ => throw "", elabStmt1 := fun _ => throw ""}
  have h1 := (step r' ⟨hh, sat_throw _, hp, sat_throw _, hl⟩).2.2.2.1
  have h2 := (step {r' with elabStmt1 := elabStmt1With C r'}
    ⟨hh, sat_throw _, hp, h1, hl⟩).2.2.2.1
  change ElabSat Q.elabStmt1 (elabStmt1ClosedWith C r') at h2
  rw [elabStmt1ClosedWith_independent C
    {r with hoistStmt := fun _ => throw ""} (fun _ => throw "")] at h2
  exact h2

private theorem stmtP_kept (Q : ElabPreds C) (step : Preserved Q)
    (r : ElabRec C) (hk : Kept Q r) :
    ElabSat Q.elabStmtP (elabStmtPClosedWith C r) := by
  have hp := (step r hk).2.2.1
  exact (step {r with elabStmtP := elabStmtPWith C r}
    ⟨hk.1, hk.2.1, hp, hk.2.2.2.1, hk.2.2.2.2⟩).2.2.1

private theorem structural_kept (Q : ElabPreds C) (step : Preserved Q)
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr))
    (good : ∀ h, ElabSat Q.hoist h → Kept Q (record h))
    (hl : ElabSat Q.elabStmtsP stmts) (hf : ElabSat Q.hoist fallback) :
    ElabSat Q.hoist (ElabHoist.namedStructural C record stmts fallback) := by
  have hn : ElabSat Q.hoist (ElabHoist.namedClosure C (record fallback) fallback) := by
    intro e
    cases e
    case named f ns args =>
      unfold ElabHoist.namedClosure
      have hk := good fallback hf
      exact (step {record fallback with hoist := fallback} ⟨hf, hk.2⟩).1 (.named f ns args)
    all_goals exact hf _
  have fuel (n : Nat) : ElabSat Q.hoist
      (ElabHoist.hoistFuel C record stmts
        (ElabHoist.namedClosure C (record fallback) fallback) n) := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      intro e
      simp only [ElabHoist.hoistFuel]
      split
      · let child := ElabHoist.hoistFuel C record stmts
          (ElabHoist.namedClosure C (record fallback) fallback) n
        have hk := good child ih
        exact (step
          { record child with
            hoist := child
            elabStmtsP := stmts
            hoistArgs := hoistArgsWith C child
            hoistBinop := hoistBinopWith C child }
          ⟨ih, hk.2.1, hk.2.2.1, hk.2.2.2.1, hl⟩).1 e
      · exact hn e
  intro e
  exact fuel e.nodes e

private abbrev callbacks (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (stmt : RawStmt → ElabM (SProg C))
    (ret : (f : String) → (args : List RawExpr) → (res : Option (Var × PrimTy)) →
      Nat → Bool → Bool → Bool → Bool →
      ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy))) : ElabRec C :=
  elabRecWithProducers C (elabRecWithCallbacks C hoist stmt ret)
    (panicProducerWithCallbacks C stmt ret)

private theorem callbacks_kept (Q : ElabPreds C) (step : Preserved Q)
    (h : RawExpr → ElabM (SProg C × RawExpr))
    (p : RawStmt → ElabM (SProg C))
    (r : (f : String) → (args : List RawExpr) → (res : Option (Var × PrimTy)) →
      Nat → Bool → Bool → Bool → Bool →
      ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)))
    (hh : ElabSat Q.hoist h) (hp : ElabSat Q.elabStmtP p) :
    Kept Q (callbacks h p r) := by
  have hl := list_kept Q step p hp
  have hs := hoistStmt_kept Q step (callbacks h p r) hh hl
  have h1 := stmt1_kept Q step (callbacks h p r) hh hp hl
  refine ⟨hh, hs, hp, ?_, hl⟩
  rw [← elabStmt1ClosedWith_independent C (callbacks h p r) (fun _ => throw "")] at h1
  exact h1

/-- Every permitted measured knot admits the original five-field successful-run
induction principle, including arbitrary helper records and memo observations. -/
theorem elabRecV2_induction {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (C : Contract) :
    Goals.ElabKernelInduction C (elabRecV2 μ C ()) := by
  intro QH QS QP Q1 QL preserve
  let Q : ElabPreds C := ⟨QH, QS, QP, Q1, QL⟩
  have step : Preserved Q := fun r h => preserve r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  let P : (i : ElabV2.Call) → ElabScope → ECtx × Nat →
      ElabV2.Call.Res C i → ECtx × Nat → Prop := fun i => match i with
    | .hoist e => QH e
    | .stmt s => QP s
    | .callRet .. => fun _ _ _ _ => True
  have assemble (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
      (hk : ElabV2.Sat P k) : Kept Q
      (callbacks (hoistWithCallbacks C (fun e => k (.hoist e))
        (fun s => k (.stmt s))
        (fun f args res w t c n sf => k (.callRet f args res w t c n sf)))
        (fun s => k (.stmt s))
        (fun f args res w t c n sf => k (.callRet f args res w t c n sf))) := by
    have hh : ElabSat Q.hoist (fun e => k (.hoist e)) := by
      intro e sc st b st' ⟨m, m', hr⟩
      exact hk (.hoist e) sc st b st' m m' hr
    have hp : ElabSat Q.elabStmtP (fun s => k (.stmt s)) := by
      intro s sc st b st' ⟨m, m', hr⟩
      exact hk (.stmt s) sc st b st' m m' hr
    apply callbacks_kept Q step _ _ _ ?_ hp
    exact structural_kept Q step _ _ _
      (fun h hh => callbacks_kept Q step h _ _ hh hp) (list_kept Q step _ hp) hh
  have fixed : ElabV2.Sat P (ElabV2.fix μ (knotF C)) := by
    apply ElabV2.fix_induction P
    intro k hk i sc st b st' m m' hr
    have ha := assemble k hk
    cases i with
    | hoist e => exact (step _ ha).1 e sc st b st' ⟨m, m', hr⟩
    | stmt s => exact stmtP_kept Q step _ ha s sc st b st' ⟨m, m', hr⟩
    | callRet => trivial
  exact assemble (ElabV2.fix μ (knotF C)) fixed

end Solidity.Correctness.Elab.KnotLaws
