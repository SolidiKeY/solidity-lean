import Solidity.Correctness.Elab.KnotStable.HoistEncodeConditional

namespace Solidity.Examples.ElabTotal.HoistEncodeConditional
open Semantics ElabAgree.HoistEncodeConditional
variable {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- An empty generated body reaches no recursive entry, at any cut level. -/
theorem empty_body (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    StmtsBelow μ level k sc [] st memo := True.intro

/-- A failure in a generated declaration prevents every later statement from
being invoked: even an arbitrary suffix needs no decrease hypothesis. -/
theorem failed_prefix (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (s : RawStmt) (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (err : String) (hlt : WellFoundedRelation.rel (μ (.stmt s) sc) level)
    (hfail : k (.stmt s) sc st memo = .error err) :
    elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s)) (s :: ss) sc st memo =
      elabStmtsPWith C (fun s => k (.stmt s)) (s :: ss) sc st memo := by
  apply stmts_cut_run
  refine ⟨hlt, ?_⟩
  intro P st' memo' hr
  rw [hfail] at hr
  cases hr

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- A reached first statement cannot be hidden behind a nondecreasing cut. -/
theorem reached_first_requires_decrease
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (s : RawStmt) (ss : List RawStmt) (st : ECtx × Nat) (memo : CallMemo)
    (hnot : ¬ WellFoundedRelation.rel (μ (.stmt s) sc) level) :
    ¬ StmtsBelow μ level k sc (s :: ss) st memo := fun h => hnot h.1

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- A successful prefix sends the exact new context, counter and memo to the
suffix obligation, even when all three differ from their initial values. -/
theorem successful_prefix_state
    (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope)
    (s : RawStmt) (ss : List RawStmt) (st st' : ECtx × Nat)
    (memo memo' : CallMemo) (P : SProg C)
    (h : StmtsBelow μ level k sc (s :: ss) st memo)
    (hr : k (.stmt s) sc st memo = .ok ((P, st'), memo')) :
    StmtsBelow μ level k sc ss st' memo' := h.2 P st' memo' hr

/-- A byte capture's tracked interpretation is the actual production helper,
for arbitrary statement outcomes and all fresh-name implementations. -/
theorem byte_capture_production [FreshNames] (site : Site) (a : RawExpr)
    (f : RawStmt → ElabM (SProg C)) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    (EncodingM.bytes site a).run f sc st memo = abiMemBytesWith C f a sc st memo := by
  rw [EncodingM.run_bytes]

/-- A non-name byte argument requests its fresh memory declaration
at the incremented counter, with its input context and memo preserved. -/
theorem byte_capture_request [FreshNames] (f : RawStmt → ElabM (SProg C))
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (EncodingM.bytes .dynamicBytes (.num 7)).reaches f sc (Γ, n) memo
      .dynamicBytes (.declMemory (.named "bytes") (toString (Var.fresh "mv" n))
        (some (.num 7))) sc (Γ, n + 1) memo := by
  simp only [EncodingM.bytes, Bind.bind, Pure.pure, EncodingM.bind,
    EncodingM.pure, EncodingM.lift, EncodingM.statements, EncodingM.request]
  refine Or.inr ⟨PUnit.unit, (Γ, n), memo, rfl, ?_⟩
  refine Or.inr ⟨Var.fresh "mv" n, (Γ, n + 1), memo, rfl, ?_⟩
  exact Or.inl (Or.inl ⟨trivial, rfl, trivial, rfl, rfl⟩)

/-- A name already synthesizing as a memory path reaches no statement
callback, regardless of cut level or callback behavior. -/
theorem memory_name_no_request [FreshNames] (f : RawStmt → ElabM (SProg C))
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo)
    (x : String) (T : Ty) (p : MPath C Γ.toNCtx.ctx T)
    (hmemory : synth C Γ.toNCtx (.name x) = .ok (.mpath T p))
    (site : Site) (s : RawStmt) (sc' : ElabScope) (st' : ECtx × Nat) (memo' : CallMemo) :
    ¬ (EncodingM.bytes .dynamicBytes (.name x)).reaches f sc (Γ, n) memo
      site s sc' st' memo' := by
  simp only [EncodingM.bytes, Bind.bind, EncodingM.bind, EncodingM.lift]
  rintro (h | ⟨Γ', st₁, memo₁, hr, h⟩)
  · exact h
  · change Except.ok ((Γ.toNCtx, (Γ, n)), memo) = .ok ((Γ', st₁), memo₁) at hr
    cases hr
    simp only [hmemory, Pure.pure, EncodingM.pure, EncodingM.lift] at h

end Solidity.Examples.ElabTotal.HoistEncodeConditional
