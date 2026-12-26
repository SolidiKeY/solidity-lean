import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.NarrowPass
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.BytesCall
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Named
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.FnCall
import Solidity.Correctness.Elab.KnotStable.StmtDecreases
import Solidity.Syntax.Elab.StatementPreprocessingControl

/-! What the passes make of a statement's own expressions: each comes from one the statement was
written with, by a `Pass` of factor 35 (`prepared_origin`). Before the loop lowering, 5
(`loopPrepared_origin`). -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree StmtDecreases
variable {C : Contract}

/-- `bytesPure` and the conversion of the prepared value. -/
theorem bytes_pass [Ranks] [FreshNames] {Γ : ECtx} {n : Option Nat} {e e' out : RawExpr}
    (bytes : bytesPure C Γ e = .ok e') (conv : toBytesAt? C Γ n e e' = .ok out) : Pass C 5 e out := by
  have b := toBytesAt_near (bytesPure_pass C Γ e e' bytes) conv
  refine .of (Nat.le_trans b.1 (Nat.le_refl _)) fun N low => ?_
  have := b.2 N low
  have := (b.at low).1
  have := layer_facts C N out
  have pos : nest e = N → 0 < layer C N e := layer_pos
  by_cases h : nest e = N
  · have := pos h; omega
  · omega

/-- An expression of `t` comes from one of `s`, by a pass of factor `P`. -/
def Origin (C : Contract) (P : Nat) (s t : RawStmt) : Prop :=
  ∀ y ∈ t.exprs, ∃ x ∈ s.exprs, ∀ r : Ranks, @Pass r C P x y

theorem Origin.trans {P Q : Nat} {s t u : RawStmt} (h : Origin C P s t) (g : Origin C Q t u) :
    Origin C (Q * P) s u := fun z hz =>
  have ⟨y, hy, q⟩ := g z hz
  have ⟨x, hx, p⟩ := h y hy
  ⟨x, hx, fun r => @Pass.trans r _ _ _ _ _ _ (p r) (q r)⟩

theorem mapExprs_origin {F : RawExpr → Except String RawExpr} {P : Nat} (hP : 1 ≤ P)
    (hF : ∀ (r : Ranks) e e', F e = .ok e' → @Pass r C P e e') {s t : RawStmt}
    (h : s.mapExprsM F = .ok t) : Origin C P s t := fun y hy => by
  obtain ⟨x, hx, rfl | step⟩ := RawStmt.mapExprsM_origin F s t h y hy
  · exact ⟨x, hx, fun r => @Pass.mono r _ _ _ _ _ (@Pass.refl r _ x) hP⟩
  · exact ⟨x, hx, fun r => hF r x y step⟩

attribute [local irreducible] toBytesAt? in
theorem bytesStmt_origin [FreshNames] {Γ : ECtx} {s t : RawStmt} (h : bytesStmt C Γ s = .ok t) :
    Origin C 5 s t := by
  unfold bytesStmt at h
  obtain ⟨mid, step, h⟩ := RankPotential.bind_ok h
  have plain : Origin C 5 s mid := mapExprs_origin (P := 5) (by decide)
    (fun r e e' h => @Pass.mono r _ _ _ _ _ (@bytesPure_pass r _ C Γ e e' h) (by decide)) step
  have made {n : Option Nat} {o r z : RawExpr} (hr : bytesPure C Γ o = .ok r)
      (conv : toBytesAt? C Γ n o r = .ok z) (r : Ranks) : @Pass r C 5 o z := @bytes_pass C r _ _ _ _ _ _ hr conv
  split at h
  case h_5 => cases h; exact plain
  case h_1 _ _ T x o T' x' r _ =>
    obtain ⟨z, conv, h⟩ := RankPotential.bind_ok h
    cases h
    obtain ⟨i, hi, step⟩ := RankPotential.bind_ok step
    cases step
    have hr : bytesPure C Γ o = .ok r := by
      cases he : bytesPure C Γ o with
      | error => simp only [Option.mapM, he, Functor.map, Except.map] at hi; cases hi
      | ok => simp only [Option.mapM, he, Functor.map, Except.map] at hi; cases hi; rfl
    intro y hy
    cases List.mem_singleton.mp hy
    exact ⟨o, List.mem_cons_self, made hr conv⟩
  case h_2 _ _ l o l' r _ | h_3 _ _ _ l o _ l' r _ =>
    obtain ⟨z, conv, h⟩ := RankPotential.bind_ok h
    cases h
    obtain ⟨_, _, step⟩ := RankPotential.bind_ok step
    obtain ⟨_, hr, step⟩ := RankPotential.bind_ok step
    cases step
    intro y hy
    simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact plain _ List.mem_cons_self
    · exact ⟨o, .tail _ (.head _), made hr conv⟩
  case h_4 _ _ b o f r _ =>
    obtain ⟨z, conv, h⟩ := RankPotential.bind_ok h
    cases h
    obtain ⟨_, _, step⟩ := RankPotential.bind_ok step
    obtain ⟨_, hs, step⟩ := RankPotential.bind_ok step
    cases step
    rw [List.mapM_cons] at hs
    obtain ⟨_, hr, hs⟩ := RankPotential.bind_ok hs
    cases hs
    intro y hy
    simp only [RawStmt.exprs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact plain _ List.mem_cons_self
    · exact ⟨o, .tail _ (.head _), made hr conv⟩

/-- **The four passes of a statement.** -/
theorem prepared_origin [FreshNames] {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt}
    (h : Prepared C sc Γ s s') : Origin C 35 s s' := by
  obtain ⟨s₁, s₂, s₃, order, fn, bytes, narrow⟩ := h
  exact (((mapExprs_origin (Nat.le_refl 1) (fun r => @orderNamed_pass r C sc.funs) order).trans
    (mapExprs_origin (Nat.le_refl 1) (fun r => @fnPure_pass r _ C Γ) fn)).trans (bytesStmt_origin bytes)).trans
    (mapExprs_origin (P := 7) (by decide) (fun r => @narrowPure_pass r _ C sc.unchecked Γ) narrow)

/-- The three passes of a loop before it is lowered. -/
theorem loopPrepared_origin [FreshNames] {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt}
    (h : LoopPrepared C sc Γ s s') : Origin C 5 s s' := by
  obtain ⟨s₁, s₂, order, fn, bytes⟩ := h
  exact ((mapExprs_origin (Nat.le_refl 1) (fun r => @orderNamed_pass r C sc.funs) order).trans
    (mapExprs_origin (Nat.le_refl 1) (fun r => @fnPure_pass r _ C Γ) fn)).trans (bytesStmt_origin bytes)
end Solidity.ElabKnotLaws.RankPotential
