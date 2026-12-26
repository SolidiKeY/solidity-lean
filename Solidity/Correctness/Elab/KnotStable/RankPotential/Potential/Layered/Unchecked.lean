import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Wrapping

/-! `layered` at `unchecked { … }`: the rewritten statements are below the block (`layered_unchecked`).
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree StmtDecreases

variable {C : Contract} {sc : ElabScope}

/-- What the rewrite makes of one statement's own expressions. -/
def Rewrites (C : Contract) (sc : ElabScope) (s t : RawStmt) : Prop :=
  factor t = factor s ∧ Each C (reads sc s) (reads sc t)

attribute [local irreducible] RawExpr.uncheck

/-- Read a successful rewrite off, stage by stage. -/
local macro "rewritten " h:ident : tactic => `(tactic| (
  repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok $h; clear $h; have $h := next; clear next)
  cases $h:ident
  refine ⟨⟨rfl, ?_⟩, rfl, rfl⟩
  simp only [reads, RawStmt.exprs]
  repeat' with_reducible first
    | exact Each.nil
    | refine Each.cons ?_ ?_
    | refine Each.append ?_ ?_
    | exact uncheck_drop (by assumption)
    | exact uncheck_bare (by assumption)
    | exact uncheck_each (by assumption)
    | exact uncheck_option (by assumption)
    | exact uncheck_targets (by assumption)
    | exact Each.refl _))

/-- Rewriting a statement without blocks. -/
private theorem leaf_rewrites {s t : RawStmt} (h : s.mapExprsM RawExpr.uncheck = .ok t)
    (leaf : s.blocks = []) (op : ∀ o l r, s ≠ .opAssign o l r) :
    Rewrites C sc s t ∧ t.blocks = [] ∧ sourceLoop t = false := by
  cases s
  case opAssign o l r => exact absurd rfl (op o l r)
  case call f as =>
    obtain ⟨f', hf, h⟩ := RankPotential.bind_ok h
    obtain ⟨as', hs, h⟩ := RankPotential.bind_ok h
    cases h
    refine ⟨⟨rfl, ?_⟩, rfl, rfl⟩
    by_cases named : ∃ g, f' = .name g
    · obtain ⟨g, rfl⟩ := named
      cases ElabV3.uncheck_name_of_output f g hf
      exact .cons ((uncheck_each hs).drops.bare g) .nil
    · have out : reads sc (.call f' as') = f' :: as' := by
        cases f' <;> first | rfl | exact absurd ⟨_, rfl⟩ named
      rw [out]
      have within : reads sc (.call f as) = f :: as := by
        cases f <;> first | rfl | exact absurd ⟨_, uncheck_name hf⟩ named
      rw [within]
      exact .cons (uncheck_drop hf) (uncheck_each hs)
  case send T x r a full => cases T <;> rewritten h
  all_goals first | (cases leaf; done) | rewritten h

/-- A measure of a statement's own expressions that no rewrite raises, `x++` to `x +%= 1` included. -/
structure Sinks (C : Contract) (sc : ElabScope) (f : RawStmt → Nat) : Prop where
  kept : ∀ s t, Rewrites C sc s t → f t ≤ f s
  step : ∀ op w l l', w = .addW ∨ w = .subW → Drop C l l' → f (.opAssign w l' (.num 1)) ≤ f (.incDec op l)

private theorem uncheck_mosts {k : Nat} {f : RawStmt → Nat} (sinks : Sinks C sc f) (n : Nat) :
    ∀ ss, CalleeKernel.listWeight ss = n → ∀ out, uncheckStmts ss = .ok out →
      mosts k f out ≤ mosts k f ss := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨s, ss⟩) rfl out h
    · rw [uncheckStmts.eq_def] at h; cases h; exact Nat.le_refl _
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        mosts k f out ≤ mosts k f b := ih _ hb b rfl out h
    clear ih
    have pos := CalleeKernel.stmtWeight_pos s
    have part {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s) := rest h (Nat.lt_add_right _ hb)
    have tail {s' : RawStmt} (ht : (uncheckStmts ss >>= fun ss' => pure (s' :: ss')) = .ok out)
        (head : most k f s' ≤ most k f s) : mosts k f out ≤ mosts k f (s :: ss) := by
      obtain ⟨ss', hs, h⟩ := RankPotential.bind_ok ht
      cases h
      have := rest hs (by omega)
      simp only [mosts]
      omega
    rw [uncheckStmts.eq_def] at h
    cases s
    case assignIncDec => cases h
    case checked o b =>
      cases o
      · cases h
      · simp only [pure_bind] at h
        obtain ⟨b', hx, h⟩ := RankPotential.bind_ok h
        have := rest hx (by simp only [CalleeKernel.stmtWeight]; omega)
        have := sinks.kept (.checked .ignoring b) (.checked .ignoring b') ⟨rfl, .nil⟩
        refine tail h ?_
        simp only [most]; omega
    case incDec op l =>
      simp only [pure_bind] at h
      obtain ⟨l', hl, h⟩ := RankPotential.bind_ok h
      refine tail h (sinks.step op _ l l' ?_ (uncheck_drop hl))
      split <;> simp
    case opAssign op l e =>
      simp only [pure_bind] at h
      obtain ⟨l', hl, h⟩ := RankPotential.bind_ok h
      obtain ⟨e', he, h⟩ := RankPotential.bind_ok h
      refine tail h (sinks.kept _ _ ⟨rfl, .cons
        (((uncheck_drop hl).binop (uncheck_drop he) op ?_).trans (wrap_drop ?_)) .nil⟩)
      · rintro k rfl; exact uncheck_num he
      · cases op <;> simp
    case pushOpAssign op b r =>
      simp only [pure_bind] at h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      obtain ⟨r', hr, h⟩ := RankPotential.bind_ok h
      exact tail h (sinks.kept _ _ ⟨rfl, .cons (uncheck_drop hb) (.cons (uncheck_drop hr) .nil)⟩)
    case pushIncDec op b =>
      simp only [pure_bind] at h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      exact tail h (sinks.kept _ _ ⟨rfl, .cons (uncheck_drop hb) .nil⟩)
    case ite c a b =>
      simp only [pure_bind] at h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hb (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.ite c a b) (.ite c' a' b') ⟨rfl, .cons (uncheck_drop hc) .nil⟩
      exact tail h (by simp only [most]; omega)
    case unchecked a =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.unchecked a) (.unchecked a') ⟨rfl, .nil⟩
      exact tail h (by simp only [most]; omega)
    case block a =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.block a) (.block a') ⟨rfl, .nil⟩
      exact tail h (by simp only [most]; omega)
    case tryCall r g xs rets a b code c d =>
      simp only [pure_bind] at h
      obtain ⟨r', hr, h⟩ := RankPotential.bind_ok h
      obtain ⟨xs', hxs, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨d', hd, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hb (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hc (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hd (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.tryCall r g xs rets a b code c d)
        (.tryCall r' g xs' rets a' b' code c' d')
        ⟨rfl, .cons (uncheck_drop hr) (uncheck_each hxs)⟩
      exact tail h (by simp only [most]; omega)
    case whileLoop i c a =>
      simp only [pure_bind] at h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.whileLoop i c a) (.whileLoop i c' a')
        ⟨rfl, (Each.refl _).append (.cons (uncheck_drop hc) .nil)⟩
      exact tail h (by simp only [most]; omega)
    case doWhile i a c =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.doWhile i a c) (.doWhile i a' c')
        ⟨rfl, (Each.refl _).append (.cons (uncheck_drop hc) .nil)⟩
      exact tail h (by simp only [most]; omega)
    case loop i c a =>
      simp only [pure_bind] at h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.loop i c a) (.loop i c' a')
        ⟨rfl, (Each.refl _).append (.cons (uncheck_drop hc) .nil)⟩
      exact tail h (by simp only [most]; omega)
    case forLoop i a c b d =>
      simp only [pure_bind] at h
      obtain ⟨a', ha, h⟩ := RankPotential.bind_ok h
      obtain ⟨c', hc, h⟩ := RankPotential.bind_ok h
      obtain ⟨b', hb, h⟩ := RankPotential.bind_ok h
      obtain ⟨d', hd, h⟩ := RankPotential.bind_ok h
      have := part ha (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hb (by simp only [CalleeKernel.stmtWeight]; omega)
      have := part hd (by simp only [CalleeKernel.stmtWeight]; omega)
      have := sinks.kept (.forLoop i a c b d) (.forLoop i a' c' b' d')
        ⟨rfl, (Each.refl _).append (uncheck_option hc)⟩
      exact tail h (by simp only [most]; omega)
    all_goals
      obtain ⟨s', hs, h⟩ := RankPotential.bind_ok h
      have ⟨kept, flat, once⟩ := leaf_rewrites (C := C) (sc := sc) hs rfl (by simp)
      refine tail h (most_le.mpr ?_)
      rw [flat, once]
      simpa [most] using sinks.kept _ _ kept

private theorem depth_sinks (r : Ranks) : Sinks C sc fun s => @codecs r (reads sc s) where
  kept _ _ h := h.2.drops.1 r
  step op w l l' hw h := by
    have := h.1 r
    rcases hw with rfl | rfl <;>
      (simp only [reads, RawStmt.exprs, codecs, codec, opRank]; omega)

private theorem height_sinks : Sinks C sc fun s => nests (reads sc s) where
  kept _ _ h := h.2.drops.2.1
  step op w l l' hw h := by
    have := h.2.1
    rcases hw with rfl | rfl <;>
      (simp only [reads, RawStmt.exprs, nests, nest, outer, Bool.false_eq_true, if_false]; omega)

private theorem heavy_sinks (N : Nat) : Sinks C sc fun s => factor s * layers C N (reads sc s) where
  kept _ _ h := by rw [h.1]; exact Nat.mul_le_mul_left _ (h.2.drops.2.2.1 N)
  step op w l l' hw h := by
    have low := h.2.2 N
    have := h.2.1
    by_cases deep : N ≤ nest l'
    · have := layer_pos_of (C := C) (Nat.le_trans deep this)
      rcases hw with rfl | rfl <;>
        (simp only [reads, RawStmt.exprs, layers, layer, factor, outer, gate, Bool.false_eq_true, if_false]
         repeat' split
         all_goals omega)
    · rcases hw with rfl | rfl <;>
        (simp only [reads, RawStmt.exprs, layers, layer, nest, factor, outer, gate, Bool.false_eq_true, if_false]
         rw [if_pos (by omega)]
         omega)

/-- **The field `unchecked`.** -/
theorem layered_unchecked [FreshNames] (ss body : List RawStmt) (sc : ElabScope)
    (run : uncheckStmts ss = .ok body) : ∀ t ∈ body,
      WellFoundedRelation.rel (layered C (.stmt t) {sc with unchecked := true, top := false})
        (layered C (.stmt (.unchecked ss)) sc) := by
  intro t ht
  rw [layered_scope C (.stmt t) (show ({sc with unchecked := true, top := false} : ElabScope).funs = sc.funs from rfl)]
  have fall {k : Nat} {f : RawStmt → Nat} (sinks : Sinks C sc f) : most k f t ≤ most k f (.unchecked ss) :=
    Nat.le_trans (mosts_mem ht) (Nat.le_trans (uncheck_mosts sinks _ ss rfl body run)
      (by simp only [most]; omega))
  refine rank_lt (fall (depth_sinks _)) (fall (depth_sinks _)) (fall height_sinks) fun _ _ same => ?_
  have : heavy C sc (height sc t) t ≤ heavy C sc (height sc (.unchecked ss)) (.unchecked ss) := by
    rw [show height sc t = _ from same]; exact fall (heavy_sinks _)
  have size : loopWeight t < loopWeight (.unchecked ss) := by
    have := loopWeight_mem ht
    rw [StmtDecreases.uncheck_weight _ ss body rfl run] at this
    simp only [loopWeight]; omega
  omega
end Solidity.ElabKnotLaws.RankPotential
