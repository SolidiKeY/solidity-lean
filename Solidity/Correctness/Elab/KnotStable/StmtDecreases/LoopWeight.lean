import Solidity.Syntax.Elab.MeasureV2

/-! A statement weight that loop lowering lowers: a source loop counts its
parts twice, which pays for the flags and guards lowering puts around them. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics

mutual
  /-- Statement nodes, source loops doubled; `50` and `20` cover the generated nodes. -/
  def loopWeight : RawStmt → Nat
    | .block b | .unchecked b | .checked _ b => listWeight b + 1
    | .ite _ t e => listWeight t + listWeight e + 1
    | .tryCall _ _ _ _ ok err _ pnc other =>
      listWeight ok + listWeight err + listWeight pnc + listWeight other + 1
    | .loop _ _ b => listWeight b + 20
    | .whileLoop _ _ b | .doWhile _ b _ => 2 * listWeight b + 50
    | .forLoop _ i _ u b => 2 * (listWeight i + listWeight u + listWeight b) + 50
    | _ => 1
  def listWeight : List RawStmt → Nat
    | [] => 0
    | s :: ss => loopWeight s + listWeight ss
end

private theorem list_nil : listWeight [] = 0 := rfl
private theorem list_cons (s : RawStmt) (ss : List RawStmt) :
    listWeight (s :: ss) = loopWeight s + listWeight ss := rfl
private theorem list_append (xs ys : List RawStmt) :
    listWeight (xs ++ ys) = listWeight xs + listWeight ys := by
  induction xs with
  | nil => simp only [List.nil_append, listWeight, Nat.zero_add]
  | cons s ss ih => simp only [List.cons_append, listWeight, ih, Nat.add_assoc]

theorem loopWeight_pos (s : RawStmt) : 0 < loopWeight s := by
  cases s <;> simp only [loopWeight] <;> omega

theorem loopWeight_mem {s : RawStmt} {ss : List RawStmt} (h : s ∈ ss) :
    loopWeight s ≤ listWeight ss := by
  induction ss with
  | nil => cases h
  | cons t ss ih =>
    rw [list_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private def Obs {α : Type} (x : LowerM α) (Q : α → Prop) : Prop :=
  ∀ fl sc st m a fl' st' m', x fl sc st m = .ok (((a, fl'), st'), m') → Q a
private theorem obs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    Obs (pure a) Q := by
  intro fl sc st m b fl' st' m' he
  cases he
  exact h
private theorem obs_bind {α β : Type} {x : LowerM α} {f : α → LowerM β}
    {P : α → Prop} {Q : β → Prop} (hx : Obs x P)
    (hf : ∀ a, P a → Obs (f a) Q) : Obs (x >>= f) Q := by
  intro fl sc st m b fl' st' m' h
  change (do let (((a, fl₁), s), n) ← x fl sc st m; f a fl₁ sc s n) =
    .ok (((b, fl'), st'), m') at h
  cases he : x fl sc st m with
  | error err => simp only [he, bind, Except.bind] at h; cases h
  | ok v =>
    rcases v with ⟨⟨⟨a, fl₁⟩, s⟩, n⟩
    simp only [he, bind, Except.bind] at h
    exact hf a (hx fl sc st m a fl₁ s n he) fl₁ sc s n b fl' st' m' h
private theorem obs_any {α β : Type} {x : LowerM α} {f : α → LowerM β}
    {Q : β → Prop} (hf : ∀ a, Obs (f a) Q) : Obs (x >>= f) Q :=
  obs_bind (P := fun _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun a _ => hf a)
private theorem obs_throw {α : Type} {err : String} {Q : α → Prop} :
    Obs (throw err : LowerM α) Q := by
  intro fl sc st m a fl' st' m' h
  cases h
private theorem obs_mono {α : Type} {x : LowerM α} {P Q : α → Prop}
    (hx : Obs x P) (h : ∀ a, P a → Q a) : Obs x Q :=
  fun fl sc st m a fl' st' m' he => h a (hx fl sc st m a fl' st' m' he)
local macro "count_tail " h:ident : tactic =>
  `(tactic| repeat' first
    | with_reducible apply $h
    | (with_reducible refine obs_mono (by apply $h) ?_
       intro result bound
       simp only [list_append, list_cons, list_nil, loopWeight, RawStmt.declBool, RawStmt.setBool] at bound ⊢
       omega)
    | (with_reducible apply obs_pure
       simp only [list_append, list_cons, list_nil, loopWeight, RawStmt.declBool, RawStmt.setBool]
       omega)
    | (with_reducible apply obs_any; intro x)
    | split
    | extract_lets)
private theorem finish_weight [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) (bodyCall : LowerM (List RawStmt × List Abrupt))
    (n : Nat) (hb : Obs bodyCall (fun out => listWeight out.1 ≤ n)) :
    Obs (LowerKernel.loopFinish spec c init upd isDo bodyCall)
      (fun out => loopWeight out.1 ≤ listWeight init + listWeight upd + n + 34) := by
  unfold LowerKernel.loopFinish
  with_reducible apply obs_any
  intro outer
  with_reducible apply obs_any
  intro unused
  with_reducible apply obs_bind hb
  intro out hbody
  split
  simp only at hbody
  -- The generated continuations stay shared, as in `finish_count_bound` of `Measure`.
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ a b c d y, Obs (j2 a b c d y)
      (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 30) := by
    intro a b c d y
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ a b c y, Obs (j3 a b c y)
        (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 29) := by
      intro a b c y
      simp -zeta only [j3]
      with_reducible apply obs_any
      intro fl
      extract_lets retX j5 j4
      have h5 : ∀ a b y, Obs (j5 a b y)
          (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 27) := by
        intro a b y
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : loopWeight w = listWeight d + 20 := rfl
        have h7 : ∀ a y, Obs (j7 a y)
            (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 25) := by
          intro a y
          simp -zeta only [j7]
          with_reducible apply obs_any
          intro unused
          extract_lets j9 j8
          have h9 : ∀ y, Obs (j9 y)
              (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 23) := by
            intro y
            with_reducible apply obs_pure
            simp only [loopWeight, list_append, list_cons, list_nil, hw]
            omega
          clear_value j9
          have h8 : ∀ y, Obs (j8 y)
              (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 24) := by
            intro y
            simp -zeta only [j8]
            count_tail h9
          clear_value j8
          count_tail h8
        clear_value j7
        have h6 : ∀ a y, Obs (j6 a y)
            (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 26) := by
          intro a y
          simp -zeta only [j6]
          count_tail h7
        clear_value j6
        count_tail h6
      clear_value j5
      have h4 : ∀ a b y, Obs (j4 a b y)
          (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + 28) := by
        intro a b y
        simp -zeta only [j4]
        count_tail h5
      clear_value j4
      count_tail h4
    clear_value j3
    count_tail h3
  clear_value j2
  have h1 : ∀ a b c d y, Obs (j1 a b c d y)
      (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + listWeight upd + n + 31) := by
    intro a b c d y
    simp -zeta only [j1]
    count_tail h2
  clear_value j1
  have h0 : ∀ a b c d y, Obs (j0 a b c d y)
      (fun r => loopWeight r.1 ≤ listWeight a + listWeight d + listWeight upd + n + 32) := by
    intro a b c d y
    simp -zeta only [j0]
    count_tail h1
  clear_value j0
  simp only [before, iter]
  count_tail h0
private theorem obs_throw_bind {α β : Type} {err : String} {f : α → LowerM β}
    {Q : β → Prop} : Obs ((throw err : LowerM α) >>= f) Q := by
  intro fl sc st m a fl' st' m' h
  cases h
private theorem obs_outside {α : Type} {x : LowerM α} {Q : α → Prop}
    (h : Obs x Q) : Obs (LowerM.outside x) Q := by
  unfold LowerM.outside
  with_reducible apply obs_any
  intro fl
  with_reducible apply obs_any
  intro unused
  with_reducible apply obs_bind h
  intro a ha
  with_reducible apply obs_any
  intro unused
  exact obs_pure ha
/-- What a lowered loop may weigh, from the parts of the loop. -/
private def loopCost (s : RawStmt) : Nat :=
  2 * (listWeight (LowerKernel.loopParts s).2.2.1 + listWeight (LowerKernel.loopParts s).2.2.2.1 +
    listWeight (LowerKernel.loopBody s)) + 34 + if LowerKernel.loopGuard s then 6 else 0

private def cost (s : RawStmt) : Nat :=
  if s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop .. then loopCost s
  else 2 * loopWeight s - 1

private theorem cost_lt (s : RawStmt) : cost s + 1 ≤ 2 * loopWeight s := by
  have := loopWeight_pos s
  cases s <;> simp only [cost, loopCost, LowerKernel.loopGuard, LowerKernel.loopParts,
    LowerKernel.loopBody, loopWeight, list_nil, if_true, Bool.false_and, Bool.false_eq_true,
    if_false] at * <;> first | omega | (split <;> omega)

private theorem cost_source (s : RawStmt)
    (h : (s matches .whileLoop .. | .forLoop .. | .doWhile ..) = true) :
    cost s < loopWeight s := by
  cases s <;> simp only [Bool.false_eq_true] at h
  all_goals
    simp only [cost, loopCost, LowerKernel.loopParts, LowerKernel.loopBody, loopWeight, list_nil, if_true]
    split <;> omega

private theorem cost_rewrite (s : RawStmt) (h : LowerKernel.loopGuard s = true) :
    loopCost (LowerKernel.loopRewrite s) = loopCost s := by
  have stop : LowerKernel.loopGuard (LowerKernel.loopRewrite s) = false := by
    simp [LowerKernel.loopGuard, LowerKernel.loopRewrite, LowerKernel.loopParts, RawExpr.hasIncDec,
      RawExpr.any]
  unfold loopCost
  rw [h, stop]
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and, Bool.false_eq_true] at h
  simp only [LowerKernel.loopRewrite, LowerKernel.loopParts, LowerKernel.loopBody, list_cons, list_nil,
    loopWeight, if_true, Bool.false_eq_true, if_false]
  omega

private theorem weight_key [FreshNames] (n : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = n →
      Obs (lowerList none ss) (fun out => listWeight out.1 ≤ 2 * listWeight ss)) ∧
    (∀ s, LowerKernel.stmtMeasure s = n →
      Obs (lowerStmt none s) (fun out => loopWeight out.1 ≤ cost s)) ∧
    (∀ s, LowerKernel.loopMeasure s = n →
      Obs (lowerLoop none s) (fun out => loopWeight out.1 ≤ loopCost s)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ss hn
      subst n
      rw [LowerKernel.fixed.1]
      cases ss with
      | nil => exact obs_pure (Nat.zero_le _)
      | cons s ss =>
        have hs := (ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl
        have ht := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl
        have paid := cost_lt s
        simp only [LowerKernel.listStep]
        repeat' (first
          | (with_reducible apply obs_pure
             simp only [loopWeight, list_cons, list_nil] at *
             omega)
          | (with_reducible apply obs_bind hs; intro out h)
          | (with_reducible apply obs_bind ht; intro out h)
          | (with_reducible apply obs_any; intro x)
          | split)
    · intro s hn
      subst n
      have hloop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl
      have recL (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s) :
          Obs (lowerList none b) (fun out => listWeight out.1 ≤ 2 * listWeight b) :=
        (ih _ h).1 b rfl
      rw [LowerKernel.fixed.2.1]
      cases s <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
        bind_assoc, pure_bind, bind_pure]
      all_goals repeat' (first
        | contradiction
        | exact obs_mono hloop fun _ h => by simpa only [cost, if_true] using h
        | (with_reducible apply obs_pure
           simp only [cost, loopWeight, RawStmt.setBool, Bool.false_eq_true,
             if_false] at *
           omega)
        | with_reducible exact obs_throw
        | with_reducible exact obs_throw_bind
        | (with_reducible apply obs_bind (recL _ (by
             simp only [LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight]
             omega))
           intro out h)
        | with_reducible apply obs_outside
        | (with_reducible apply obs_any; intro x)
        | split)
    · intro s hn
      subst n
      have hb := (ih _ (LowerKernel.loop_body_lt s)).1 (LowerKernel.loopBody s) rfl
      have hp (h : LowerKernel.loopGuard s = true) :=
        (ih _ (LowerKernel.loop_rewrite_lt s h)).2.2 (LowerKernel.loopRewrite s) rfl
      rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
      unfold LowerKernel.factoredStep
      unfold LowerKernel.loopBody at hb
      by_cases hg : LowerKernel.loopGuard s = true
      · simp only [hg, if_true, bind_pure]
        exact cost_rewrite s hg ▸ hp hg
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]
        with_reducible apply obs_mono (finish_weight _ _ _ _ _ _ _ hb)
        intro out h
        have h : loopWeight out.1 ≤ listWeight (LowerKernel.loopParts s).2.2.1 +
          listWeight (LowerKernel.loopParts s).2.2.2.1 +
            2 * listWeight (LowerKernel.loopBody s) + 34 := h
        unfold loopCost
        omega

/-- Every statement a source loop lowers to is lighter than the loop. -/
theorem lowerLoops_lighter [FreshNames] (s : RawStmt)
    (loop : (s matches .whileLoop .. | .forLoop .. | .doWhile ..) = true)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (out : List RawStmt)
    (h : lowerLoops none [s] sc st m = .ok ((out, st'), m')) : listWeight out < loopWeight s := by
  have single : Obs (lowerList none [s]) (fun out => listWeight out.1 ≤ cost s) := by
    have hs := (weight_key (LowerKernel.stmtMeasure s)).2.1 s rfl
    rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep, lowerList.eq_def, pure_bind]
    repeat' (first
      | (with_reducible apply obs_pure
         simp only [list_cons, list_nil] at *
         omega)
      | contradiction
      | (with_reducible apply obs_bind hs; intro out h)
      | (with_reducible apply obs_any; intro x)
      | split)
  refine Nat.lt_of_le_of_lt ?_ (cost_source s loop)
  cases he : lowerList none [s] {} sc st m with
  | error err =>
    simp only [lowerLoops, StateT.run', Functor.map, StateT.map,
      bind, ReaderT.bind, StateT.bind, he, Except.bind] at h
    cases h
  | ok r =>
    rcases r with ⟨⟨⟨⟨program, abrupt⟩, fl⟩, st₁⟩, m₁⟩
    simp only [lowerLoops, StateT.run', Functor.map, StateT.map,
      bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, he, Except.bind] at h
    cases h
    exact single {} sc st m (program, abrupt) fl st₁ m₁ he

private def controlWeight : StmtControl → Nat
  | .leaf => 1
  | .block b | .unchecked b | .checked b => listWeight b + 1
  | .ite t e => listWeight t + listWeight e + 1
  | .tryCall ok err pnc other =>
    listWeight ok + listWeight err + listWeight pnc + listWeight other + 1
  | .loop b => listWeight b + 20
  | .whileLoop b | .doWhile b => 2 * listWeight b + 50
  | .forLoop i u b => 2 * (listWeight i + listWeight u + listWeight b) + 50

/-- The weight reads a statement's control only, which preprocessing keeps. -/
theorem loopWeight_control {s t : RawStmt} (h : s.control = t.control) :
    loopWeight s = loopWeight t := by
  have read (s : RawStmt) : controlWeight s.control = loopWeight s := by cases s <;> rfl
  rw [← read, ← read, h]

theorem mapExprs_control {f : RawExpr → Except String RawExpr} {s t : RawStmt}
    (h : s.mapExprsM f = .ok t) : t.control = s.control := by
  have e := RawStmt.mapExprsM_control f s
  rw [h] at e
  exact Except.ok.inj e

private theorem except_bind {β γ : Type} {x : Except String β} {f : β → Except String γ} {v : γ}
    (h : (x >>= f) = .ok v) : ∃ w, x = .ok w ∧ f w = .ok v := by
  cases x with
  | error => cases h
  | ok w => exact ⟨w, rfl, h⟩

/-- `bytesStmt_control` at any supply of fresh names. -/
theorem bytes_control [FreshNames] {C : Contract} {Γ : ECtx} {s t : RawStmt}
    (h : bytesStmt C Γ s = .ok t) : t.control = s.control := by
  unfold bytesStmt at h
  obtain ⟨mid, step, finish⟩ := except_bind h
  rw [← mapExprs_control step]
  split at finish
  all_goals
    repeat' (obtain ⟨_, _, finish⟩ := except_bind finish)
    cases finish
    rfl

/-- Wrapping arithmetic keeps the weight. -/
theorem uncheck_weight (n : Nat) : ∀ ss out, CalleeKernel.listWeight ss = n →
    uncheckStmts ss = .ok out → listWeight out = listWeight ss := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ss out hn run
    subst n
    cases ss with
    | nil => rw [uncheckStmts.eq_def] at run; cases run; rfl
    | cons s ss =>
      have part {b out} (small : CalleeKernel.listWeight b < CalleeKernel.listWeight (s :: ss))
          (h : uncheckStmts b = .ok out) : listWeight out = listWeight b := ih _ small b out rfl h
      rw [uncheckStmts.eq_def] at run
      cases s
      case' checked o b => cases o
      all_goals
        simp only [pure_bind] at run
        first
        | (cases run; done)
        | (repeat (obtain ⟨_, _, run⟩ := except_bind run)
           cases run
           repeat
             rename uncheckStmts _ = _ => h
             have := part (by simp only [CalleeKernel.listWeight, CalleeKernel.stmtWeight]; omega) h
             clear h
           try have := loopWeight_control (mapExprs_control ‹RawStmt.mapExprsM _ _ = _›)
           simp only [list_cons, loopWeight] at *
           omega)

end Solidity.ElabAgree.StmtDecreases
