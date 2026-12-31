import Solidity.Syntax.Elab.MeasureV2

/-! A statement weight that loop lowering lowers: a source loop counts its
parts twice, which pays for the flags and guards lowering puts around them. -/

namespace Solidity.ElabAgree.StmtDecreases

open Semantics

mutual
  /-- Source loops double the weight of their statement lists and add `50`.
  Lowered loops add `20` to their body weight. The listed leaves cost `k`, including
  assertions, reasoned requires and plain requires such as ABI decoder guards.
  Other leaves cost one. At `k = 1` this is the original loop weight. -/
  def leafWeight (k : Nat) : RawStmt → Nat
    | .block b | .unchecked b | .checked _ b => leafWeights k b + 1
    | .ite _ t e => leafWeights k t + leafWeights k e + 1
    | .tryCall _ _ _ _ ok err _ pnc other =>
      leafWeights k ok + leafWeights k err + leafWeights k pnc + leafWeights k other + 1
    | .loop _ _ b => leafWeights k b + 20
    | .whileLoop _ _ b | .doWhile _ b _ => 2 * leafWeights k b + 50
    | .forLoop _ i _ u b => 2 * (leafWeights k i + leafWeights k u + leafWeights k b) + 50
    | .require _ | .assert _ | .incDec .. | .declPush .. | .declStoragePush .. | .delete _ | .assignIncDec ..
    | .assignPush .. | .eval _ | .send .. | .call .. | .requireMsg .. | .requireReason .. | .revertReason _
    | .pushIncDec .. | .pushOpAssign .. => k
    | _ => 1
  def leafWeights (k : Nat) : List RawStmt → Nat
    | [] => 0
    | s :: ss => leafWeight k s + leafWeights k ss
end

variable {k : Nat}

private theorem list_nil : leafWeights k [] = 0 := rfl
private theorem list_cons (s : RawStmt) (ss : List RawStmt) :
    leafWeights k (s :: ss) = leafWeight k s + leafWeights k ss := rfl
private theorem list_append (xs ys : List RawStmt) :
    leafWeights k (xs ++ ys) = leafWeights k xs + leafWeights k ys := by
  induction xs with
  | nil => simp only [List.nil_append, leafWeights, Nat.zero_add]
  | cons s ss ih => simp only [List.cons_append, leafWeights, ih, Nat.add_assoc]

variable [NeZero k]

theorem leafWeight_pos (s : RawStmt) : 0 < leafWeight k s := by
  have := Nat.pos_of_ne_zero (NeZero.ne k)
  cases s <;> simp only [leafWeight] <;> omega

omit [NeZero k] in
theorem leafWeight_mem {s : RawStmt} {ss : List RawStmt} (h : s ∈ ss) :
    leafWeight k s ≤ leafWeights k ss := by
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
       simp only [list_append, list_cons, list_nil, leafWeight, RawStmt.declBool, RawStmt.setBool] at bound ⊢
       omega)
    | (with_reducible apply obs_pure
       simp only [list_append, list_cons, list_nil, leafWeight, RawStmt.declBool, RawStmt.setBool]
       omega)
    | (with_reducible apply obs_any; intro x)
    | split
    | extract_lets)
omit [NeZero k] in
private theorem finish_weight [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) (bodyCall : LowerM (List RawStmt × List Abrupt))
    (n : Nat) (hb : Obs bodyCall (fun out => leafWeights k out.1 ≤ n)) :
    Obs (LowerKernel.loopFinish spec c init upd isDo bodyCall)
      (fun out => leafWeight k out.1 ≤ leafWeights k init + leafWeights k upd + n + 34) := by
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
      (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 30) := by
    intro a b c d y
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ a b c y, Obs (j3 a b c y)
        (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 29) := by
      intro a b c y
      simp -zeta only [j3]
      with_reducible apply obs_any
      intro fl
      extract_lets retX j5 j4
      have h5 : ∀ a b y, Obs (j5 a b y)
          (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 27) := by
        intro a b y
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : leafWeight k w = leafWeights k d + 20 := rfl
        have h7 : ∀ a y, Obs (j7 a y)
            (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 25) := by
          intro a y
          simp -zeta only [j7]
          with_reducible apply obs_any
          intro unused
          extract_lets j9 j8
          have h9 : ∀ y, Obs (j9 y)
              (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 23) := by
            intro y
            with_reducible apply obs_pure
            simp only [leafWeight, list_append, list_cons, list_nil, hw]
            omega
          clear_value j9
          have h8 : ∀ y, Obs (j8 y)
              (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 24) := by
            intro y
            simp -zeta only [j8]
            count_tail h9
          clear_value j8
          count_tail h8
        clear_value j7
        have h6 : ∀ a y, Obs (j6 a y)
            (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 26) := by
          intro a y
          simp -zeta only [j6]
          count_tail h7
        clear_value j6
        count_tail h6
      clear_value j5
      have h4 : ∀ a b y, Obs (j4 a b y)
          (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + 28) := by
        intro a b y
        simp -zeta only [j4]
        count_tail h5
      clear_value j4
      count_tail h4
    clear_value j3
    count_tail h3
  clear_value j2
  have h1 : ∀ a b c d y, Obs (j1 a b c d y)
      (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + leafWeights k upd + n + 31) := by
    intro a b c d y
    simp -zeta only [j1]
    count_tail h2
  clear_value j1
  have h0 : ∀ a b c d y, Obs (j0 a b c d y)
      (fun r => leafWeight k r.1 ≤ leafWeights k a + leafWeights k d + leafWeights k upd + n + 32) := by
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
private def loopCost (k : Nat) (s : RawStmt) : Nat :=
  2 * (leafWeights k (LowerKernel.loopParts s).2.2.1 + leafWeights k (LowerKernel.loopParts s).2.2.2.1 +
    leafWeights k (LowerKernel.loopBody s)) + 34 + if LowerKernel.loopGuard s then 6 else 0

private def cost (k : Nat) (s : RawStmt) : Nat :=
  if s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop .. then loopCost k s
  else 2 * leafWeight k s - 1

private theorem cost_lt (s : RawStmt) : cost k s + 1 ≤ 2 * leafWeight k s := by
  have := leafWeight_pos (k := k) s
  cases s <;> simp only [cost, loopCost, LowerKernel.loopGuard, LowerKernel.loopParts,
    LowerKernel.loopBody, leafWeight, list_nil, if_true, Bool.false_and, Bool.false_eq_true,
    if_false] at * <;> first | omega | (split <;> omega)

omit [NeZero k] in
private theorem cost_source (s : RawStmt)
    (h : (s matches .whileLoop .. | .forLoop .. | .doWhile ..) = true) :
    cost k s < leafWeight k s := by
  cases s <;> simp only [Bool.false_eq_true] at h
  all_goals
    simp only [cost, loopCost, LowerKernel.loopParts, LowerKernel.loopBody, leafWeight, list_nil, if_true]
    split <;> omega

omit [NeZero k] in
private theorem cost_rewrite (s : RawStmt) (h : LowerKernel.loopGuard s = true) :
    loopCost k (LowerKernel.loopRewrite s) = loopCost k s := by
  have stop : LowerKernel.loopGuard (LowerKernel.loopRewrite s) = false := by
    simp [LowerKernel.loopGuard, LowerKernel.loopRewrite, LowerKernel.loopParts, RawExpr.hasIncDec,
      RawExpr.any]
  unfold loopCost
  rw [h, stop]
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and, Bool.false_eq_true] at h
  simp only [LowerKernel.loopRewrite, LowerKernel.loopParts, LowerKernel.loopBody, list_cons, list_nil,
    leafWeight, if_true, Bool.false_eq_true, if_false]
  omega

private theorem weight_key [FreshNames] (n : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = n →
      Obs (lowerList none ss) (fun out => leafWeights k out.1 ≤ 2 * leafWeights k ss)) ∧
    (∀ s, LowerKernel.stmtMeasure s = n →
      Obs (lowerStmt none s) (fun out => leafWeight k out.1 ≤ cost k s)) ∧
    (∀ s, LowerKernel.loopMeasure s = n →
      Obs (lowerLoop none s) (fun out => leafWeight k out.1 ≤ loopCost k s)) := by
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
        have paid := cost_lt (k := k) s
        simp only [LowerKernel.listStep]
        repeat' (first
          | (with_reducible apply obs_pure
             simp only [leafWeight, list_cons, list_nil] at *
             omega)
          | (with_reducible apply obs_bind hs; intro out h)
          | (with_reducible apply obs_bind ht; intro out h)
          | (with_reducible apply obs_any; intro x)
          | split)
    · intro s hn
      subst n
      have hloop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl
      have recL (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s) :
          Obs (lowerList none b) (fun out => leafWeights k out.1 ≤ 2 * leafWeights k b) :=
        (ih _ h).1 b rfl
      rw [LowerKernel.fixed.2.1]
      cases s <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
        bind_assoc, pure_bind, bind_pure]
      all_goals repeat' (first
        | contradiction
        | exact obs_mono hloop fun _ h => by simpa only [cost, if_true] using h
        | (with_reducible apply obs_pure
           simp only [cost, leafWeight, RawStmt.setBool, Bool.false_eq_true,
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
        have h : leafWeight k out.1 ≤ leafWeights k (LowerKernel.loopParts s).2.2.1 +
          leafWeights k (LowerKernel.loopParts s).2.2.2.1 +
            2 * leafWeights k (LowerKernel.loopBody s) + 34 := h
        unfold loopCost
        omega

/-- The entire output list weighs less than its source loop. -/
theorem lowerLoops_leaf_lighter [FreshNames] (s : RawStmt)
    (loop : (s matches .whileLoop .. | .forLoop .. | .doWhile ..) = true)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (out : List RawStmt)
    (h : lowerLoops none [s] sc st m = .ok ((out, st'), m')) : leafWeights k out < leafWeight k s := by
  have single : Obs (lowerList none [s]) (fun out => leafWeights k out.1 ≤ cost k s) := by
    have hs := (weight_key (k := k) (LowerKernel.stmtMeasure s)).2.1 s rfl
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

private def controlWeight (k : Nat) : StmtControl → Nat
  | .leaf => 1
  | .block b | .unchecked b | .checked b => leafWeights k b + 1
  | .ite t e => leafWeights k t + leafWeights k e + 1
  | .tryCall ok err pnc other =>
    leafWeights k ok + leafWeights k err + leafWeights k pnc + leafWeights k other + 1
  | .loop b => leafWeights k b + 20
  | .whileLoop b | .doWhile b => 2 * leafWeights k b + 50
  | .forLoop i u b => 2 * (leafWeights k i + leafWeights k u + leafWeights k b) + 50

omit [NeZero k] in
/-- Except at a leaf the weight reads a statement's control only, which preprocessing keeps. -/
theorem leafWeight_control {s t : RawStmt} (h : s.control = t.control) (inner : s.control ≠ .leaf) :
    leafWeight k s = leafWeight k t := by
  have read (s : RawStmt) (inner : s.control ≠ .leaf) : controlWeight k s.control = leafWeight k s := by
    cases s <;> first | rfl | exact absurd rfl inner
  rw [← read s inner, ← read t (h ▸ inner), h]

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

omit [NeZero k] in
/-- A pass over the expressions keeps the statement form, so every weight. -/
theorem leafWeight_mapExprs {f : RawExpr → Except String RawExpr} {s t : RawStmt}
    (h : s.mapExprsM f = .ok t) : leafWeight k t = leafWeight k s := by
  cases s
  all_goals
    simp only [RawStmt.mapExprsM] at h
    repeat (obtain ⟨_, _, h⟩ := except_bind h)
    cases h
    rfl

/-- Wrapping arithmetic does not increase the list weight. At `k = 1` it
preserves the weight exactly. -/
theorem uncheck_leafWeight (n : Nat) : ∀ ss out, CalleeKernel.listWeight ss = n →
    uncheckStmts ss = .ok out → leafWeights k out ≤ leafWeights k ss ∧ (k = 1 → leafWeights k out = leafWeights k ss) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ss out hn run
    subst n
    have pos := Nat.pos_of_ne_zero (NeZero.ne k)
    cases ss with
    | nil => rw [uncheckStmts.eq_def] at run; cases run; exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | cons s ss =>
      have part {b out} (small : CalleeKernel.listWeight b < CalleeKernel.listWeight (s :: ss))
          (h : uncheckStmts b = .ok out) :
          leafWeights k out ≤ leafWeights k b ∧ (k = 1 → leafWeights k out = leafWeights k b) := ih _ small b out rfl h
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
           try have := leafWeight_mapExprs (k := k) ‹RawStmt.mapExprsM _ _ = _›
           simp only [list_cons, leafWeight] at *
           omega)

/-- `leafWeight` with every such statement at one. -/
abbrev loopWeight : RawStmt → Nat := leafWeight 1

/-- `leafWeights` with every such statement at one. -/
abbrev listWeight : List RawStmt → Nat := leafWeights 1

theorem loopWeight_pos (s : RawStmt) : 0 < loopWeight s := leafWeight_pos s

theorem loopWeight_mem {s : RawStmt} {ss : List RawStmt} (h : s ∈ ss) :
    loopWeight s ≤ listWeight ss := leafWeight_mem h

/-- At `k = 1`, the entire output list weighs less than its source loop. -/
theorem lowerLoops_lighter [FreshNames] (s : RawStmt)
    (loop : (s matches .whileLoop .. | .forLoop .. | .doWhile ..) = true)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (out : List RawStmt)
    (h : lowerLoops none [s] sc st m = .ok ((out, st'), m')) : listWeight out < loopWeight s :=
  lowerLoops_leaf_lighter s loop sc st st' m m' out h

/-- The weight reads a statement's control only, which preprocessing keeps. -/
theorem loopWeight_control {s t : RawStmt} (h : s.control = t.control) :
    loopWeight s = loopWeight t := by
  have read (s : RawStmt) : controlWeight 1 s.control = loopWeight s := by cases s <;> rfl
  rw [← read, ← read, h]

/-- Wrapping arithmetic keeps the weight. -/
theorem uncheck_weight (n : Nat) : ∀ ss out, CalleeKernel.listWeight ss = n →
    uncheckStmts ss = .ok out → listWeight out = listWeight ss :=
  fun ss out size run => (uncheck_leafWeight n ss out size run).2 rfl

end Solidity.ElabAgree.StmtDecreases
