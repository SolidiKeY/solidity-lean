import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Statement
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Unchecked
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.SourceLoop

/-! `layered` at a source loop: lowering drops the loop's own count and raises no other count of codec
calls, powers or loops (`lowered_deep`), so every statement it writes is below the loop
(`layered_loop`), though the nesting and the weight may rise. With it `layered` meets `StmtBoundsV2`
(`layered_stmtBounds`). `RankClosed.LoopCodings.lowers_peak` does not give this: its
maximum `peak` counts neither the source loops around an expression nor the call of a statement `f(a);`.
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree StmtDecreases

variable {C : Contract}

/-- `depth` of a block. -/
def deeps [Ranks] (sc : ElabScope) : List RawStmt → Nat := mosts Ranks.loop fun s => codecs (reads sc s)

theorem codecs_append [Ranks] (xs ys : List RawExpr) : codecs (xs ++ ys) = max (codecs xs) (codecs ys) := by
  induction xs with
  | nil => simp [codecs_eqs]
  | cons x xs ih => simp only [List.cons_append, codecs_eqs, ih, Nat.max_assoc]
theorem deeps_nil [Ranks] (sc : ElabScope) : deeps sc [] = 0 := rfl
theorem deeps_cons [Ranks] (sc : ElabScope) (s : RawStmt) (ss : List RawStmt) :
    deeps sc (s :: ss) = max (depth sc s) (deeps sc ss) := rfl
theorem deeps_append [Ranks] (sc : ElabScope) (xs ys : List RawStmt) :
    deeps sc (xs ++ ys) = max (deeps sc xs) (deeps sc ys) := by
  induction xs with
  | nil => simp [deeps_nil]
  | cons x xs ih => simp only [List.cons_append, deeps_cons, ih, Nat.max_assoc]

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

/-- The guards lowering writes count nothing. -/
private theorem andAll_deep [Ranks] (gs : List RawExpr) (e : RawExpr) :
    codec (RawExpr.andAll gs e) ≤ max (codecs gs) (codec e) := by
  induction gs with
  | nil => exact Nat.le_max_right ..
  | cons g gs ih =>
    have : codec (RawExpr.andAll (g :: gs) e) = 0 + max (codec g) (codec (RawExpr.andAll gs e)) := rfl
    simp only [this, codecs_eqs]; omega

private theorem flags_deep [Ranks] [FreshNames] (ks : List Abrupt) :
    Obs (ks.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k))))
      (fun gs => ∀ g ∈ gs, codec g = 0) := by
  induction ks with
  | nil => exact obs_pure (by simp)
  | cons k ks ih =>
    rw [List.mapM_cons]
    refine obs_bind (P := fun g => codec g = 0) (obs_any fun _ => obs_pure rfl) fun g hg => ?_
    exact obs_bind ih fun gs hs => obs_pure (by simpa using ⟨hg, hs⟩)

private theorem notAny_deep [Ranks] [FreshNames] (ks : List Abrupt) (c : Option RawExpr) :
    Obs (notAny ks c) (fun e => codec e ≤ codecs c.toList) := by
  unfold notAny
  refine obs_bind (flags_deep ks) fun gs hs => ?_
  have none_of (gs : List RawExpr) (h : ∀ g ∈ gs, codec g = 0) : codecs gs ≤ 0 :=
    codecs_le.mpr fun g hg => Nat.le_of_eq (h g hg)
  split
  · have := none_of gs hs
    have := andAll_deep gs ‹RawExpr›
    refine obs_pure ?_
    simp only [Option.toList, codecs_eqs]; omega
  · rename_i g rest eq
    have back : ∀ x ∈ g :: rest, codec x = 0 := fun x hx => hs x (List.mem_reverse.mp (eq ▸ hx))
    have := none_of rest.reverse fun x hx => back x (.tail _ (List.mem_reverse.mp hx))
    have := andAll_deep rest.reverse g
    have := back g (.head _)
    refine obs_pure ?_
    simp only [Option.toList, codecs_eqs]; omega
  · exact obs_pure (Nat.zero_le _)

private theorem notAny_some [Ranks] [FreshNames] {ks : List Abrupt} {c : RawExpr} {B : Nat} (hc : codec c ≤ B) :
    Obs (notAny ks (some c)) (fun e => codec e ≤ B) :=
  obs_mono (notAny_deep ks _) fun _ h => Nat.le_trans h (by simpa only [Option.toList, codecs_eqs, Nat.max_zero] using hc)

private theorem notAny_none [Ranks] [FreshNames] (ks : List Abrupt) : Obs (notAny ks) (fun e => codec e ≤ 0) :=
  notAny_deep ks _

private theorem heads_deep [Ranks] (heads : List String) :
    codecs (heads.map fun f => RawExpr.binop .or (.name f) (.unop .not (.name f))) = 0 := by
  induction heads with
  | nil => rfl
  | cons f fs ih => simp only [List.map_cons, codecs_eqs, codec_eqs, opRank, ih]; rfl

section
variable [Ranks] {sc : ElabScope} (c : RawExpr) (x : String) (v : Bool) (xs ys : List RawStmt)
private theorem depth_ite : depth sc (.ite c xs ys) = max (codec c) (max (deeps sc xs) (deeps sc ys)) := by
  simp only [depth, most, reads, RawStmt.exprs, codecs_eqs, Nat.max_zero]; rfl
private theorem depth_block : depth sc (.block xs) = deeps sc xs := by
  simp only [depth, most, reads, RawStmt.exprs, codecs_eqs, Nat.zero_max]; rfl
private theorem depth_unchecked : depth sc (.unchecked xs) = deeps sc xs := by
  simp only [depth, most, reads, RawStmt.exprs, codecs_eqs, Nat.zero_max]; rfl
private theorem depth_checked (o : OFMode) : depth sc (.checked o xs) = deeps sc xs := by
  simp only [depth, most, reads, RawStmt.exprs, codecs_eqs, Nat.zero_max]; rfl
private theorem depth_loop (a : RawLoopSpec) :
    depth sc (.loop a c xs) = max (codecs a.exprs) (max (codec c) (deeps sc xs)) := by
  simp only [depth, most, reads, RawStmt.exprs, codecs_append, codecs_eqs, Nat.max_zero, Nat.max_assoc]; rfl
private theorem depth_while (a : RawLoopSpec) :
    depth sc (.whileLoop a c xs) = Ranks.loop + max (codecs (a.exprs ++ [c])) (deeps sc xs) := rfl
private theorem depth_doWhile (a : RawLoopSpec) :
    depth sc (.doWhile a xs c) = Ranks.loop + max (codecs (a.exprs ++ [c])) (deeps sc xs) := rfl
private theorem depth_for (a : RawLoopSpec) (d : Option RawExpr) (zs : List RawStmt) :
    depth sc (.forLoop a xs d ys zs) = Ranks.loop + max (codecs (a.exprs ++ d.toList))
      (max (deeps sc xs) (max (deeps sc zs) (deeps sc ys))) := rfl
private theorem depth_decl : depth sc (.declBool x v) = 0 := rfl
private theorem depth_set : depth sc (.setBool x v) = 0 := rfl
private theorem depth_ret : depth sc (.ret none) = 0 := rfl
private theorem depth_tryCall (r : RawExpr) (g) (as : List RawExpr) (rets code) (us vs : List RawStmt) :
    depth sc (.tryCall r g as rets xs ys code us vs) = max (max (codec r) (codecs as))
      (max (deeps sc xs) (max (deeps sc ys) (max (deeps sc us) (deeps sc vs)))) := by
  simp only [depth, most, reads, RawStmt.exprs, codecs_eqs]; rfl
end

local macro "deep_side" : tactic => `(tactic|
  (try simp only [deeps_append, deeps_cons, deeps_nil, depth_ite, depth_block, depth_decl, depth_set,
     depth_ret, codec_eqs, opRank, Nat.max_le, Nat.zero_add, Nat.zero_le, true_and, and_true]
   repeat' apply And.intro
   all_goals with_reducible first | assumption | exact Nat.le_trans (by assumption) (Nat.zero_le _)))

local macro "count_tail " h:ident : tactic =>
  `(tactic| repeat' first
    | (with_reducible apply $h <;> deep_side)
    | (with_reducible apply obs_pure; deep_side)
    | (with_reducible refine obs_bind (notAny_some (by with_reducible assumption)) ?_; intro x hx)
    | (with_reducible refine obs_bind (notAny_none _) ?_; intro x hx)
    | (with_reducible apply obs_any; intro x)
    | split
    | extract_lets)
private theorem finish_deep [Ranks] [FreshNames] (sc : ElabScope) (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) (bodyCall : LowerM (List RawStmt × List Abrupt))
    (B : Nat) (hb : Obs bodyCall (fun out => deeps sc out.1 ≤ B))
    (hs : codecs spec.exprs ≤ B) (hc : codec c ≤ B) (hi : deeps sc init ≤ B) (hu : deeps sc upd ≤ B) :
    Obs (LowerKernel.loopFinish spec c init upd isDo bodyCall)
      (fun out => depth sc out.1 ≤ B) := by
  unfold LowerKernel.loopFinish
  with_reducible apply obs_any
  intro outer
  with_reducible apply obs_any
  intro unused
  with_reducible apply obs_bind hb
  intro out hbody
  split
  rename_i body' _
  simp only at hbody
  -- The generated continuations stay shared, as in `finish_count_bound` of `Measure`.
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ a b c d y, codec b ≤ B → deeps sc a ≤ B → deeps sc d ≤ B → Obs (j2 a b c d y)
      (fun r => depth sc r.1 ≤ B) := by
    intro a b c d y hb ha hd
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ a b c y, codec b ≤ B → deeps sc a ≤ B → Obs (j3 a b c y)
        (fun r => depth sc r.1 ≤ B) := by
      intro a b c y hb ha
      simp -zeta only [j3]
      with_reducible apply obs_any
      intro fl
      extract_lets retX j5 j4
      have h5 : ∀ a e y, deeps sc a ≤ B → Obs (j5 a e y)
          (fun r => depth sc r.1 ≤ B) := by
        intro a e y ha
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hs' : codecs spec'.exprs ≤ B := by
          refine Nat.le_trans ?_ hs
          simp only [spec']
          split
          · exact Nat.le_refl _
          · simp only [RawLoopSpec.exprs, codecs_append, heads_deep]; omega
        have hw : depth sc w ≤ B := by simp only [w, depth_loop, Nat.max_le]; exact ⟨hs', hb, hd⟩
        clear_value w spec'
        have h7 : ∀ a y, deeps sc a ≤ B → Obs (j7 a y)
            (fun r => depth sc r.1 ≤ B) := by
          intro a y ha
          simp -zeta only [j7]
          with_reducible apply obs_any
          intro unused
          extract_lets j9 j8
          have h9 : ∀ y, Obs (j9 y)
              (fun r => depth sc r.1 ≤ B) := by
            intro y
            with_reducible apply obs_pure
            deep_side
          clear_value j9
          have h8 : ∀ y, Obs (j8 y)
              (fun r => depth sc r.1 ≤ B) := by
            intro y
            simp -zeta only [j8]
            count_tail h9
          clear_value j8
          count_tail h8
        clear_value j7
        have h6 : ∀ a y, deeps sc a ≤ B → Obs (j6 a y)
            (fun r => depth sc r.1 ≤ B) := by
          intro a y ha
          simp -zeta only [j6]
          count_tail h7
        clear_value j6
        count_tail h6
      clear_value j5
      have h4 : ∀ a e y, deeps sc a ≤ B → Obs (j4 a e y)
          (fun r => depth sc r.1 ≤ B) := by
        intro a e y ha
        simp -zeta only [j4]
        count_tail h5
      clear_value j4
      count_tail h4
    clear_value j3
    split
    · exact obs_any fun _ => h3 _ _ _ _ hb ha
    · with_reducible refine obs_bind (P := fun e => codec e ≤ B) (notAny_some hb) ?_
      intro x hx
      with_reducible apply obs_any
      intro y
      exact h3 a x c y hx ha
  clear_value j2
  have h1 : ∀ a b c d y, codec b ≤ B → deeps sc a ≤ B → deeps sc d ≤ B → Obs (j1 a b c d y)
      (fun r => depth sc r.1 ≤ B) := by
    intro a b c d y hb ha hd
    simp -zeta only [j1]
    have hd : deeps sc (d ++ body') ≤ B := by deep_side
    split
    · exact obs_any fun _ => h2 _ _ _ _ _ hb ha hd
    split
    · exact obs_any fun _ => h2 _ _ _ _ _ hb ha (by deep_side)
    · with_reducible refine obs_bind (notAny_none _) ?_
      intro x hx
      with_reducible apply obs_any
      intro y
      exact h2 _ _ _ _ _ hb ha (by deep_side)
  clear_value j1
  have h0 : ∀ a b c d y, codec b ≤ B → deeps sc a ≤ B → deeps sc d ≤ B → Obs (j0 a b c d y)
      (fun r => depth sc r.1 ≤ B) := by
    intro a b c d y hb ha hd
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
/-- `depth` of a loop, without the count of the loop itself. -/
private def inner [Ranks] (sc : ElabScope) (s : RawStmt) : Nat :=
  max (codecs (LowerKernel.loopParts s).1.exprs) (max (codec (LowerKernel.loopParts s).2.1)
    (max (deeps sc (LowerKernel.loopParts s).2.2.1) (max (deeps sc (LowerKernel.loopParts s).2.2.2.1)
      (deeps sc (LowerKernel.loopBody s)))))

private theorem inner_loop [Ranks] {sc : ElabScope} {s : RawStmt}
    (loop : (s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) = true) :
    (if sourceLoop s then Ranks.loop else 0) + inner sc s ≤ depth sc s := by
  cases s <;> simp only [Bool.false_eq_true] at loop
  all_goals
    simp only [inner, LowerKernel.loopParts, LowerKernel.loopBody, sourceLoop, depth_while, depth_doWhile, depth_for,
      depth_loop, codecs_append, codecs_eqs, deeps_nil, Bool.false_eq_true, if_false, if_true]
  case forLoop a i c u b =>
    cases c <;> simp only [Option.getD, Option.toList, codecs_eqs, codec_eqs] <;> omega
  all_goals omega

private theorem inner_rewrite [Ranks] {sc : ElabScope} {s : RawStmt} (h : LowerKernel.loopGuard s = true) :
    inner sc (LowerKernel.loopRewrite s) ≤ inner sc s := by
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and, Bool.false_eq_true] at h
  have jump : depth sc .brk = 0 := rfl
  simp only [inner, LowerKernel.loopRewrite, LowerKernel.loopParts, LowerKernel.loopBody, deeps_cons, deeps_nil,
    depth_ite, depth_block, codec_eqs, jump]
  omega

private theorem depth_key [Ranks] [FreshNames] (sc : ElabScope) (n : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = n →
      Obs (lowerList none ss) (fun out => deeps sc out.1 ≤ deeps sc ss)) ∧
    (∀ s, LowerKernel.stmtMeasure s = n → Obs (lowerStmt none s)
      (fun out => (if sourceLoop s then Ranks.loop else 0) + depth sc out.1 ≤ depth sc s)) ∧
    (∀ s, LowerKernel.loopMeasure s = n →
      Obs (lowerLoop none s) (fun out => depth sc out.1 ≤ inner sc s)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ss hn
      subst n
      rw [LowerKernel.fixed.1]
      cases ss with
      | nil => exact obs_pure (Nat.le_refl _)
      | cons s ss =>
        have hs := (ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl
        have ht := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl
        simp only [LowerKernel.listStep]
        repeat' (first
          | (with_reducible apply obs_pure
             simp only [deeps_cons, deeps_nil, depth_ite] at *
             omega)
          | (with_reducible apply obs_bind hs; intro out h)
          | (with_reducible apply obs_bind ht; intro out h)
          | (with_reducible refine obs_bind (notAny_none _) ?_; intro x hx)
          | (with_reducible apply obs_any; intro x)
          | split)
    · intro s hn
      subst n
      have hloop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl
      have recL (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s) :
          Obs (lowerList none b) (fun out => deeps sc out.1 ≤ deeps sc b) :=
        (ih _ h).1 b rfl
      rw [LowerKernel.fixed.2.1]
      cases s <;> simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside,
        bind_assoc, pure_bind, bind_pure]
      all_goals repeat' (first
        | contradiction
        | exact obs_mono hloop fun _ h => Nat.le_trans (Nat.add_le_add_left h _) (inner_loop rfl)
        | (with_reducible apply obs_pure
           simp only [sourceLoop, depth_block, depth_unchecked, depth_checked, depth_ite, depth_tryCall,
             depth_set, Bool.false_eq_true, if_false, Nat.zero_add, Nat.zero_le, Nat.le_refl] at * <;> omega)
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
      by_cases hg : LowerKernel.loopGuard s = true
      · simp only [hg, if_true, bind_pure]
        exact obs_mono (hp hg) fun _ h => Nat.le_trans h (inner_rewrite hg)
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]
        have all : inner sc s ≤ inner sc s := Nat.le_refl _
        conv at all => lhs; unfold inner
        simp only [Nat.max_le] at all
        exact finish_deep _ _ _ _ _ _ _ _ (obs_mono hb fun _ h => Nat.le_trans h all.2.2.2.2)
          all.1 all.2.1 all.2.2.1 all.2.2.2.1

/-- What a source loop is lowered to nests no counted call or operator deeper than the loop, whose own
count is gone. -/
theorem lowered_deep [Ranks] [FreshNames] {sc sc' : ElabScope} {s : RawStmt} {out : List RawStmt}
    (loop : sourceLoop s = true) (h : Lowers sc' s out) : Ranks.loop + deeps sc out ≤ depth sc s := by
  obtain ⟨st, m, st', m', h⟩ := h
  have single : Obs (lowerList none [s]) (fun out => Ranks.loop + deeps sc out.1 ≤ depth sc s) := by
    have hs := (depth_key sc (LowerKernel.stmtMeasure s)).2.1 s rfl
    rw [loop, if_pos rfl] at hs
    rw [LowerKernel.fixed.1]
    simp only [LowerKernel.listStep, lowerList.eq_def, pure_bind]
    repeat' (first
      | (with_reducible apply obs_pure
         simp only [deeps_cons, deeps_nil] at *
         omega)
      | contradiction
      | (with_reducible apply obs_bind hs; intro out h)
      | (with_reducible apply obs_any; intro x)
      | split)
  cases he : lowerList none [s] {} sc' st m with
  | error err =>
    simp only [lowerLoops, StateT.run', Functor.map, StateT.map,
      bind, ReaderT.bind, StateT.bind, he, Except.bind] at h
    cases h
  | ok r =>
    rcases r with ⟨⟨⟨⟨program, abrupt⟩, fl⟩, st₁⟩, m₁⟩
    simp only [lowerLoops, StateT.run', Functor.map, StateT.map,
      bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, he, Except.bind] at h
    cases h
    exact single {} sc' st m (program, abrupt) fl st₁ m₁ he

/-- The passes before a loop is lowered nest nothing deeper: they rewrite its own expressions and keep
its blocks. -/
private theorem passes_deep [Ranks] [FreshNames] {sc : ElabScope} {Γ : ECtx} {s s' : RawStmt}
    (loop : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') :
    sourceLoop s' = true ∧ depth sc s' ≤ depth sc s := by
  have own := loopPrepared_origin prep
  obtain ⟨s₁, s₂, order, fn, bytes⟩ := prep
  have same : s'.control = s.control :=
    (bytes_control bytes).trans ((mapExprs_control fn).trans (mapExprs_control order))
  have own : codecs s'.exprs ≤ codecs s.exprs := codecs_le.mpr fun y hy =>
    have ⟨x, hx, pass⟩ := own y hy
    Nat.le_trans (pass ‹Ranks›).codecs_le (codecs_le.mp (Nat.le_refl _) x hx)
  cases s <;> simp only [sourceLoop, Bool.false_eq_true] at loop
  all_goals
    cases s' <;> cases same
    refine ⟨rfl, ?_⟩
    simp only [RawStmt.exprs] at own
    simp only [depth_while, depth_doWhile, depth_for]
    omega

/-- **The field `loop`**: the loops around a statement drop, whatever the nesting and the weight do. -/
theorem layered_loop [FreshNames] (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope) (ss : List RawStmt)
    (loop : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ t ∈ ss,
      WellFoundedRelation.rel (layered C (.stmt t) sc) (layered C (.stmt s) sc) := by
  intro t ht
  have fall (r : Ranks) : r.loop + @depth r sc t ≤ @depth r sc s :=
    have ⟨loop', le⟩ := @passes_deep C r _ _ _ _ _ loop prep
    Nat.le_trans (Nat.add_le_add_left (mosts_mem ht) _) (Nat.le_trans (@lowered_deep r _ _ _ _ _ loop' low) le)
  have a : 0 + @depth codecRanks sc t ≤ @depth codecRanks sc s := fall codecRanks
  have b : 1 + @depth powerRanks sc t ≤ @depth powerRanks sc s := fall powerRanks
  rcases Nat.lt_or_eq_of_le a with a | a
  · exact .left _ _ (show @depth codecRanks sc t < @depth codecRanks sc s by omega)
  · simp only [layered, show @depth codecRanks sc t = @depth codecRanks sc s by omega]
    exact .right _ (.left _ _ (show @depth powerRanks sc t < @depth powerRanks sc s by omega))

/-- **`StmtBoundsV2` at `layered`**, every field in full, for every contract. The family theorems of
`StmtDecreases.V2` take it. The premises `quiet` and that the reason is a literal are not needed. -/
theorem layered_stmtBounds [FreshNames] (C : Contract) : StmtBoundsV2 C (layered C) where
  block ss _ t ht := layered_nested C (b := ss) rfl (.head _) ht
  branch _ t e _ s hs := hs.elim (layered_nested C (b := t) rfl (.head _))
    (layered_nested C (b := e) rfl (.tail _ (.head _)))
  body _ _ ss _ t ht := layered_nested C (b := ss) rfl (.head _) ht
  clause _ _ _ _ _ _ _ prep e he _ := layered_clause prep e he
  unchecked ss body sc run := layered_unchecked ss body sc run
  checked _ ss _ _ t ht := layered_nested C (b := ss) rfl (.head _) ht
  own s _ _ _ plain prep e he _ := layered_own (by cases s <;> first | rfl | cases plain) prep e he
  message c m sc := layered_message C c m sc
  reason _ _ _ _ _ _ prep _ := layered_reason prep
  loop s s' Γ sc ss source prep low := layered_loop s s' Γ sc ss source prep low
end Solidity.ElabKnotLaws.RankPotential
