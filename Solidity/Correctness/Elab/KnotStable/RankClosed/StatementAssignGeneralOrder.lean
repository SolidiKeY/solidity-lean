import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Encodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-!
# Declaration initialization and assignment in a well-founded order

`declInit` and `assign` prove the selected decrease at every entry given
`WithinV2` and the comparisons for the prepared expressions and any remaining
call. The comparisons at the reserved rank are supplied by the caller.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementAssignGeneralOrder

open Semantics ElabV2 ElabAgree StmtTraceExistence ElabControlProof
open ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.HoistBuiltinDecreases (OutputsWithin)
open ElabAgree.HoistBuiltinDecreases.Encodings (outputs_obs)
open AnyHoistV2 (WithinV2 low_hoistsV2)

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}

/-- A call at prepared arguments is what is left of it. -/
private theorem args_left {k : DecodeKnot C} (out : OutputsWithin R k) (f : String) (args : List RawExpr) :
    Obs ((callBodyRec C k).hoistCallArgs f args) fun v =>
      Left R (.call f args) (.call f v.2) := fun _ _ _ _ _ _ run =>
  .inr (.inr ⟨f, args, _, rfl, rfl, HoistCallTailDecreases.prepared_of_outputs (outputs_obs out) _ f args _ _ _ _ _ _ run,
    prepared_count _ _ f args _ _ _ _ _ _ run⟩)

/-- The ordinary hoist meets `Left`: a successful settled result has no
outermost call, and an unsettled result satisfies `R`. -/
private theorem hoist_left {k : DecodeKnot C} (out : OutputsWithin R k) (e : RawExpr) :
    Obs ((callBodyRec C k).hoist e) fun v => Left R e v.2 := by
  cases form : settled e with
  | true => exact fun _ _ _ _ _ _ run => .inr (.inl (hoist_settled _ e form _ _ _ _ _ _ run))
  | false => exact fun _ _ _ _ _ _ run => .inl ⟨form, outputs_obs out _ _ _ _ _ _ _ run⟩

-- When top hoisting leaves no operation at the top, it uses ordinary hoisting.
private theorem top_left {k : DecodeKnot C} (out : OutputsWithin R k) (e : RawExpr) :
    Obs (hoistTopWith C (callBodyRec C k).hoist e) fun v => Left R e v.2 := by
  cases form : settled e with
  | true =>
    intro sc st memo v st' memo' run
    exact .inr (.inl (top_settled k e form sc st memo v st' memo' run))
  | false =>
    have fold : e.foldConst = .ok e := by cases e <;> cases form <;> rfl
    unfold hoistTopWith
    refine obs_bind (P := (· = e)) (obs_lift fun _ success => ?_) ?_
    · rw [fold] at success
      cases success
      rfl
    · intro e' same
      subst e'
      cases e <;> cases form <;> exact hoist_left out _

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

private abbrev BelowRank (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope) (i : Call) : Prop :=
  WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)

-- A certificate at the measured knot with the current statement as its bound.
private abbrev AtRank {β : Type} (p : Call → ElabScope → α) (s : RawStmt)
    (F : DecodeKnot C → ElabM β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) F sc st memo

omit [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := α))] in
private theorem liftCallBelow {s : RawStmt} {sc f as}
    (h : CallBelow C sc f as (BelowRank p s sc)) :
    CallBelow C sc f as fun i => ∀ st memo, Under C p s sc ⟨i, sc, st, memo⟩ where
  result res w _ _ := Prod.Lex.right _ (h.result res w)
  capture c rest callee T y e t he ht _ _ := Prod.Lex.right _ (h.capture c rest callee T y e t he ht)
  tree c rest callee tag dst fail ys cands ht len bound declared one _ _ :=
    Prod.Lex.right _ (h.tree c rest callee tag dst fail ys cands ht len bound declared one)

private theorem low_top (out : WithinV2 C R p) {s : RawStmt} {sc : ElabScope} {e : RawExpr}
    (low : ∀ i, Requests C R e i → BelowRank p s sc i) :
    TopHoists (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) sc e :=
  top_hoists fun _ fold => ⟨low_hoistsV2 out fun i r => low i (fold_requests fold r),
    fun _ m => low_hoistsV2 out fun i r => low i (fold_requests fold (.operand m r))⟩

-- The same argument preparation feeds either a declaration or an assignment.
private theorem keep_call (out : WithinV2 C R p) {s : RawStmt} {sc : ElabScope}
    (f : String) (args : List RawExpr) (low : ∀ i, ArgReaches C R args i → BelowRank p s sc i)
    (wrap : RawExpr → RawStmt) (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P v st memo, Left R (.call f args) v →
      AtRank p s
        (fun K => G K (P, wrap v)) sc st memo) :
    AtRank p s
      (fun K => (callBodyRec C K).hoistCallArgs f args >>= fun u => G K (u.1, wrap (.call f u.2))) sc st memo := by
  have operands (a) (ha : a ∈ args) (st memo) :
      HoistSlice.Covered C (knotWith (ElabV3.weightedRank C p) C)
        (fun K => (callBodyRec C K).hoist a) sc st memo (Under C p s sc) :=
    (HoistCallTailDecreases.hoist_covered (outputs_obs out) a sc st memo).mono
      (fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by
        cases same
        exact ReceiverPushDecreasesV2.underV2_request request (low i (.inl ⟨a, ha, request⟩)))
  obtain ⟨sites, trace, all⟩ :=
    HoistCallTailDecreases.arguments_covered (fun K => (callBodyRec C K).hoist) f args st memo
      operands (fun T y x _ _ => Prod.Lex.right _ (low _ (.inr ⟨T, y, x, rfl⟩)))
  refine Below.bind ⟨sites, .ofV1 trace, all⟩ fun args' next nextMemo run => ?_
  exact tail args'.1 (.call f args'.2) next nextMemo (args_left out f args _ _ _ _ _ _ run)

/-- `T x = r;` at the stated bounds for any initializer. The value path
may request a remaining outer call's result at the statement's reader. -/
theorem declInit (out : WithinV2 C R p) (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (low : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) → ∀ i, Reaches C R r' i →
      WellFoundedRelation.rel (p i sc) (p (.stmt (.decl T x (some r))) sc))
    (called : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) → ∀ f as, Left R r' (.call f as) →
      ∀ res w, WellFoundedRelation.rel (p (.callRet f as res w false false true false) sc)
        (p (.stmt (.decl T x (some r))) sc)) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.decl T x (some r)) sc st memo := by
  have hoists {r'} (request : ∀ i, Reaches C R r' i → BelowRank p (.decl T x (some r)) sc i)
      (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
      (tail : ∀ P v st memo, Left R r' v → AtRank p (.decl T x (some r)) (fun K => G K (P, .decl T x (some v))) sc st memo) :
      AtRank p (.decl T x (some r))
        (fun K => (callBodyRec C K).hoistStmt (.decl T x (some r')) >>= G K) sc st memo := by
    cases h : isCall r' with
    | false =>
      simp only [declValue_shape _ _ _ h, bind_assoc, pure_bind]
      have top := low_top out (fun i hi => request i (.inl hi))
      refine .bind (top st memo) fun result next nextMemo run => ?_
      exact tail result.1 result.2 next nextMemo (top_left out _ _ _ _ _ _ _ run)
    | true =>
      cases r' <;> cases h
      rename_i f args
      simp only [StmtConditional.statementPrepare_eq, hoistStmtWith, bind_assoc]
      refine .bind (.const _ _ _ _) fun _ next nextMemo _ => ?_
      refine choose_bind (fun _ => ?_) (fun _ => ?_) <;> simp only [bind_assoc, pure_bind]
      · have hoist := low_hoistsV2 out (fun i hi => request i (.inl hi))
        refine .bind (hoist next nextMemo) fun result st' memo' run => ?_
        exact tail result.1 result.2 st' memo' (.inl ⟨rfl, outputs_obs out _ _ _ _ _ _ _ run⟩)
      · exact keep_call out f args (fun i hi => request i (.inr ⟨f, args, rfl, hi⟩))
          (fun v => .decl T x (some v)) G next nextMemo tail
  change AtRank p (.decl T x (some r))
    (fun K => knotF C K (.stmt (.decl T x (some r)))) sc st memo
  own_preprocess
  all_goals
    try (recorded_pass fact; obtain ⟨_, eq⟩ := bytes_declValue fact; cases eq)
    repeat' first
      | own_stage
      | (apply Below.ite <;> intro branch <;> try contradiction)
  all_goals
    refine hoists (low _ _ own_recorded) _ _ _ fun _ _ _ _ left => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (decl_final _ _ _ _ _ _ ?_) (fun _ _ _ _ => .const _ _ _ _)
    intro f as eq res w next nextMemo
    exact Prod.Lex.right _ (called _ _ own_recorded f as (eq ▸ left) res w)

/-- Hoisting `l = r;` for every `r`. -/
private theorem assign_prepare (out : WithinV2 C R p) {s : RawStmt} (l r : RawExpr) {sc}
    (left : ∀ i, Requests C R l i → BelowRank p s sc i)
    (low : ∀ i, Reaches C R r i → BelowRank p s sc i)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P l' r' st memo, Left R r r' → AtRank p s
      (fun K => G K (P, .assign l' r')) sc st memo)
    (step : ∀ P op e st memo, AtRank p s
      (fun K => G K (P, .assignIncDec l op e)) sc st memo) :
    AtRank p s
      (fun K => (callBodyRec C K).hoistStmt (.assign l r) >>= G K) sc st memo := by
  have hl := low_hoistsV2 out left
  have own : ∀ i, Requests C R r i → BelowRank p s sc i := fun i request => low i (.inl request)
  have hr := low_hoistsV2 out own
  have top := low_top out own
  have general (st memo) :=
    assign_parts l r (fun _ => .inr (.inl rfl)) hl hr top (hoist_left out r) (top_left out r) G st memo tail
  simp only [StmtConditional.statementPrepare_eq]
  cases r with
  | call f args =>
    exact prepare_call l f args G general
      (fun st memo => keep_call out f args (fun i hi => low i (.inr ⟨f, args, rfl, hi⟩))
        (.assign l) G st memo (fun P v st memo => tail P l v st memo)) st memo
  | newArr T n =>
    have size := low_hoistsV2 out (e := n) fun i request => own i
      (.operand (by simp [HoistCallTailDecreases.operands]) request)
    have target (P Pc : SProg C) (size : RawExpr) (st memo) :
        AtRank p s (fun K => (callBodyRec C K).hoist l >>= fun u =>
          G K (P ++ Pc ++ u.1, .assign u.2 (.newArr T size))) sc st memo :=
      .bind (hl st memo) fun u st' memo' _ => tail (P ++ Pc ++ u.1) u.2 _ st' memo' (.inr (.inl rfl))
    simp only [hoistStmtWith, bind_assoc, pure_bind]
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    dsimp only
    refine .bind (size _ _) fun base next nextMemo _ => ?_
    refine choose_bind (fun _ => ?_) (fun _ => ?_) <;> simp only [bind_assoc, pure_bind]
    · exact .bind (.const _ _ _ _) fun cap next nextMemo _ => target base.1 cap.1 cap.2 next nextMemo
    · exact target base.1 [] base.2 next nextMemo
  | incDec op e =>
    have place := low_hoistsV2 out (e := e) fun i request => own i (.operand (by simp [HoistCallTailDecreases.operands]) request)
    unfold hoistStmtWith
    dsimp only
    simp only [bind_assoc, pure_bind]
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    split <;> try contradiction
    all_goals first
      | exact general _ _
      | (simp only [bind_assoc, pure_bind] at *
         cases ‹RawExpr.incDec _ _ = RawExpr.incDec _ _›
         exact .bind (place _ _) fun _ _ _ _ => step _ _ _ _ _)
  | _ =>
    unfold hoistStmtWith
    dsimp only
    simp only [bind_assoc, pure_bind]
    exact .bind (.const _ _ _ _) fun _ _ _ _ => general _ _

omit [FreshNames] in
private theorem assign_map_shape {f : RawExpr → Except String RawExpr} {l r : RawExpr}
    {s : RawStmt} (run : (RawStmt.assign l r).mapExprsM f = .ok s) :
    ∃ l' r', s = .assign l' r' := by
  obtain ⟨l', _, rest⟩ := bind_ok run
  obtain ⟨r', _, done⟩ := bind_ok rest
  cases done
  exact ⟨l', r', rfl⟩

-- The assignment statement's passes and final arms work at any knot and site predicate.
private theorem assign_entry {k : DecodeKnot C} {B : DecodeSite → Prop} (l r : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (prepare : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      ∀ (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) st memo,
        (∀ P t v st memo, Left R r' v →
          Below C k B (fun K => G K (P, .assign t v)) sc st memo) →
        (∀ P op e st memo, Below C k B (fun K => G K (P, .assignIncDec l' op e)) sc st memo) →
        Below C k B (fun K => (callBodyRec C K).hoistStmt (.assign l' r') >>= G K) sc st memo)
    (called : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      ∀ f as, Left R r' (.call f as) → CallBelow C sc f as (fun i => ∀ st memo, B ⟨i, sc, st, memo⟩)) :
    Below C k B (fun K => knotF C K (.stmt (.assign l r))) sc st memo := by
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | refine Below.known rfl ?_
    | (recorded_pass fact
       first
       | (obtain ⟨_, _, shape⟩ := bytes_assign fact; cases shape)
       | (obtain ⟨_, _, shape⟩ := assign_map_shape fact; cases shape))
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
    | (fail_if_success refine Below.bind ?_ fun _ _ _ _ => ?_
       split)
  all_goals
    have result := called _ _ _ own_recorded
    refine prepare _ _ _ own_recorded _ _ _ ?_ ?_
    · intro P t v st memo value
      have finish (st memo) :
          Below C k B (fun K => (callBodyRec C K).elabStmt1 (.assign t v) >>= fun Q =>
            pure (P ++ Q)) sc st memo :=
        .bind (assign_arm t v sc st memo (fun f as eq => result f as (by rw [← eq]; exact value)))
          fun _ _ _ _ => .const _ _ _ _
      dsimp only
      refine .bind (.const _ _ _ _) fun Γ next nextMemo _ => ?_
      dsimp only
      refine .ite (fun _ => ?_) (fun _ => ?_)
      · split
        all_goals exact .bind (.const _ _ _ _) fun _ st' memo' _ => finish st' memo'
      · exact finish next nextMemo
    · intro P op e st memo
      dsimp only
      refine .bind (.const _ _ _ _) fun _ next nextMemo _ => ?_
      simp only [pure_bind]
      exact .bind (step_arm _ op e sc next nextMemo) fun _ _ _ _ => .const _ _ _ _

/-- **`l = r;`**, for every right-hand side: a call, a `new` array and `x++` included.
What binding a callee's result requests is asked where a call is left (`Left`). -/
theorem assign (out : WithinV2 C R p) (l r : RawExpr) (sc st memo)
    (low : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      ∀ i, Requests C R l' i ∨ Reaches C R r' i → WellFoundedRelation.rel (p i sc) (p (.stmt (.assign l r)) sc))
    (called : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') → ∀ f as, Left R r' (.call f as) →
      CallBelow C sc f as fun i => WellFoundedRelation.rel (p i sc) (p (.stmt (.assign l r)) sc)) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.assign l r) sc st memo := by
  refine assign_entry (R := R) l r sc st memo ?_ ?_
  · intro Γ l' r' prep G st' memo' tail step
    have requests := low Γ l' r' prep
    exact assign_prepare out l' r' (fun i h => requests i (.inl h))
      (fun i h => requests i (.inr h)) G st' memo' tail step
  · intro Γ l' r' prep f as value
    exact liftCallBelow (called Γ l' r' prep f as value)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignGeneralOrder.declInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAssignGeneralOrder.assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign

end Solidity.ElabKnotLaws.RankClosed.StatementAssignGeneralOrder
