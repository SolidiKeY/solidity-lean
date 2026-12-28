import Solidity.Correctness.Elab.KnotStable.StmtDecreases.ArgCount
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Call

/-! `T x = r;` at a value type and `l = r;` for every right-hand side (`anyDecl`,
`anyAssign`), at a potential in `Nat` that meets the inequalities they state. The right-hand
side is hoisted, or the arguments of a call bound whole; for an assignment the target is
hoisted too. `Left` over-approximates what the final arm is given. Where a call is left, a
declaration requests its result and an assignment what `CallBelow` lists.

Besides inequalities, these theorems assume `Within C R p`: the measured knot's hoists
return what the chosen relation `R` allows, as in `AnyHoist`. With `R` always true the
premise is free, but `Left` then allows every call where one is left. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- The target's part, after the right-hand side: one read again after the
target's effects is captured, and the target is hoisted. -/
theorem target_part (l r : RawExpr) {sc} {V : RawExpr → Prop} (named : ∀ z, V (.name z))
    (hl : Hoists k B sc l) (left : V r) (P : SProg C)
    {γ : Type} (G : DecodeKnot C → SProg C × RawExpr × RawExpr → ElabM γ) (st memo)
    (tail : ∀ P l' r' st memo, V r' → Below C k B (fun K => G K (P, l', r')) sc st memo) :
    Below C k B (fun K => (if l.hasIncDec = true then captureExpr C r >>= fun y =>
      (callBodyRec C K).hoist l >>= fun u => pure (P ++ y.1 ++ u.1, u.2, y.2)
      else (callBodyRec C K).hoist l >>= fun u => pure (P ++ [] ++ u.1, u.2, r)) >>= G K) sc st memo := by
  refine choose_bind (fun _ => ?_) fun _ => ?_ <;> simp only [bind_assoc, pure_bind]
  · refine .bind (.const _ _ _ _) fun c _ _ run => .bind (hl _ _) fun _ _ _ _ => tail _ _ _ _ _ ?_
    rcases ElabCallArgsGood.captureExpr_shape C r _ _ _ _ _ _ run with same | ⟨_, same⟩ <;> rw [same]
    · exact left
    · exact named _
  · exact .bind (hl _ _) fun _ _ _ _ => tail _ _ _ _ _ left

/-- A storage value bound for a memory place is copied first; then the target's part. -/
local macro "copy_part " named:ident hl:ident left:ident tail:ident : tactic => `(tactic|
  (generalize synth C _ _ = place
   generalize synth C _ _ = source
   split
   · split
     · simp only [bind_assoc]
       refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
       exact target_part _ _ $named $hl ($named _) _ _ _ _ fun _ _ _ _ _ left => $tail _ _ _ _ _ left
     · simp only [bind_assoc]
       exact .bind (.const _ _ _ _) fun _ _ _ run => by cases run
   · exact target_part _ _ $named $hl $left _ _ _ _ fun _ _ _ _ _ left => $tail _ _ _ _ _ left))

/-- Hoisting both sides of an assignment; `V` holds of what is left of the right-hand side. -/
theorem assign_parts (l r : RawExpr) {sc} {V : RawExpr → Prop} (named : ∀ z, V (.name z))
    (hl : Hoists k B sc l) (hr : Hoists k B sc r) (top : TopHoists k B sc r)
    (whole : Obs ((callBodyRec C k).hoist r) fun v => V v.2)
    (kept : Obs (hoistTopWith C (callBodyRec C k).hoist r) fun v => V v.2)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P l' r' st memo, V r' → Below C k B (fun K => G K (P, .assign l' r')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistAssign l r >>= G K) sc st memo := by
  change Below C k B (fun K => hoistAssignWith C (callBodyRec C K).hoist l r >>= G K) sc st memo
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType) (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [bind_assoc]
  refine choose_bind (fun _ => ?_) fun _ => ?_ <;> simp only [bind_assoc, pure_bind]
  · refine .bind (top _ _) fun _ _ _ run => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    have left := kept _ _ _ _ _ _ run
    copy_part named hl left tail
  · refine .bind (hr _ _) fun _ _ _ run => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    have left := whole _ _ _ _ _ _ run
    copy_part named hl left tail

/-- The arms an assigned call can take once its target is read. -/
local macro "call_rest " whole:ident prepared:ident : tactic => `(tactic|
  (split
   case h_1 => cases ‹RawExpr.call _ _ = RawExpr.incDec _ _›
   case h_2 => cases ‹RawExpr.call _ _ = RawExpr.newArr _ _›
   case h_4 => exact $whole _ _
   case h_3 =>
     cases ‹RawExpr.call _ _ = RawExpr.call _ _›
     simp only [bind_assoc]
     refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
     refine choose_bind (fun _ => $whole _ _) fun _ => ?_
     simp only [bind_assoc, pure_bind]
     exact $prepared _ _))

/-- An assigned call is hoisted whole, or its arguments are. -/
theorem prepare_call (l : RawExpr) (f : String) (args : List RawExpr) {sc}
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C))
    (whole : ∀ st memo, Below C k B (fun K => (callBodyRec C K).hoistAssign l (.call f args) >>= G K) sc st memo)
    (prepared : ∀ st memo, Below C k B (fun K => (callBodyRec C K).hoistCallArgs f args >>= fun u =>
      G K (u.1, .assign l (.call f u.2))) sc st memo) (st memo) :
    Below C k B (fun K => hoistStmtWith C (callBodyRec C K) (.assign l (.call f args)) >>= G K) sc st memo := by
  unfold hoistStmtWith
  dsimp only
  simp only [bind_assoc, pure_bind]
  refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  split
  · refine choose_bind (fun _ => ?_) fun _ => ?_ <;> simp only [bind_assoc] <;>
      refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    · refine choose_bind (fun _ => ?_) fun _ => ?_ <;> simp only [bind_assoc]
      · exact whole _ _
      · exact prepared _ _
    · call_rest whole prepared
  · simp only [bind_assoc]
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    call_rest whole prepared

theorem bytes_assign {Γ : ECtx} {l r : RawExpr} {s' : RawStmt}
    (h : bytesStmt C Γ (.assign l r) = .ok s') : ∃ l' r', s' = .assign l' r' := by
  obtain ⟨_, step, rest⟩ := bind_ok h
  obtain ⟨_, _, eq⟩ := bind_ok step
  obtain ⟨_, _, eq⟩ := bind_ok eq
  cases eq
  obtain ⟨_, _, eq⟩ := bind_ok rest
  cases eq
  exact ⟨_, _, rfl⟩

/-- What a right-hand side can become: what its hoist returns unless it is
`settled`, no call, or the same call at no more arguments, each prepared. -/
def Left (R : RawExpr → RawExpr → Prop) (r v : RawExpr) : Prop :=
  (settled r = false ∧ R r v) ∨ isCall v = false ∨
    ∃ f args as, r = .call f args ∧ v = .call f as ∧
      HoistCallTailDecreases.Prepared R args as ∧ as.length ≤ args.length

/-- What preparing a call's arguments requests: their own hoists and the late copies. -/
abbrev ArgReaches (C : Contract) (R : RawExpr → RawExpr → Prop) (args : List RawExpr) (i : Call) : Prop :=
  (∃ a ∈ args, Requests C R a i) ∨ ∃ T y x, i = .stmt (.declMemory T y (some (.name x)))

/-- What a right-hand side requests: its own hoist, or its arguments' for a call bound whole. -/
def Reaches (C : Contract) (R : RawExpr → RawExpr → Prop) (r : RawExpr) (i : Call) : Prop :=
  Requests C R r i ∨ ∃ f args, r = .call f args ∧ ArgReaches C R args i

section Potential
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

omit [FreshNames] in
/-- Folding a constant requests nothing new. -/
theorem fold_requests {e e' : RawExpr} (fold : e.foldConst = .ok e') {i : Call} (request : Requests C R e' i) :
    Requests C R e i := by
  rcases ElabHoist.foldConst_same_or_lit e e' fold with rfl | lit
  · exact request
  · unfold RawExpr.isLit at lit
    split at lit
    · cases request with
      | operand m => simp [HoistCallTailDecreases.operands] at m
      | generated g => cases g
    · cases request with
      | operand m inner =>
        simp only [HoistCallTailDecreases.operands, List.mem_singleton] at m
        subst m
        cases inner with
        | operand m => simp [HoistCallTailDecreases.operands] at m
        | generated g => cases g
      | generated g => cases g
    · cases lit

theorem low_top (out : Within C R p) {s : RawStmt} {sc : ElabScope} {e : RawExpr}
    (low : ∀ i, Requests C R e i → p i sc < p (.stmt s) sc) :
    TopHoists (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) sc e :=
  top_hoists fun _ fold => ⟨low_hoists out fun i r => low i (fold_requests fold r),
    fun _ m => low_hoists out fun i r => low i (fold_requests fold (.operand m r))⟩

theorem outputs_of (out : Within C R p) (e : RawExpr) :
    Obs ((callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist e) fun v => R e v.2 :=
  fun sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩

/-- A call at prepared arguments is what is left of it. -/
theorem args_left (out : Within C R p) (f : String) (args : List RawExpr) :
    Obs ((callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoistCallArgs f args) fun v =>
      Left R (.call f args) (.call f v.2) := fun _ _ _ _ _ _ run =>
  .inr (.inr ⟨f, args, _, rfl, rfl, HoistCallTailDecreases.prepared_of_outputs (outputs_of out) _ f args _ _ _ _ _ _ run,
    prepared_count _ _ f args _ _ _ _ _ _ run⟩)

/-- A top operation kept leaves no call, and any other expression what its hoist returns. -/
theorem top_left (out : Within C R p) (e : RawExpr) :
    Obs (hoistTopWith C (callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist e) fun v => Left R e v.2 := by
  cases form : settled e with
  | true => exact fun _ _ _ _ _ _ run => .inr (.inl (top_settled _ e form _ _ _ _ _ _ run))
  | false =>
    unfold hoistTopWith
    refine obs_bind (P := fun e' => e' = e) (obs_lift fun e' fact => ?_) fun e' same => ?_
    · rcases ElabHoist.foldConst_same_or_lit e e' fact with same | lit
      · exact same
      · exact (by cases e <;> cases form <;> cases fact <;> rfl)
    · subst same
      cases e' <;> cases form <;> exact fun _ _ _ _ _ _ run => .inl ⟨rfl, outputs_of out _ _ _ _ _ _ _ run⟩

/-- Hoisting leaves no call of a settled expression, and what the hoist returns of any other. -/
theorem hoist_left (out : Within C R p) (e : RawExpr) :
    Obs ((callBodyRec C (knotWith (ElabV3.weightedRank C p) C)).hoist e) fun v => Left R e v.2 := by
  cases form : settled e with
  | true => exact fun _ _ _ _ _ _ run => .inr (.inl (hoist_settled _ e form _ _ _ _ _ _ run))
  | false => exact fun _ _ _ _ _ _ run => .inl ⟨form, outputs_of out _ _ _ _ _ _ _ run⟩

/-- Preparing a call's arguments reaches the arguments' requests and the late copies. -/
theorem args_low (out : Within C R p) {s : RawStmt} {sc : ElabScope} (f : String) (args : List RawExpr)
    (low : ∀ i, ArgReaches C R args i → p i sc < p (.stmt s) sc) (st memo) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo := by
  have outputs := outputs_of out
  obtain ⟨sites, trace, all⟩ := HoistCallTailDecreases.arguments_covered (P := Under C p s sc) (sc := sc)
    (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha st memo => (HoistCallTailDecreases.hoist_covered outputs a sc st memo).mono
      fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by
        cases same; exact under_request request (low i (.inl ⟨a, ha, request⟩)))
    fun T y x _ _ => Prod.Lex.right _ (low _ (.inr ⟨T, y, x, rfl⟩))
  exact ⟨sites, .ofV1 trace, all⟩

/-- **`T x = r;` at a value type**, for every right-hand side. The callee's result is
requested where a call is left (`Left`), at the statement's reader. -/
theorem anyDecl (out : Within C R p) (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (low : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) → ∀ i, Reaches C R r' i →
      p i sc < p (.stmt (.decl T x (some r))) sc)
    (called : ∀ Γ r', Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) → ∀ f as, Left R r' (.call f as) →
      ∀ res w, p (.callRet f as res w false false true false) sc < p (.stmt (.decl T x (some r))) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.decl T x (some r)) sc st memo := by
  have hoists {r'} (low : ∀ i, Reaches C R r' i → p i sc < p (.stmt (.decl T x (some r))) sc)
      (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
      (tail : ∀ P v st memo, Left R r' v → Below C (knotWith (ElabV3.weightedRank C p) C)
        (Under C p (.decl T x (some r)) sc) (fun K => G K (P, .decl T x (some v))) sc st memo) :
      Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.decl T x (some r)) sc)
        (fun K => (callBodyRec C K).hoistStmt (.decl T x (some r')) >>= G K) sc st memo := by
    cases h : isCall r' with
    | false =>
      simp only [declValue_shape _ _ _ h, bind_assoc, pure_bind]
      refine .bind (low_top out (fun i request => low i (.inl request)) _ _) fun _ _ _ run => tail _ _ _ _ (top_left out _ _ _ _ _ _ _ run)
    | true =>
      cases r' <;> cases h
      rename_i f args
      simp only [StmtConditional.statementPrepare_eq]
      unfold hoistStmtWith
      dsimp only
      simp only [bind_assoc]
      refine .bind (.const _ _ _ _) fun _ _ _ _ => choose_bind (fun _ => ?_) fun _ => ?_ <;>
        simp only [bind_assoc, pure_bind]
      · exact .bind (low_hoists out (fun i request => low i (.inl request)) _ _) fun _ _ _ run =>
          tail _ _ _ _ (.inl ⟨rfl, outputs_of out _ _ _ _ _ _ _ run⟩)
      · exact .bind (args_low out f args (fun i m => low i (.inr ⟨f, args, rfl, m⟩)) _ _) fun _ _ _ run => tail _ _ _ _ (args_left out f args _ _ _ _ _ _ run)
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.decl T x (some r)) sc)
    (fun K => knotF C K (.stmt (.decl T x (some r)))) sc st memo
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
       obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
       obtain ⟨_, eq⟩ := bytes_declValue fact; cases eq)
    | own_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    refine hoists (low _ _ own_recorded) _ _ _ fun _ _ _ _ left => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    exact .bind (decl_final _ _ _ _ _ _ fun f as eq res w _ _ =>
      Prod.Lex.right _ (called _ _ own_recorded f as (by rw [← eq]; exact left) res w)) fun _ _ _ _ => .const _ _ _ _

/-- Hoisting `l = r;` for every `r`. -/
theorem assign_prepare (out : Within C R p) {s : RawStmt} (l r : RawExpr) {sc}
    (left : ∀ i, Requests C R l i → p i sc < p (.stmt s) sc)
    (low : ∀ i, Reaches C R r i → p i sc < p (.stmt s) sc)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P l' r' st memo, Left R r r' → Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => G K (P, .assign l' r')) sc st memo)
    (step : ∀ P op e st memo, Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => G K (P, .assignIncDec l op e)) sc st memo) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistStmt (.assign l r) >>= G K) sc st memo := by
  have hl := low_hoists out left
  have own : ∀ i, Requests C R r i → p i sc < p (.stmt s) sc := fun i request => low i (.inl request)
  have general (st memo) := assign_parts l r (V := Left R r) (fun _ => .inr (.inl rfl)) hl (low_hoists out own)
    (low_top out own) (hoist_left out r) (top_left out r) G st memo tail
  simp only [StmtConditional.statementPrepare_eq]
  cases r with
  | call f args =>
    refine prepare_call l f args G general (fun st memo => ?_) st memo
    exact .bind (args_low out f args (fun i m => low i (.inr ⟨f, args, rfl, m⟩)) _ _) fun _ _ _ run => tail _ _ _ _ _ (args_left out f args _ _ _ _ _ _ run)
  | newArr T n =>
    have size := low_hoists out (e := n) fun i request => own i (.operand (by simp [HoistCallTailDecreases.operands]) request)
    unfold hoistStmtWith
    dsimp only
    simp only [bind_assoc, pure_bind]
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    dsimp only
    refine .bind (size _ _) fun _ _ _ _ => ?_
    refine choose_bind (fun _ => ?_) fun _ => ?_ <;> simp only [bind_assoc, pure_bind]
    · exact .bind (.const _ _ _ _) fun _ _ _ _ => .bind (hl _ _) fun _ _ _ _ => tail _ _ _ _ _ (.inr (.inl rfl))
    · exact .bind (hl _ _) fun _ _ _ _ => tail _ _ _ _ _ (.inr (.inl rfl))
  | incDec op e =>
    have place := low_hoists out (e := e) fun i request => own i (.operand (by simp [HoistCallTailDecreases.operands]) request)
    unfold hoistStmtWith
    dsimp only
    simp only [bind_assoc, pure_bind]
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    split <;> first
      | (cases ‹RawExpr.incDec _ _ = RawExpr.newArr _ _›; done)
      | (cases ‹RawExpr.incDec _ _ = RawExpr.call _ _›; done)
      | (cases ‹RawExpr.incDec _ _ = RawExpr.incDec _ _›
         simp only [bind_assoc, pure_bind]
         exact .bind (place _ _) fun _ _ _ _ => step _ _ _ _ _)
      | exact general _ _
  | _ =>
    unfold hoistStmtWith
    dsimp only
    simp only [bind_assoc, pure_bind]
    exact .bind (.const _ _ _ _) fun _ _ _ _ => general _ _

/-- **`l = r;`**, for every right-hand side: a call, a `new` array and `x++` included.
What binding a callee's result requests is asked where a call is left (`Left`). -/
theorem anyAssign (out : Within C R p) (l r : RawExpr) (sc st memo)
    (low : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') →
      ∀ i, Requests C R l' i ∨ Reaches C R r' i → p i sc < p (.stmt (.assign l r)) sc)
    (called : ∀ Γ l' r', Prepared C sc Γ (.assign l r) (.assign l' r') → ∀ f as, Left R r' (.call f as) →
      CallBelow C sc f as fun i => p i sc < p (.stmt (.assign l r)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.assign l r) sc st memo := by
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.assign l r) sc)
    (fun K => knotF C K (.stmt (.assign l r))) sc st memo
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | refine Below.known rfl ?_
    | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
       obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
       first
       | (obtain ⟨_, _, eq⟩ := bytes_assign fact; cases eq)
       | (obtain ⟨_, _, eq⟩ := bind_ok fact
          obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq))
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
    | (fail_if_success refine Below.bind ?_ fun _ _ _ _ => ?_
       split)
  all_goals
    have low := low _ _ _ own_recorded
    have called := called _ _ _ own_recorded
    refine assign_prepare out _ _ (fun i m => low i (.inl m)) (fun i m => low i (.inr m)) _ _ _
      (fun _ _ _ _ _ value => ?_) fun _ _ _ _ _ => ?_
    all_goals repeat' first
      | exact .const _ _ _ _
      | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      | refine .bind (assign_arm _ _ _ _ _ fun f as eq => (called f as (by rw [← eq]; exact value)).lift) fun _ _ _ _ => ?_
      | refine .bind (step_arm _ _ _ _ _ _) fun _ _ _ _ => ?_
      | refine .ite (fun _ => ?_) fun _ => ?_
      | (fail_if_success refine Below.bind ?_ fun _ _ _ _ => ?_
         split)
end Potential

end Solidity.ElabAgree.StmtDecreases
