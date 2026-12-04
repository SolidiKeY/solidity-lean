import Solidity.Source.AssumptionV2.EventApproximation.Callbacks

/-! Open expression/argument successor proofs. Only the common callback
hypothesis is assumed; no control or runtime successor proof is consumed. -/
namespace Solidity.Source.AssumptionV2
namespace EventExpressions
open Solidity.Source
variable {E : Env} {Γ : RCtx} {α : Type} {first later : Family E}

private theorem pure_event (value : α) :
    EventApprox (pure value : AM E Γ α) (pure value) :=
  EventApprox.refl (fun _ => List.prefix_refl _)

private theorem halt_event (why : Solidity.Source.Halt) :
    EventApprox (AM.halt why : AM E Γ α) (AM.halt why) :=
  EventApprox.refl (fun _ => List.prefix_refl _)

/-- The actual argument dispatcher preserves every typed request and path. -/
private theorem arguments (h : FamilyEventApprox first later) (F : Fr) (known : Bool)
    (calls : List Decl) (path : List Nat) (request : ArgumentRequest E Γ α) :
    EventApprox (first.arguments F known calls path request)
      (later.arguments F known calls path request) := by
  cases request with
  | expr e => exact h (.expression F known path calls e)
  | args es => exact h (.args F known path calls es)
  | converted es => exact h (.converted F known path calls es)
  | reversed es => exact h (.reversed F known path calls es)

/-- Pair evaluation retains the pipeline-selected operand order. -/
theorem pair (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    {σ τ} (a : RExpr E Γ σ) (b : RExpr E Γ τ) :
    EventApprox ((Family.successor G program plan n first).pair F known path calls a b)
      ((Family.successor G program plan (n + 1) later).pair F known path calls a b) := by
  change EventApprox (ArgumentStep.pair G.pipeline (first.arguments F known calls) path a b)
    (ArgumentStep.pair G.pipeline (later.arguments F known calls) path a b)
  cases G.pipeline <;> exact EventApprox.bind (arguments h F known calls _ _) (fun _ =>
    EventApprox.bind (arguments h F known calls _ _) (fun _ => pure_event _))

/-- Arguments retain head-before-tail sequencing. -/
theorem args (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    {τs} (es : RArgs E Γ τs) :
    EventApprox ((Family.successor G program plan n first).args F known path calls es)
      ((Family.successor G program plan (n + 1) later).args F known path calls es) := by
  cases es with
  | nil => exact pure_event _
  | cons e rest => exact EventApprox.bind (arguments h F known calls _ _) (fun _ =>
      EventApprox.bind (arguments h F known calls _ _) (fun _ => pure_event _))

/-- Reversed arguments retain tail-before-head sequencing. -/
theorem reversed (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    {τs} (es : RArgs E Γ τs) :
    EventApprox ((Family.successor G program plan n first).reversed F known path calls es)
      ((Family.successor G program plan (n + 1) later).reversed F known path calls es) := by
  cases es with
  | nil => exact pure_event _
  | cons e rest => exact EventApprox.bind (arguments h F known calls _ _) (fun _ =>
      EventApprox.bind (arguments h F known calls _ _) (fun _ => pure_event _))

/-- Conversions retain the actual value, state and conversion horizon. -/
theorem converted (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    {τs} (es : RConvArgs E Γ τs) :
    EventApprox ((Family.successor G program plan n first).converted F known path calls es)
      ((Family.successor G program plan (n + 1) later).converted F known path calls es) := by
  cases es with
  | nil => exact pure_event _
  | cons e conversion rest =>
    apply EventApprox.bind (arguments h F known calls _ _)
    intro value
    apply EventApprox.bind (EventApprox.lift (Solidity.Source.Approx.bind
      (Solidity.Source.Approx.of_below (convRV_below F n _ value)
        (convRV_const F n _ value) (convRV_const F (n + 1) _ value))
      (fun v => Solidity.Source.Approx.refl (getV_grow v))))
    intro v
    exact EventApprox.bind (arguments h F known calls _ _) (fun _ => pure_event _)

private structure Calls (a b : ExpressionCalls E) : Prop where
  arguments : ∀ {Γ α} p (r : ArgumentRequest E Γ α), EventApprox (a.arguments p r) (b.arguments p r)
  pair : ∀ {Γ σ τ} p (x : RExpr E Γ σ) (y : RExpr E Γ τ), EventApprox (a.pair p x y) (b.pair p x y)
  location : ∀ {Γ τ} p (l : RLVal E Γ τ), EventApprox (a.location p l) (b.location p l)
  builtin : ∀ {Γ σs} p k (es : RArgs E Γ σs) τ, EventApprox (a.builtin p k es τ) (b.builtin p k es τ)
  internal : ∀ {ps} p d (vs : Vals E.layout ps) rs, EventApprox (a.internal p d vs rs) (b.internal p d vs rs)
  address : ∀ p x v input static, EventApprox (a.address p x v input static) (b.address p x v input static)
  pay : ∀ {Γ} p (x : RExpr E Γ (.address true)) v, EventApprox (a.pay p x v) (b.pay p x v)

private theorem calls_event (h : FamilyEventApprox first later) (F : Fr) (known : Bool)
    (calls : List Decl) : Calls (first.expressionCalls F known calls) (later.expressionCalls F known calls) := by
  constructor
  · intro Γ α p r; exact arguments h F known calls p r
  · intro Γ σ τ p a b; exact h (.pair F known p calls a b)
  · intro Γ τ p l; exact h (.location F known p calls l)
  · intro Γ σs p b es τ; exact h (.builtin F known p calls b es τ)
  · intro ps p d vs rs; exact h (.internal F known p calls d vs rs)
  · intro p a v input static; exact h (.address F p calls a v input static)
  · intro Γ p a v; exact h (.pay F known p calls a v)

local macro "source_event_go" : tactic => `(tactic|
  approx_go []
    [storRef_grow, readAt_grow, getV_grow, readLoc_grow, indexNat_grow,
     indexLoc_grow, readLen_grow, lengthOf_grow, fieldsOf_grow, allocRef_grow,
     instanceAt_grow, extReturn_grow, abiDecodeData_grow, ret32_grow]
    [convRV_below, convExplicitRV_below, writeLoc_below, deleteLoc_below,
     keyStep_below, encodeVals_below, bytesOfRV_below, copyInto_below]
    [convRV_const, convExplicitRV_const, writeLoc_const, deleteLoc_const,
     keyStep_const, encodeVals_const, bytesOfRV_const, copyInto_const])

local macro "event_go" relation:ident : tactic => `(tactic|
  repeat' first
    | (with_reducible exact pure_event _)
    | (with_reducible exact halt_event _)
    | exact ($relation).arguments _ _
    | exact ($relation).pair _ _ _
    | exact ($relation).location _ _
    | exact ($relation).builtin _ _ _ _
    | exact ($relation).internal _ _ _ _
    | exact ($relation).address _ _ _ _ _
    | exact ($relation).pay _ _ _
    | (with_reducible apply EventApprox.lift; source_event_go; done)
    | apply EventApprox.sub
    | apply EventApprox.bind
    | (with_reducible intro value)
    | split)

/-- Location recursion keeps the reached base/index callbacks and their guards. -/
theorem location (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    {τ} (l : RLVal E Γ τ) :
    EventApprox ((Family.successor G program plan n first).location F known path calls l)
      ((Family.successor G program plan (n + 1) later).location F known path calls l) := by
  change EventApprox (ArgumentStep.location F n (first.arguments F known calls) path l)
    (ArgumentStep.location F (n + 1) (later.arguments F known calls) path l)
  have relation := calls_event h F known calls
  cases l <;> simp only [ArgumentStep.location]
  all_goals event_go relation
  all_goals exact arguments h F known calls _ _

private theorem builtin_const (G : Glob E) (F : Fr) (n : Nat) {σs} (b : Builtin)
    (es : RArgs E Γ σs) (vs : RVals E.layout σs) (τ : STy) :
    Solidity.Source.Const (BuiltinStep.finish G F n b es vs τ) := by
  simp only [BuiltinStep.finish]
  const_go [getV_const, convRV_const, bytesOfRV_const, ret32_const]

private theorem builtin_finish (G : Glob E) (F : Fr) (n : Nat) {σs} (b : Builtin)
    (es : RArgs E Γ σs) (vs : RVals E.layout σs) (τ : STy) :
    Solidity.Source.Approx (BuiltinStep.finish G F n b es vs τ)
      (BuiltinStep.finish G F (n + 1) b es vs τ) :=
  Solidity.Source.Approx.of_below (BuiltinStep.finish_below G F n b es vs τ)
    (builtin_const G F n b es vs τ) (builtin_const G F (n + 1) b es vs τ)

/-- Builtins select the actual argument order before applying atomic Source rules. -/
theorem builtin (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    {σs} (b : Builtin) (es : RArgs E Γ σs) (τ : STy) :
    EventApprox ((Family.successor G program plan n first).builtin F known path calls b es τ)
      ((Family.successor G program plan (n + 1) later).builtin F known path calls b es τ) := by
  change EventApprox (BuiltinStep.run G F n (first.arguments F known calls) path b es τ)
    (BuiltinStep.run G F (n + 1) (later.arguments F known calls) path b es τ)
  simp only [BuiltinStep.run]
  split <;> exact EventApprox.bind (arguments h F known calls _ _)
    (fun vs => EventApprox.lift (builtin_finish G F n b es vs τ))

/-- Payment retains address-before-value evaluation and the exact address callback. -/
theorem pay (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) :
    EventApprox ((Family.successor G program plan n first).pay F known path calls a v)
      ((Family.successor G program plan (n + 1) later).pay F known path calls a v) := by
  change EventApprox (PaymentStep.run (first.expressionCalls F known calls) path a v)
    (PaymentStep.run (later.expressionCalls F known calls) path a v)
  have relation := calls_event h F known calls
  simp only [PaymentStep.run]
  event_go relation

private theorem calldata_event (known : Bool) (ty : STy) {a b : AM E Γ α}
    (h : EventApprox a b) :
    EventApprox (AM.withLibraryCalldata known ty a) (AM.withLibraryCalldata known ty b) := by
  cases known <;> cases ht : ty.containsCalldata <;>
    simp only [AM.withLibraryCalldata, ht, Bool.false_eq_true, if_false, if_true] <;>
    first | exact h | exact halt_event _

private theorem expression_part0 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {a b : ExpressionCalls E} (relation : Calls a b) (path : List Nat)
    {τ} (e : RExpr E Γ τ) (range : 0 ≤ e.ctorIdx ∧ e.ctorIdx < 12) :
    EventApprox (ExpressionStep.run G F n known a path e)
      (ExpressionStep.run G F (n + 1) known b path e) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at range; omega)
    | (simp only [ExpressionStep.run])
  all_goals apply calldata_event
  all_goals event_go relation

private theorem expression_part1 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {a b : ExpressionCalls E} (relation : Calls a b) (path : List Nat)
    {τ} (e : RExpr E Γ τ) (range : 12 ≤ e.ctorIdx ∧ e.ctorIdx < 24) :
    EventApprox (ExpressionStep.run G F n known a path e)
      (ExpressionStep.run G F (n + 1) known b path e) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at range; omega)
    | (simp only [ExpressionStep.run])
  all_goals apply calldata_event
  all_goals event_go relation

private theorem expression_part2 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {a b : ExpressionCalls E} (relation : Calls a b) (path : List Nat)
    {τ} (e : RExpr E Γ τ) (range : 24 ≤ e.ctorIdx ∧ e.ctorIdx < 36) :
    EventApprox (ExpressionStep.run G F n known a path e)
      (ExpressionStep.run G F (n + 1) known b path e) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at range; omega)
    | (simp only [ExpressionStep.run])
  all_goals apply calldata_event
  all_goals event_go relation

private theorem expression_part3 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {a b : ExpressionCalls E} (relation : Calls a b) (path : List Nat)
    {τ} (e : RExpr E Γ τ) (range : 36 ≤ e.ctorIdx ∧ e.ctorIdx < 60) :
    EventApprox (ExpressionStep.run G F n known a path e)
      (ExpressionStep.run G F (n + 1) known b path e) := by
  cases e <;> first
    | (exfalso; simp only [RExpr.ctorIdx] at range; omega)
    | (simp only [ExpressionStep.run])
  all_goals apply calldata_event
  all_goals event_go relation

/-- Every expression constructor preserves prefixes, exact non-timeout results,
refusals and full state, under the same open typed callback hypothesis. -/
theorem expression (h : FamilyEventApprox first later) (G : Glob E)
    (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat)
    (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    {τ} (e : RExpr E Γ τ) :
    EventApprox ((Family.successor G program plan n first).expression F known path calls e)
      ((Family.successor G program plan (n + 1) later).expression F known path calls e) := by
  have relation := calls_event h F known calls
  by_cases h0 : e.ctorIdx < 12
  · exact expression_part0 G F n known relation path e (by omega)
  by_cases h1 : e.ctorIdx < 24
  · exact expression_part1 G F n known relation path e (by omega)
  by_cases h2 : e.ctorIdx < 36
  · exact expression_part2 G F n known relation path e (by omega)
  have h3 : e.ctorIdx < 60 := by cases e <;> simp only [RExpr.ctorIdx] <;> omega
  exact expression_part3 G F n known relation path e (by omega)

end EventExpressions
end Solidity.Source.AssumptionV2
