import Solidity.Source.AssumptionV2.Execution
import Solidity.Source.FailureEvaluatorStability

/-! Compositional stability obligations for the refusal-aware operations.
These lemmas do not assert stability of a recursive Source interpreter: that
interpreter must establish this relation for its actual execution families. -/
namespace Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx} {α : Type}

/-- All-input horizon approximation. Only finite timeout can gain information;
completion, ordinary failure and refusal must keep the entire result and state. -/
def Below (left right : AM E Γ α) : Prop :=
  ∀ state, (left.run state).1 = .error (.source .timeout) ∨ left.run state = right.run state

theorem Below.refl (action : AM E Γ α) : Below action action := fun _ => .inr rfl

theorem Below.trans {first middle last : AM E Γ α}
    (left : Below first middle) (right : Below middle last) : Below first last :=
  fun state => (left state).elim Or.inl (fun eq =>
    (right state).elim (fun timeout => .inl ((congrArg Prod.fst eq).trans timeout))
      (fun eq' => .inr (eq.trans eq')))

theorem Below.mono {family : Nat → AM E Γ α}
    (step : ∀ n, Below (family n) (family (n + 1))) {n m : Nat} (more : n ≤ m) :
    Below (family n) (family m) :=
  Nat.le.rec (Below.refl _) (fun {k} _ ih => Below.trans ih (step k)) more

theorem Below.bind {β : Type} {first later : AM E Γ α} {next next' : α → AM E Γ β}
    (head : Below first later) (tail : ∀ value, Below (next value) (next' value)) :
    Below (first >>= next) (later >>= next') := by
  intro state
  rw [AM.run_bind, AM.run_bind]
  rcases head state with ht | he
  · left
    rcases h : first.run state with ⟨result, after⟩
    rw [h] at ht
    cases ht
    rfl
  · rw [← he]
    rcases first.run state with ⟨result, after⟩
    cases result with
    | ok value => exact tail value after
    | error why => exact .inr rfl

/-- The existing Source relation is reused only for lifted unchanged operations. -/
theorem Below.lift {first later : Solidity.Source.EM E Γ α}
    (relation : Solidity.Source.Below first later) : Below (AM.lift first) (AM.lift later) := by
  intro state
  rw [AM.lift_run, AM.lift_run]
  rcases relation state with ht | he
  · left
    simp only [AM.inject, ht]
  · exact .inr (congrArg AM.inject he)

/-- An assumption check preserves the all-input relation, including nested refusals. -/
theorem Below.check {first later : RExpr E Γ .bool → AM E Γ Bool} (point : Point E Γ)
    (relation : Below (first point.site.guard.expression) (later point.site.guard.expression)) :
    Below (AM.check first point) (AM.check later point) := by
  intro state
  rcases relation state with ht | he
  · rcases h : (first point.site.guard.expression).run state with ⟨result, after⟩
    rw [h] at ht
    cases ht
    exact .inl (congrArg Prod.fst (AM.check_error first point state after (.source .timeout) h))
  · right
    simp only [AM.check, ExceptT.run, ExceptT.mk] at *
    rw [he]

/-- Primitive horizon control using the actual legacy evaluator, not a recursive
annotation interpreter. Calls inside this evaluator remain legacy calls. -/
example (point : Point E Γ)
    {n m : Nat} (more : n ≤ m) :
    let evaluate := fun fuel e => AM.lift (do
      let .bool value ← getV (← evalE point.global point.frame fuel e point.plan point.calldataKnown)
      pure value)
    Below (AM.check (evaluate n) point) (AM.check (evaluate m) point) := by
  apply Below.mono (fun k => ?_) more
  apply Below.check
  apply Below.lift
  refine Solidity.Source.Below.bind ?_ (fun _ => Solidity.Source.Below.refl _)
  cases h : point.plan with
  | none => exact (belowAtKnown point.global k).evalE point.calldataKnown point.frame _
  | some points =>
    exact (FailureExecution.PlannedBelow.belowAtKnown point.global points k).evalE point.calldataKnown point.frame _

theorem Below.sub {Δ : RCtx} (locals : Locals E.layout Δ) {first later : AM E Δ α}
    (relation : Below first later) : Below (AM.sub (Γ := Γ) locals first) (AM.sub locals later) := by
  rintro ⟨outer, state⟩
  rcases relation (locals, state) with ht | he
  · left
    rcases h : first.run (locals, state) with ⟨result, next, after⟩
    rw [h] at ht
    cases ht
    simp only [AM.sub, ExceptT.run, ExceptT.mk] at *
    rw [h]
  · right
    simp only [AM.sub, ExceptT.run, ExceptT.mk] at *
    rw [he]

theorem Below.withLibraryCalldata (known : Bool) (ty : STy) {first later : AM E Γ α}
    (relation : Below first later) :
    Below (AM.withLibraryCalldata known ty first) (AM.withLibraryCalldata known ty later) := by
  cases known <;> simp only [AM.withLibraryCalldata]
  · split
    · exact Below.refl _
    · exact relation
  · exact relation

namespace ArgumentStep
variable {first later : ArgumentHandler E Γ}

/-- A handler obligation over every typed recursive request and actual path;
this is an induction interface, not a restriction on admitted Source programs. -/
def HandlerBelow (first later : ArgumentHandler E Γ) : Prop :=
  ∀ {α} (path : List Nat) (request : ArgumentRequest E Γ α), Below (first path request) (later path request)

theorem pair_below (relation : HandlerBelow first later) (pipeline : Roadmap.Pipeline)
    (path : List Nat) {σ τ} (a : RExpr E Γ σ) (b : RExpr E Γ τ) :
    Below (pair pipeline first path a b) (pair pipeline later path a b) := by
  cases pipeline <;> exact Below.bind (relation _ _) (fun _ =>
    Below.bind (relation _ _) (fun _ => Below.refl _))

theorem args_below (relation : HandlerBelow first later) (path : List Nat)
    {τs} (es : RArgs E Γ τs) : Below (args first path es) (args later path es) := by
  cases es with
  | nil => exact Below.refl _
  | cons e rest => exact Below.bind (relation _ _) (fun _ =>
      Below.bind (relation _ _) (fun _ => Below.refl _))

theorem converted_below (relation : HandlerBelow first later) (F : Fr) (n : Nat)
    (path : List Nat) {τs} (es : RConvArgs E Γ τs) :
    Below (converted F n first path es) (converted F (n + 1) later path es) := by
  cases es with
  | nil => exact Below.refl _
  | cons e conv rest =>
    apply Below.bind (relation _ _)
    intro value
    apply Below.bind
      (Below.lift (Solidity.Source.Below.bind (convRV_below F n _ value)
        (fun _ => Solidity.Source.Below.refl _)))
    intro v
    exact Below.bind (relation _ _) (fun _ => Below.refl _)

theorem reversed_below (relation : HandlerBelow first later) (path : List Nat)
    {τs} (es : RArgs E Γ τs) : Below (reversed first path es) (reversed later path es) := by
  cases es with
  | nil => exact Below.refl _
  | cons e rest => exact Below.bind (relation _ _) (fun _ =>
      Below.bind (relation _ _) (fun _ => Below.refl _))

theorem location_below (relation : HandlerBelow first later) (F : Fr) (n : Nat)
    (path : List Nat) {τ} (l : RLVal E Γ τ) :
    Below (location F n first path l) (location F (n + 1) later path l) := by
  cases l <;> simp only [location]
  all_goals repeat' first
    | (with_reducible exact Below.refl _)
    | (exact relation _ _)
    | (exact Or.inr rfl)
    | (exact Below.lift (keyStep_below F n _))
    | (apply Below.bind)
    | (intro value)
    | split

/-- The argument and lvalue open steps agree exactly with the legacy machine, then remain
stable at larger horizons. This exercises the open-step proofs with actual
Source inputs, arbitrary runtime plans and calldata knowledge. It does not
supply the missing recursive annotated handler. -/
example (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {σ τ τs υs} (a : RExpr E Γ σ) (b : RExpr E Γ τ)
    (es : RArgs E Γ τs) (cs : RConvArgs E Γ υs) (l : RLVal E Γ τ) :
    let h : ArgumentHandler E Γ := legacyHandler (Γ := Γ) G F n plan known
    let h' : ArgumentHandler E Γ := legacyHandler (Γ := Γ) G F (n + 1) plan known
    (pair G.pipeline h path a b = AM.lift (evalPair G F (n + 1) a b plan known)) ∧
    (args h path es = AM.lift (evalArgs G F (n + 1) es plan known)) ∧
    (converted F n h path cs = AM.lift (evalConvArgs G F (n + 1) cs plan known)) ∧
    (reversed h path es = AM.lift (evalArgsRev G F (n + 1) es plan known)) ∧
    Below (pair G.pipeline h path a b) (pair G.pipeline h' path a b) ∧
    Below (args h path es) (args h' path es) ∧
    Below (converted F n h path cs) (converted F (n + 1) h' path cs) ∧
    Below (reversed h path es) (reversed h' path es) ∧
    (location F n h path l = AM.lift (evalLoc G F (n + 1) l plan known)) ∧
    Below (location F n h path l) (location F (n + 1) h' path l) := by
  have relation : HandlerBelow (legacyHandler (Γ := Γ) G F n plan known)
      (legacyHandler (Γ := Γ) G F (n + 1) plan known) := by
    intro α p request
    cases request <;> apply Below.lift
    all_goals cases plan with
    | none => first
      | exact (belowAtKnown G n).evalE known F _
      | exact (belowAtKnown G n).evalArgs known F _
      | exact (belowAtKnown G n).evalConvArgs known F _
      | exact (belowAtKnown G n).evalArgsRev known F _
    | some points => first
      | exact (FailureExecution.PlannedBelow.belowAtKnown G points n).evalE known F _
      | exact (FailureExecution.PlannedBelow.belowAtKnown G points n).evalArgs known F _
      | exact (FailureExecution.PlannedBelow.belowAtKnown G points n).evalConvArgs known F _
      | exact (FailureExecution.PlannedBelow.belowAtKnown G points n).evalArgsRev known F _
  exact ⟨pair_legacy G F n plan known path a b, args_legacy G F n plan known path es,
    converted_legacy G F n plan known path cs, reversed_legacy G F n plan known path es,
    pair_below relation _ _ _ _, args_below relation _ _, converted_below relation _ _ _ _,
    reversed_below relation _ _, location_legacy G F n plan known path l,
    location_below relation _ _ _ _⟩

end ArgumentStep

namespace ExpressionStep

/-- Universal recursive-call induction interface, not a premise restricting
Source programs, failures, runtime plans or calldata knowledge. -/
structure CallsBelow (first later : ExpressionCalls E) : Prop where
  arguments : ∀ {Γ}, ArgumentStep.HandlerBelow (first.arguments (Γ := Γ)) later.arguments
  pair : ∀ {Γ σ τ} p (a : RExpr E Γ σ) (b : RExpr E Γ τ), Below (first.pair p a b) (later.pair p a b)
  location : ∀ {Γ τ} p (l : RLVal E Γ τ), Below (first.location p l) (later.location p l)
  builtin : ∀ {Γ σs} p b (args : RArgs E Γ σs) τ, Below (first.builtin p b args τ) (later.builtin p b args τ)
  internal : ∀ {ps} p d (vs : Vals E.layout ps) rs, Below (first.internal p d vs rs) (later.internal p d vs rs)
  address : ∀ p a v input static, Below (first.address p a v input static) (later.address p a v input static)
  pay : ∀ {Γ} p (a : RExpr E Γ (.address true)) v, Below (first.pay p a v) (later.pay p a v)

/-- Shared structural proof procedure; atomic Source operations stay opaque. -/
local macro "expression_below_go" relation:ident : tactic => `(tactic|
  repeat' first
    | (with_reducible exact Below.refl _)
    | exact ($relation).arguments _ _
    | exact ($relation).pair _ _ _
    | exact ($relation).location _ _
    | exact ($relation).builtin _ _ _ _
    | exact ($relation).internal _ _ _ _
    | exact ($relation).address _ _ _ _ _
    | exact ($relation).pay _ _ _
    | (with_reducible apply Below.lift
       first
       | with_reducible apply convRV_below
       | with_reducible apply convExplicitRV_below
       | with_reducible apply writeLoc_below
       | with_reducible apply deleteLoc_below
       | with_reducible apply keyStep_below
       | with_reducible apply encodeVals_below
       | with_reducible apply bytesOfRV_below
       | with_reducible apply copyInto_below)
    | apply Below.sub
    | apply Below.bind
    | (with_reducible intro value)
    | (with_reducible exact Or.inr rfl)
    | split)

private theorem below_part0 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {first later : ExpressionCalls E} (relation : CallsBelow first later) (path : List Nat)
    {τ} (e : RExpr E Γ τ)
    (h : 0 ≤ e.ctorIdx ∧ e.ctorIdx < 12) : Below (run G F n known first path e) (run G F (n + 1) known later path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at h; omega) | (simp only [run])
  all_goals apply Below.withLibraryCalldata
  all_goals expression_below_go relation

private theorem below_part1 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {first later : ExpressionCalls E} (relation : CallsBelow first later) (path : List Nat)
    {τ} (e : RExpr E Γ τ)
    (h : 12 ≤ e.ctorIdx ∧ e.ctorIdx < 24) : Below (run G F n known first path e) (run G F (n + 1) known later path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at h; omega) | (simp only [run])
  all_goals apply Below.withLibraryCalldata
  all_goals expression_below_go relation

private theorem below_part2 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {first later : ExpressionCalls E} (relation : CallsBelow first later) (path : List Nat)
    {τ} (e : RExpr E Γ τ)
    (h : 24 ≤ e.ctorIdx ∧ e.ctorIdx < 36) : Below (run G F n known first path e) (run G F (n + 1) known later path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at h; omega) | (simp only [run])
  all_goals apply Below.withLibraryCalldata
  all_goals expression_below_go relation

private theorem below_part3 (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {first later : ExpressionCalls E} (relation : CallsBelow first later) (path : List Nat)
    {τ} (e : RExpr E Γ τ)
    (h : 36 ≤ e.ctorIdx ∧ e.ctorIdx < 60) : Below (run G F n known first path e) (run G F (n + 1) known later path e) := by
  cases e <;> first | (exfalso; simp only [RExpr.ctorIdx] at h; omega) | (simp only [run])
  all_goals apply Below.withLibraryCalldata
  all_goals expression_below_go relation

/-- The complete open expression layer preserves the all-input full-state
relation. The closed recursive interpreter must still discharge CallsBelow. -/
theorem run_below (G : Glob E) (F : Fr) (n : Nat) (known : Bool)
    {first later : ExpressionCalls E} (relation : CallsBelow first later) (path : List Nat)
    {τ} (e : RExpr E Γ τ) :
    Below (run G F n known first path e) (run G F (n + 1) known later path e) := by
  by_cases h0 : e.ctorIdx < 12
  · exact below_part0 G F n known relation path e (by omega)
  by_cases h1 : e.ctorIdx < 24
  · exact below_part1 G F n known relation path e (by omega)
  by_cases h2 : e.ctorIdx < 36
  · exact below_part2 G F n known relation path e (by omega)
  have h3 : e.ctorIdx < 60 := by cases e <;> simp only [RExpr.ctorIdx] <;> omega
  exact below_part3 G F n known relation path e (by omega)

/-- Complete-expression control using actual legacy callbacks, all plans and
calldata flags. This does not close annotated recursion or prove callee visits. -/
example (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) {τ} (e : RExpr E Γ τ) (state : State E Γ) :
    AM.forget ((run G F n known (legacy G F n plan known) path e).run state) =
      some ((evalE G F (n + 1) e plan known).run state) ∧
    Below (run G F n known (legacy G F n plan known) path e)
      (run G F (n + 1) known (legacy G F (n + 1) plan known) path e) := by
  refine ⟨?_, ?_⟩
  · rw [run_legacy, AM.lift_run, AM.forget_inject]
  · apply run_below
    have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
      cases plan with
      | none => exact belowAtKnown G n
      | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
    constructor
    · intro Γ α p request
      cases request <;> apply Below.lift
      all_goals first
      | exact ih.evalE known F _
      | exact ih.evalArgs known F _
      | exact ih.evalConvArgs known F _
      | exact ih.evalArgsRev known F _
    · intro Γ σ τ p a b; exact Below.lift (ih.evalPair known F a b)
    · intro Γ τ p l; exact Below.lift (ih.evalLoc known F l)
    · intro Γ σs p b args τ; exact Below.lift (ih.evalBuiltin known F b args τ)
    · intro ps p d vs rs; exact Below.lift (ih.callInternal known F d vs rs)
    · intro p a v input static; exact Below.lift (ih.callAddr F a v input static)
    · intro Γ p a v; exact Below.lift (ih.pay known F a v)

end ExpressionStep

namespace BuiltinStep

/-- Atomic post-argument rules preserve every non-timeout result and full state. -/
theorem finish_below (G : Glob E) (F : Fr) (n : Nat) {σs} (b : Builtin)
    (args : RArgs E Γ σs) (vs : RVals E.layout σs) (τ : STy) :
    Solidity.Source.Below (finish G F n b args vs τ) (finish G F (n + 1) b args vs τ) := by
  simp only [finish]
  below_go [convRV_below, bytesOfRV_below]

/-- Callback stability is a recursive induction obligation, not an admission premise. -/
theorem run_below (G : Glob E) (F : Fr) (n : Nat)
    {first later : ArgumentHandler E Γ} (relation : ArgumentStep.HandlerBelow first later)
    (path : List Nat) {σs} (b : Builtin) (args : RArgs E Γ σs) (τ : STy) :
    Below (run G F n first path b args τ) (run G F (n + 1) later path b args τ) := by
  simp only [run]
  split <;> exact Below.bind (relation _ _) (fun vs =>
    Below.lift (finish_below G F n b args vs τ))

end BuiltinStep

namespace PaymentStep

/-- Payment preserves the complete result and state whenever its recursive
argument and address-call computations satisfy the induction relation. -/
theorem run_below {first later : ExpressionCalls E} (relation : ExpressionStep.CallsBelow first later)
    (path : List Nat) (a : RExpr E Γ (.address true)) (v : RExpr E Γ (.int IntTy.u256)) :
    Below (run first path a v) (run later path a v) := by
  simp only [run]
  repeat' first
    | exact relation.arguments _ _
    | exact relation.address _ _ _ _ _
    | (with_reducible exact Below.refl _)
    | apply Below.bind
    | apply Below.sub
    | intro value
    | split

end PaymentStep

namespace AddressStep

/-- Universal recursive entry/environment obligations at all actual call inputs. -/
structure CallsBelow (first later : AddressCalls E) : Prop where
  enter : ∀ p a sender v input static c depth m,
    Below (first.enter p a sender v input static c depth m) (later.enter p a sender v input static c depth m)
  environment : ∀ p depth static, Below (first.environment p depth static) (later.environment p depth static)

theorem run_below (G : Glob E) (F : Fr) (plan : FailureExecution.RuntimePlan)
    {first later : AddressCalls E} (relation : CallsBelow first later)
    (path : List Nat) (a : Roadmap.Address) (v : Roadmap.Word) (input : Roadmap.Bytes) (static : Bool) :
    Below (run G F plan first path a v input static) (run G F plan later path a v input static) := by
  simp only [run, AM.preflight]
  cases plan <;> repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation.enter _ _ _ _ _ _ _ _ _
    | exact relation.environment _ _ _
    | apply Below.bind
    | (with_reducible intro value)
    | split

end AddressStep

namespace EnvironmentStep

theorem run_below (G : Glob E) (plan : FailureExecution.RuntimePlan)
    {first later : AddressCalls E} (relation : AddressStep.CallsBelow first later)
    (path : List Nat) (depth : Nat) (pstatic : Bool) :
    Below (run G plan first path depth pstatic) (run G plan later path depth pstatic) := by
  simp only [run]
  repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation.enter _ _ _ _ _ _ _ _ _
    | exact relation.environment _ _ _
    | apply Below.bind
    | (with_reducible intro value)
    | split

end EnvironmentStep

/-- The legacy runtime callbacks discharge the open obligations for every
runtime plan; this is a comparison control, not annotated-callee reachability. -/
theorem AddressStep.legacy_below (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) :
    AddressStep.CallsBelow (AddressStep.legacy G n plan) (AddressStep.legacy G (n + 1) plan) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  constructor
  · intro p a sender v input static c depth m
    exact Below.lift (ih.enterInstance a sender v input static c depth m)
  · intro p depth static
    exact Below.lift (ih.envLoop depth static)

/-- Exact rich projection and complete-state stability on arbitrary legacy
address-call inputs, including failures and plans. -/
example (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (path : List Nat) (a : Roadmap.Address) (v : Roadmap.Word) (input : Roadmap.Bytes)
    (static : Bool) (state : State E []) :
    AM.forget ((AddressStep.run G F plan (AddressStep.legacy G n plan) path a v input static).run state) =
      some ((callAddr G F (n + 1) a v input static plan).run state) ∧
    Below (AddressStep.run G F plan (AddressStep.legacy G n plan) path a v input static)
      (AddressStep.run G F plan (AddressStep.legacy G (n + 1) plan) path a v input static) := by
  constructor
  · rw [AddressStep.run_legacy, AM.lift_run, AM.forget_inject]
  · exact AddressStep.run_below G F plan (AddressStep.legacy_below G n plan) path a v input static

/-- An actual payment to an empty-world address preserves caller locals and
all state fields while appending precisely the call and answer events. -/
example (G : Glob E) (F : Fr) (a : Roadmap.Address) :
    let G' := { G with callee := fun _ => .answer (.success [0xAA]) }
    let F' := { F with depth := 0, static := false }
    let locals : Locals E.layout [.address true, .int IntTy.u256] :=
      .cons (.address a) (.cons (.int 0 (by decide)) .nil)
    (PaymentStep.run (ExpressionStep.legacy G' F' 3 none true) []
      (.local .here) (.local (.there .here))).run (locals, St.init E) =
      (.ok (.success [0xAA]), (locals, { St.init E with events :=
        [.call a ⟨0, by decide⟩ [] false, .answer (.success [0xAA]) none] })) := by
  rfl

end Solidity.Source.AssumptionV2
