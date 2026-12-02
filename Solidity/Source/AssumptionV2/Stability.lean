import Solidity.Source.AssumptionV2.Recursive
import Solidity.Source.FailureEvaluatorStability

/-! Compositional stability of refusal-aware operations and the closed Source
family. The fieldwise induction below discharges the open callback obligations
for actual execution; whole-program legacy preservation remains separate. -/
namespace Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx} {α : Type}

namespace AM
section CheckRules
variable (evaluate : RExpr E Γ .bool → AM E Γ Bool) (point : Point E Γ)
  (before after : State E Γ)

theorem check_error (why : Halt E)
    (evaluation : (evaluate point.site.guard.expression).run before = (.error why, after)) :
    (check evaluate point).run before = (.error why, after) := by
  simp only [check, ExceptT.run, ExceptT.mk] at *
  rw [evaluation]

end CheckRules
end AM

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

/-- Catch composition requires the handler to preserve timeout. This local
handler property is discharged by actual Source cleanup, never by excluding an
execution or failure path. Refusals bypass the ordinary handler entirely. -/
theorem Below.attempt_bind {β : Type} {first later : AM E Γ α}
    {next next' : Except Solidity.Source.Halt α → AM E Γ β}
    (body : Below first later) (handlers : ∀ r, Below (next r) (next' r))
    (timeout : ∀ state, ((next (.error .timeout)).run state).1 = .error (.source .timeout)) :
    Below (AM.attempt first >>= next) (AM.attempt later >>= next') := by
  intro state
  rw [AM.run_bind, AM.run_bind]
  rcases body state with ht | he
  · left
    rcases h : first.run state with ⟨result, after⟩
    rw [h] at ht
    cases ht
    simp only [AM.attempt, ExceptT.run, ExceptT.mk] at *
    rw [h]
    exact timeout _
  · simp only [AM.attempt, ExceptT.run, ExceptT.mk] at *
    rw [he]
    rcases h : later state with ⟨result, after⟩
    cases result with
    | ok value => exact handlers (.ok value) after
    | error why => cases why with
      | source why => exact handlers (.error why) after
      | refused receipt => exact .inr rfl

theorem Below.frame (plan : FailureExecution.RuntimePlan) {first later : AM E Γ α}
    (relation : Below first later) : Below (AM.frame plan first) (AM.frame plan later) := by
  cases plan with
  | none => exact relation
  | some points =>
    simp only [AM.frame]
    refine Below.bind (Below.refl _) fun _ => ?_
    refine Below.bind (Below.refl _) fun _ => ?_
    refine Below.attempt_bind ?_ (fun _ => Below.refl _) (fun _ => rfl)
    exact Below.bind (Below.refl _) (fun _ => Below.bind relation (fun _ => Below.refl _))

namespace EntryStep

/-- Full-state successor stability at every actual frame and calldata input. -/
theorem run_below (plan : FailureExecution.RuntimePlan)
    {first later : List Nat → Fr → Roadmap.Bytes → AM E [] Roadmap.Bytes}
    (relation : ∀ path frame input, Below (first path frame input) (later path frame input))
    (path : List Nat) (a sender : Roadmap.Address) (v : Roadmap.Word) (input : Roadmap.Bytes)
    (static : Bool) (c : String) (depth : Nat) (m : Nat × Nat × Heap E.layout) :
    Below (run plan first path a sender v input static c depth m)
      (run plan later path a sender v input static c depth m) := by
  simp only [run]
  refine Below.bind (Below.refl _) fun _ => ?_
  exact Below.attempt_bind (Below.frame plan (relation _ _ _)) (fun _ => Below.refl _) (fun _ => rfl)

end EntryStep

namespace DispatchStep
variable {G : Glob E}

/-- Recursive obligations quantify over all inputs and actual body lookups. -/
structure CallsBelow (first later : DispatchCalls G) : Prop where
  expression : ∀ p d {τ} (e : RExpr E [] τ), Below (first.expression p d e) (later.expression p d e)
  internal : ∀ p d {ps} (vs : Vals E.layout ps) rs, Below (first.internal p d vs rs) (later.internal p d vs rs)
  body : ∀ p d b h locals, Below (first.body p d b h locals) (later.body p d b h locals)

local macro "dispatch_below_go" relation:ident : tactic => `(tactic|
  repeat' first
    | (with_reducible exact Below.refl _)
    | exact ($relation).expression _ _ _
    | exact ($relation).internal _ _ _ _
    | exact ($relation).body _ _ _ _ _
    | (with_reducible apply Below.lift
       first
       | with_reducible apply encodeVals_below
       | with_reducible apply getterPath_below
       | with_reducible apply zeroVals_below
       | with_reducible apply bytesOfRV_below)
    | apply Below.bind
    | apply Below.sub
    | (with_reducible intro value)
    | split)

private theorem below_named (F : Fr) (n : Nat) {first later : DispatchCalls G}
    (relation : CallsBelow first later) (path : List Nat) (input : Roadmap.Bytes) (d : Decl)
    (fn : G.pickFn F input = some d) (nonempty : input.isEmpty = false) :
    Below (run G F n first path input) (run G F (n + 1) later path input) := by
  simp only [run, fn, nonempty]
  dispatch_below_go relation

private theorem below_absent (F : Fr) (n : Nat) {first later : DispatchCalls G}
    (relation : CallsBelow first later) (path : List Nat) (input : Roadmap.Bytes)
    (fn : G.pickFn F input = none) :
    Below (run G F n first path input) (run G F (n + 1) later path input) := by
  simp only [run, fn]
  dispatch_below_go relation

private theorem below_empty (F : Fr) (n : Nat) {first later : DispatchCalls G}
    (relation : CallsBelow first later) (path : List Nat) (input : Roadmap.Bytes) (d : Decl)
    (fn : G.pickFn F input = some d) (empty : input.isEmpty = true) :
    Below (run G F n first path input) (run G F (n + 1) later path input) := by
  simp only [run, fn, empty]
  dispatch_below_go relation

theorem run_below (F : Fr) (n : Nat) {first later : DispatchCalls G}
    (relation : CallsBelow first later) (path : List Nat) (input : Roadmap.Bytes) :
    Below (run G F n first path input) (run G F (n + 1) later path input) := by
  cases fn : G.pickFn F input with
  | none => exact below_absent F n relation path input fn
  | some d => cases hi : input.isEmpty with
    | false => exact below_named F n relation path input d fn hi
    | true => exact below_empty F n relation path input d fn hi

end DispatchStep

namespace InternalStep
variable {G : Glob E}

def BodyBelow (first later : BodyCall G) : Prop :=
  ∀ p F known d b h locals, Below (first p F known d b h locals) (later p F known d b h locals)

theorem run_below (F : Fr) (n : Nat) (known : Bool) {first later : BodyCall G}
    (relation : BodyBelow first later) (path : List Nat) (d : Decl)
    {ps : List STy} (vs : Vals E.layout ps) (rs : List STy) :
    Below (run G F n known first path d vs rs) (run G F (n + 1) known later path d vs rs) := by
  simp only [run]
  repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation _ _ _ _ _ _ _
    | (with_reducible exact Below.lift (zeroVals_below n rs))
    | apply Below.bind
    | (with_reducible intro value)
    | split

/-- All plans and calldata flags discharge the open modifier-body obligation. -/
theorem legacy_below (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) :
    BodyBelow (legacy G n plan) (legacy G (n + 1) plan) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  intro p F known d b h locals
  exact Below.lift (ih.runMods known F b b.mods locals)

end InternalStep

private def frameControlPlan : Roadmap.Evm.FailurePoints where
  tx _ := .runs 257 none
  frame _ := none

/-- Actual ordinary frame controls retain full cleanup state for every Source
halt, including timeout, revert and panic; ordinary completion also leaves the frame. -/
example (why : Solidity.Source.Halt) :
    let plan := some frameControlPlan
    let before : State E [] := (.nil, St.init E)
    let after : State E [] := (.nil, { St.init E with resource :=
      (FailureExecution.Cursor.empty.enterFrame frameControlPlan).leaveFrame })
    (AM.frame plan (AM.halt why : AM E [] Unit)).run before = (.error (.source why), after) ∧
    (AM.frame plan (pure 7 : AM E [] Nat)).run before = (.ok 7, after) := by
  exact ⟨rfl, rfl⟩

/-- Primitive frame refusal control, not a closed-callee reachability claim:
an actual mutating Source guard refuses inside the entered resource frame and
retains that interrupted frame plus both exact local/global snapshots. -/
example (G : Glob E) (F : Fr) :
    let guard : Guard E [.bool] := ⟨"frame-control", .assign (.local .here) (.bool false)⟩
    let point : Point E [.bool] := ⟨.items (R := []) (M := false) (k := .body) guard .nil,
      [0], [], G, F, 0, none, some frameControlPlan, true⟩
    let entered := { St.init E with resource := FailureExecution.Cursor.empty.enterFrame frameControlPlan }
    let before : State E [.bool] := (.cons (.bool true) .nil, entered)
    let after : State E [.bool] := (.cons (.bool false) .nil, entered)
    let evaluate := fun e => AM.lift (do
      let .bool value ← getV (← evalE G F 3 e (some frameControlPlan) true)
      pure value)
    (AM.frame (some frameControlPlan) (AM.check evaluate point)).run
      (.cons (.bool true) .nil, St.init E) =
      (.error (.refused ⟨[.bool], point, before, after⟩), after) := by
  rfl

/-- Actual Source body completion through internal lookup, return allocation,
checked-frame entry and modifier/body evaluation; no annotated reachability claim. -/
example (G : Glob E) (F : Fr) (d : Decl) (known : Bool) (state : St E) :
    let body : RBody E := ⟨[], [], false, [], [], .nil, []⟩
    let G' := { G with prog := { G.prog with body := fun _ => some body } }
    (InternalStep.run G' F 2 known (InternalStep.legacy G' 2 none) [] d .nil []).run (.nil, state) =
      (.ok .unit, (.nil, state)) := by
  rfl

/-- Actual instance entry's legacy dispatch obligation holds for all plans,
frames and calldata, including ordinary failure paths. -/
example (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (path : List Nat)
    (a sender : Roadmap.Address) (v : Roadmap.Word) (input : Roadmap.Bytes) (static : Bool)
    (c : String) (depth : Nat) (mark : Nat × Nat × Heap E.layout) :
    Below (EntryStep.run plan (fun _ F input => AM.lift (dispatch G F n input plan))
      path a sender v input static c depth mark)
      (EntryStep.run plan (fun _ F input => AM.lift (dispatch G F (n + 1) input plan))
        path a sender v input static c depth mark) := by
  apply EntryStep.run_below
  intro p F input
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  exact Below.lift (ih.dispatch F input)

namespace LibraryStep

def InternalBelow (first later : LibraryInternal E) : Prop :=
  ∀ p F known d {ps} (values : Vals E.layout ps) rs,
    Below (first p F known d values rs) (later p F known d values rs)

private theorem halt_bind {Γ : RCtx} {α β : Type} (why : Solidity.Source.Halt)
    (next : α → AM E Γ β) : (AM.halt why >>= next) = AM.halt why := rfl

private theorem run_below_none (G : Glob E) (F : Fr) (n : Nat)
    {first later : LibraryInternal E} (relation : InternalBelow first later)
    (path : List Nat) (d : Decl) {ps : List STy} (values : Vals E.layout ps) (rs : List STy) :
    Below (run G F n none first path d values rs) (run G F (n + 1) none later path d values rs) := by
  unfold InternalBelow at relation
  simp only [run, AM.preflight, pure_bind, halt_bind]
  split
  · with_reducible exact Below.refl _
  · split
    · with_reducible exact Below.refl _
    · split
      · with_reducible apply Below.bind (Below.lift (encodeVals_below F n false values.toR))
        with_reducible intro encoded
        with_reducible apply Below.bind (Below.refl _)
        with_reducible intro saved
        with_reducible apply Below.bind (Below.refl _)
        with_reducible intro cleared
        with_reducible exact (Below.attempt_bind (Below.frame _ (relation _ _ _ _ _ _))
          (fun _ => Below.refl _) (fun _ => rfl))
      · with_reducible apply Below.bind (Below.refl _)
        with_reducible intro saved
        with_reducible apply Below.bind (Below.refl _)
        with_reducible intro cleared
        with_reducible exact (Below.attempt_bind (Below.frame _ (relation _ _ _ _ _ _))
          (fun _ => Below.refl _) (fun _ => rfl))

private theorem run_below_some (G : Glob E) (F : Fr) (n : Nat) (points : Roadmap.Evm.FailurePoints)
    {first later : LibraryInternal E} (relation : InternalBelow first later)
    (path : List Nat) (d : Decl) {ps : List STy} (values : Vals E.layout ps) (rs : List STy) :
    Below (run G F n (some points) first path d values rs) (run G F (n + 1) (some points) later path d values rs) := by
  unfold InternalBelow at relation
  simp only [run, AM.preflight, pure_bind, halt_bind]
  with_reducible apply Below.bind (Below.refl _)
  with_reducible intro checked
  split
  · with_reducible exact Below.refl _
  · split
    · with_reducible exact Below.refl _
    · split
      · with_reducible apply Below.bind (Below.lift (encodeVals_below F n false values.toR))
        with_reducible intro encoded
        with_reducible apply Below.bind (Below.refl _)
        with_reducible intro saved
        with_reducible apply Below.bind (Below.refl _)
        with_reducible intro cleared
        with_reducible exact (Below.attempt_bind (Below.frame _ (relation _ _ _ _ _ _))
          (fun _ => Below.refl _) (fun _ => rfl))
      · with_reducible apply Below.bind (Below.refl _)
        with_reducible intro saved
        with_reducible apply Below.bind (Below.refl _)
        with_reducible intro cleared
        with_reducible exact (Below.attempt_bind (Below.frame _ (relation _ _ _ _ _ _))
          (fun _ => Below.refl _) (fun _ => rfl))

theorem run_below (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    {first later : LibraryInternal E} (relation : InternalBelow first later)
    (path : List Nat) (d : Decl) {ps : List STy} (values : Vals E.layout ps) (rs : List STy) :
    Below (run G F n plan first path d values rs) (run G F (n + 1) plan later path d values rs) := by
  cases plan with
  | none => exact run_below_none G F n relation path d values rs
  | some points => exact run_below_some G F n points relation path d values rs

theorem legacy_below (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) :
    InternalBelow (legacy G n plan) (legacy G (n + 1) plan) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  intro p F known d ps values rs
  exact Below.lift (ih.callInternal known F d values rs)

end LibraryStep

namespace PlaceholderStep

def ResumeBelow (first later : Resume E) : Prop :=
  ∀ ph locals, Below (first ph locals) (later ph locals)

theorem run_below (pipeline : Roadmap.Pipeline) (n : Nat) {first later : Resume E}
    (relation : ResumeBelow first later) (ph : Option (Continuation E)) (locals : Locals E.layout Γ) :
    Below (run pipeline n first ph locals) (run pipeline (n + 1) later ph locals) := by
  cases ph <;> simp only [run]
  all_goals repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation _ _
    | (with_reducible apply Below.lift; with_reducible apply zeroInner_below)
    | apply Below.bind
    | (with_reducible intro value)
    | split

theorem legacy_below (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) : ResumeBelow (legacy G F n plan known) (legacy G F (n + 1) plan known) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  intro ph locals
  exact Below.lift (ih.runMods known F ph.body ph.rest locals)

end PlaceholderStep

namespace ModifierStep

structure CallsBelow (first later : ModifierCalls E) : Prop where
  arguments : ∀ {Γ τs} path (args : RConvArgs E Γ τs),
    Below (first.arguments path args) (later.arguments path args)
  items : ∀ {R M k Γ Δ} path calls nps ph (items : Items E R M k Γ Δ) locals,
    Below (first.items path calls nps ph items locals) (later.items path calls nps ph items locals)

theorem run_below (G : Glob E) (F : Fr) (program : Program G.prog)
    {first later : ModifierCalls E} (relation : CallsBelow first later)
    (b : RBody E) (decorated : Body b) (mods : List (RModInv E b.locals))
    (locals : Locals E.layout b.locals) (bodyPath modsPath : List Nat) (calls : List Decl) :
    Below (run G F program first b decorated mods locals bodyPath modsPath calls)
      (run G F program later b decorated mods locals bodyPath modsPath calls) := by
  cases mods <;> simp only [run]
  all_goals repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation.items _ _ _ _ _ _
    | exact Below.sub _ (relation.arguments _ _)
    | (refine Below.attempt_bind (relation.items _ _ _ _ _ _)
        (fun _ => Below.refl _) (fun _ => rfl))
    | apply Below.bind
    | (with_reducible intro value)
    | split

theorem legacy_below (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan)
    (known : Bool) : CallsBelow (legacy G F n plan known) (legacy G F (n + 1) plan known) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  constructor
  · intro Γ τs path args
    exact Below.lift (ih.evalConvArgs known F args)
  · intro R M k Γ Δ path calls nps ph items locals
    exact Below.lift (ih.execItems known F nps (ph.map Continuation.erase) items.erase locals)

end ModifierStep

/-- Actual old library entry completes through lookup and restores its heap. -/
example (G : Glob E) (F : Fr) (d : Decl) (state : St E) :
    let body : RBody E := ⟨[], [], false, [], [], .nil, []⟩
    let G' := { G with prog := { G.prog with body := fun _ => some body } }
    (LibraryStep.run G' { F with depth := 0 } 4 none (LibraryStep.legacy G' 4 none)
      [] d .nil []).run (.nil, state) = (.ok (.ok .nil), (.nil, state)) := by
  rfl

/-- A retained placeholder body need not be found in the program. Legacy resumes
current function locals; viaIR zeros the retained return prefix first. -/
example (G : Glob E) (F : Fr) (known : Bool) :
    let body : RBody E := ⟨[], [.bool], false, [.bool], [.bool], .nil, []⟩
    let ph : Solidity.Source.Ph E := ⟨body, [], .cons (.bool true) .nil⟩
    let cont := Continuation.ofSource ph [5] [6] []
    let state := { St.init E with fnLocals := ⟨[.bool], .cons (.bool true) .nil⟩ }
    (PlaceholderStep.run .legacy 5 (PlaceholderStep.legacy G F 5 none known)
      (some cont) (Locals.nil : Locals E.layout [])).run (.nil, state) =
      (.ok (.normal .nil), (.nil, state)) := by
  rfl

example (G : Glob E) (F : Fr) (known : Bool) :
    let body : RBody E := ⟨[], [.bool], false, [.bool], [.bool], .nil, []⟩
    let ph : Solidity.Source.Ph E := ⟨body, [], .cons (.bool true) .nil⟩
    let cont := Continuation.ofSource ph [5] [6] []
    let state := { St.init E with fnLocals := ⟨[.bool], .cons (.bool true) .nil⟩ }
    (PlaceholderStep.run .viaIR 5 (PlaceholderStep.legacy G F 5 none known)
      (some cont) (Locals.nil : Locals E.layout [])).run (.nil, state) =
      (.ok (.normal .nil), (.nil, { state with fnLocals := ⟨[.bool], .cons (.bool false) .nil⟩ })) := by
  rfl

namespace BlockCalls

structure CallsBelow (first later : BlockCalls E) : Prop where
  expression : ∀ {Γ τ} F path calls (e : RExpr E Γ τ),
    Below (first.expression F path calls e) (later.expression F path calls e)
  statement : ∀ {R M k Γ Δ} F path calls nps ph (s : Stmt E R M k Γ Δ) locals,
    Below (first.statement F path calls nps ph s locals) (later.statement F path calls nps ph s locals)

theorem boolean_below {first later : BlockCalls E} (relation : CallsBelow first later)
    (F : Fr) (path : List Nat) (calls : List Decl) (e : RExpr E Γ .bool) :
    Below (boolean first F path calls e) (boolean later F path calls e) :=
  Below.bind (relation.expression _ _ _ _) (fun _ => Below.refl _)

theorem legacy_below (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    CallsBelow (legacy G n plan known) (legacy G (n + 1) plan known) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  constructor
  · intro Γ τ F path calls e
    exact Below.lift (ih.evalE known F e)
  · intro R M k Γ Δ F path calls nps ph s locals
    exact Below.lift (ih.execS known F nps (ph.map Continuation.erase) s.erase locals)

end BlockCalls

namespace ItemsStep
variable {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}

structure CallsBelow (first later : ItemsCalls E) : Prop extends
    BlockCalls.CallsBelow first.toBlockCalls later.toBlockCalls where
  items : ∀ {R M k Γ Δ} F path calls nps ph (items : Items E R M k Γ Δ) locals,
    Below (first.items F path calls nps ph items locals) (later.items F path calls nps ph items locals)

theorem stmt_below {first later : ItemsCalls E} (relation : CallsBelow first later)
    (F : Fr) (nps : Nat) (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (s : Stmt E R M k Γ Δ) (rest : Items E R M k Δ Θ) (locals : Locals E.layout Γ) :
    Below (stmt first F nps ph path calls s rest locals) (stmt later F nps ph path calls s rest locals) := by
  simp only [stmt]
  repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation.statement _ _ _ _ _ _ _
    | exact relation.items _ _ _ _ _ _ _
    | apply Below.bind
    | (with_reducible intro value)
    | split

theorem unchecked_below {first later : ItemsCalls E} (relation : CallsBelow first later)
    (F : Fr) (nps : Nat) (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    {lp : Bool} (inner : Items E R M ⟨lp, true⟩ Γ Δ) (rest : Items E R M ⟨lp, false⟩ Γ Θ)
    (locals : Locals E.layout Γ) :
    Below (unchecked first F nps ph path calls inner rest locals)
      (unchecked later F nps ph path calls inner rest locals) := by
  simp only [unchecked]
  repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation.items _ _ _ _ _ _ _
    | apply Below.bind
    | (with_reducible intro value)
    | split

theorem run_below {first later : ItemsCalls E} (relation : CallsBelow first later)
    (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) (calls : List Decl)
    (items : Items E R M k Γ Δ) (locals : Locals E.layout Γ) :
    Below (run G F nps ph plan known first path calls items locals)
      (run G F nps ph plan known later path calls items locals) := by
  cases items with
  | legacy old =>
    cases old with
    | nil => exact Below.refl _
    | stmt s rest => exact stmt_below relation _ _ _ _ _ _ _ _
    | unchecked inner rest => exact unchecked_below relation _ _ _ _ _ _ _ _
  | nil => exact Below.refl _
  | stmt s rest => exact stmt_below relation _ _ _ _ _ _ _ _
  | unchecked inner rest => exact unchecked_below relation _ _ _ _ _ _ _ _
  | assume guard next =>
    simp only [run]
    apply Below.bind
    · apply Below.sub
      apply Below.check
      exact BlockCalls.boolean_below relation.toCallsBelow _ _ _ _
    · intro after
      exact relation.items _ _ _ _ _ _ _

theorem legacy_below (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    CallsBelow (legacy G n plan known) (legacy G (n + 1) plan known) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  refine ⟨BlockCalls.legacy_below G n plan known, ?_⟩
  intro R M k Γ Δ F path calls nps ph items locals
  exact Below.lift (ih.execItems known F nps (ph.map Continuation.erase) items.erase locals)

end ItemsStep

namespace ForStep
variable {R : List STy} {M u : Bool} {Γ Δ : RCtx}

structure CallsBelow (first later : ForCalls E) : Prop extends
    BlockCalls.CallsBelow first.toBlockCalls later.toBlockCalls where
  loop : ∀ {R M u Γ Δ} F path calls nps ph cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ) locals,
    Below (first.loop F path calls nps ph cond post body locals)
      (later.loop F path calls nps ph cond post body locals)

theorem run_below {first later : ForCalls E} (relation : CallsBelow first later)
    (F : Fr) (nps : Nat) (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
    (cond : ROptBool E Γ) (post : ROptExpr E Γ) (body : Stmt E R M ⟨true, u⟩ Γ Δ)
    (locals : Locals E.layout Γ) :
    Below (run first F nps ph path calls cond post body locals)
      (run later F nps ph path calls cond post body locals) := by
  simp only [run]
  repeat' first
    | (with_reducible exact Below.refl _)
    | exact Below.sub _ (relation.expression _ _ _ _)
    | exact relation.statement _ _ _ _ _ _ _
    | exact relation.loop _ _ _ _ _ _ _ _ _
    | apply Below.bind
    | (with_reducible intro value)
    | split

theorem legacy_below (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    CallsBelow (legacy G n plan known) (legacy G (n + 1) plan known) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  refine ⟨BlockCalls.legacy_below G n plan known, ?_⟩
  intro R M u Γ Δ F path calls nps ph cond post body locals
  exact Below.lift (ih.forIter known F nps (ph.map Continuation.erase) cond post body.erase locals)

end ForStep

/-- The item step computes the reached site itself. The actual Source guard
mutates its local before refusing; the receipt survives outer-local unwinding. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"item-mutation", .assign (.local .here) (.bool false)⟩
    let next : Items E [] false .body [.bool] [.bool] := .nil
    let point : Point E [.bool] := ⟨.items guard next, [4], [], G, F, 0, none, none, true⟩
    let before : State E [.bool] := (.cons (.bool true) .nil, state)
    let after : State E [.bool] := (.cons (.bool false) .nil, state)
    (ItemsStep.run G F 0 none none true (ItemsStep.legacy G 3 none true)
      [4] [] (.assume guard next) before.1).run (.nil, state) =
      (.error (.refused ⟨[.bool], point, before, after⟩), (.nil, state)) := by
  rfl

/-- A true guard forwards changed locals to the real Source continuation. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"item-true", .assign (.local .here) (.bool true)⟩
    let next : Items E [] false .body [.bool] [.bool] := .nil
    (ItemsStep.run G F 0 none none true (ItemsStep.legacy G 3 none true)
      [4] [] (.assume guard next) (.cons (.bool false) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) := by
  rfl

/-- Insufficient predecessor fuel is ordinary timeout, not assumption refusal. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let items : Items E [] false .body [] [] := .assume ⟨"fuel", .bool false⟩ .nil
    (ItemsStep.run G F 0 none none true (ItemsStep.legacy G 0 none true)
      [] [] items .nil).run (.nil, state) = (.error (.source .timeout), (.nil, state)) := by
  rfl

/-- An admitted resolved expression's ordinary failure remains distinct. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let items : Items E [] false .body [] [] := .assume ⟨"stuck", .unary .neg (.bool true)⟩ .nil
    (ItemsStep.run G F 0 none none true (ItemsStep.legacy G 2 none true)
      [] [] items .nil).run (.nil, state) =
      (.error (.source (.stuck "boolean unary")), (.nil, state)) := by
  rfl

/-- Exact legacy full-result projection, with arbitrary locals, plans and placeholders. -/
example (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) {R M k Γ Δ}
    (items : RItems E R M k Γ Δ) (locals : Locals E.layout Γ) (state : State E []) :
    (ItemsStep.run G F nps ph plan known (ItemsStep.legacy G n plan known) [] []
      (.legacy items) locals).run state =
      AM.inject ((execItems G F (n + 1) nps (ph.map Continuation.erase) items locals plan known).run state) := by
  rw [ItemsStep.run_legacy]
  rfl

/-- Actual legacy iteration runs the post mutation before checking the next
condition. This is a loop-order control, not annotated whole-family reachability. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let body : RStmt E [] false ⟨true, false⟩ [.bool] [.bool] := .expr (.bool true)
    (ForStep.run (ForStep.legacy G 4 none true) F 0 none [2] []
      (.some (.local .here)) (.some (.assign (.local .here) (.bool false)))
      (.legacy body) (.cons (.bool true) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool false) .nil)), (.nil, state)) := by
  dsimp only
  rw [ForStep.run_legacy]
  rfl

/-- Break bypasses the post mutation and preserves its current loop locals. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let body : RStmt E [] false ⟨true, false⟩ [.bool] [.bool] := .brk
    (ForStep.run (ForStep.legacy G 2 none true) F 0 none [2] [] .none
      (.some (.assign (.local .here) (.bool false))) (.legacy body)
      (.cons (.bool true) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) := by
  dsimp only
  rw [ForStep.run_legacy]
  rfl

/-- Primitive control only: actual Source assignment mutates the guard local;
refusal retains both snapshots through a catch boundary and local unwinding. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"assign-false", .assign (.local .here) (.bool false)⟩
    let point : Point E [.bool] :=
      ⟨.items (R := []) (M := false) (k := .body) guard .nil, [], [], G, F, 0, none, none, true⟩
    let evaluate := fun e => AM.lift (do
      let .bool value ← getV (← evalE G F 3 e)
      pure value)
    let before : State E [.bool] := (.cons (.bool true) .nil, state)
    let after : State E [.bool] := (.cons (.bool false) .nil, state)
    (AM.attempt (AM.sub before.1 (AM.check evaluate point)) : AM E [] _).run (.nil, state) =
      (.error (.refused ⟨[.bool], point, before, after⟩), (.nil, state)) := by
  rfl

/-- Whole-result compatibility through composed ordinary failure boundaries,
including arbitrary legacy actions, runtime plans, calldata knowledge and states. -/
example {E Γ Δ α β} (plan : FailureExecution.RuntimePlan) (known : Bool) (ty : STy)
    (locals : Locals E.layout Δ) (first : Solidity.Source.EM E Δ α)
    (next : α → Solidity.Source.EM E Δ β) (state : State E Γ) :
    AM.forget ((AM.preflight plan (AM.withLibraryCalldata known ty
      (AM.attempt (AM.sub locals (AM.lift first >>= fun v => AM.lift (next v)))))).run state) =
    some ((FailureExecution.preflight plan (Solidity.Source.withLibraryCalldata known ty
      (Solidity.Source.EM.attempt (Solidity.Source.EM.sub locals (first >>= next))))).run state) := by
  rw [← AM.lift_bind, ← AM.lift_sub, ← AM.lift_attempt,
    ← AM.lift_withLibraryCalldata, ← AM.lift_preflight, AM.lift_run, AM.forget_inject]

namespace ArgumentStep
variable {E : Env} {Γ : RCtx}

/-- Concrete order control: both operands mutate the same Source local. The
final locals distinguish legacy right-first from viaIR left-first; the returned
pair remains in syntactic operand order. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let h : ArgumentHandler E [.bool] := legacyHandler G F 3 none true
    let a : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let b : RExpr E [.bool] .bool := .assign (.local .here) (.bool false)
    (pair .legacy h [] a b).run (.cons (.bool false) .nil, state) =
      (.ok (.val (.bool true), .val (.bool false)), (.cons (.bool true) .nil, state)) ∧
    (pair .viaIR h [] a b).run (.cons (.bool false) .nil, state) =
      (.ok (.val (.bool true), .val (.bool false)), (.cons (.bool false) .nil, state)) := by
  exact ⟨rfl, rfl⟩

/-- Open-handler refusal control, not a whole-program reachability claim. The
handler checks an actual state-mutating Source guard at the requested path.
Only the first requested operand handler runs, with exact before/after refusal
snapshots; this control does not evaluate the requested operand expression. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"operand-visit", .assign (.local .here) (.bool false)⟩
    let point := fun path => (⟨.items (R := []) (M := false) (k := .body) guard .nil,
      path, [], G, F, 0, none, none, true⟩ : Point E [.bool])
    let before : State E [.bool] := (.cons (.bool true) .nil, state)
    let after : State E [.bool] := (.cons (.bool false) .nil, state)
    let h : ArgumentHandler E [.bool] := fun path _ => do
      AM.check (fun e => AM.lift (do let .bool v ← getV (← evalE G F 3 e); pure v)) (point path)
      AM.halt .timeout
    (pair .legacy h [7] (.bool true) (.bool true)).run before =
      (.error (.refused ⟨[.bool], point [7, 1], before, after⟩), after) ∧
    (pair .viaIR h [7] (.bool true) (.bool true)).run before =
      (.error (.refused ⟨[.bool], point [7, 0], before, after⟩), after) := by
  exact ⟨rfl, rfl⟩

/-- Ordinary failure and insufficient-fuel handlers cannot become refusals;
empty argument lists complete without consulting the handler. -/
example {E Γ} (state : State E Γ) (why : Solidity.Source.Halt) (e : RExpr E Γ .bool) :
    let h : ArgumentHandler E Γ := fun _ _ => AM.halt why
    (args h [] .nil).run state = (.ok .nil, state) ∧
    (args h [] (.cons e .nil)).run state = (.error (.source why), state) := by
  exact ⟨rfl, rfl⟩

end ArgumentStep

namespace BuiltinStep
variable {E : Env} {Γ : RCtx}
open Solidity.Source.EM Solidity.Roadmap

/-- Actual argument mutation precedes builtin completion or ordinary panic.
These controls use the real predecessor evaluator, not a synthetic callback. -/
example {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let h : ArgumentHandler E [.bool] := ArgumentStep.legacyHandler G F 6 none true
    let yes : RArgs E [.bool] [.bool] := .cons (.assign (.local .here) (.bool true)) .nil
    let no : RArgs E [.bool] [.bool] := .cons (.assign (.local .here) (.bool false)) .nil
    (run G F 6 h [] .assert yes (.tuple [])).run (.cons (.bool false) .nil, state) =
      (.ok .unit, (.cons (.bool true) .nil, state)) ∧
    (run G F 6 h [] .assert no (.tuple [])).run (.cons (.bool true) .nil, state) =
      (.error (.source (.revert (panicData .assert))), (.cons (.bool false) .nil, state)) := by
  exact ⟨rfl, rfl⟩

/-- Insufficient argument fuel and ordinary revert retain their exact state;
no ordinary failure is reclassified as assumption refusal. -/
example {E : Env} (G : Glob E) (F : Fr) (state : State E Γ) :
    (run G F 0 (ArgumentStep.legacyHandler G F 0 none true) [] .assert
      (.cons (.bool true) .nil) (.tuple [])).run state = (.error (.source .timeout), state) ∧
    (run G F 1 (ArgumentStep.legacyHandler G F 1 none true) [] .revert .nil
      (.tuple [])).run state = (.error (.source (.revert [])), state) := by
  exact ⟨rfl, rfl⟩

end BuiltinStep

namespace StatementStep
variable {R : List STy} {M : Bool} {k : SCtx} {Γ Δ : RCtx}

structure CallsBelow (first later : StatementCalls E) : Prop extends
    toItemsBelow : ItemsStep.CallsBelow first.toItemsCalls later.toItemsCalls where
  loop : ∀ {R M u Γ Δ} F path calls nps ph cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ) locals,
    Below (first.loop F path calls nps ph cond post body locals) (later.loop F path calls nps ph cond post body locals)
  converted : ∀ {Γ ps} F path calls (args : RConvArgs E Γ ps),
    Below (first.converted F path calls args) (later.converted F path calls args)
  library : ∀ F path calls decl {ps} (values : Vals E.layout ps) rs,
    Below (first.library F path calls decl values rs) (later.library F path calls decl values rs)
  address : ∀ F path calls a value input static,
    Below (first.address F path calls a value input static) (later.address F path calls a value input static)
  resume : ∀ F, PlaceholderStep.ResumeBelow (first.resume F) (later.resume F)

theorem old_below (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    {first later : StatementCalls E} (relation : CallsBelow first later) (path : List Nat) (calls : List Decl)
    (s : RStmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    Below (old G F n nps ph first path calls s locals) (old G F (n + 1) nps ph later path calls s locals) := by
  cases s
  case placeholder h =>
    cases h
    exact PlaceholderStep.run_below G.pipeline n (relation.resume F) ph locals
  all_goals simp only [old, block, branch, whileLoop, doWhile, forLoop, tryLibrary, tryCall, AM.lift_bind]
  all_goals repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation.expression _ _ _ _
    | exact relation.statement _ _ _ _ _ _ _
    | exact relation.items _ _ _ _ _ _ _
    | exact relation.loop _ _ _ _ _ _ _ _ _
    | exact relation.converted _ _ _ _
    | exact relation.library _ _ _ _ _ _
    | exact relation.address _ _ _ _ _ _ _
    | (with_reducible apply Below.lift; with_reducible apply zeroVal_below)
    | (with_reducible apply Below.lift; with_reducible apply convRV_below)
    | (with_reducible apply Below.lift; with_reducible apply pushVals_below)
    | (with_reducible apply Below.lift; with_reducible apply encodeVals_below)
    | apply Below.sub
    | apply Below.bind
    | (with_reducible intro value)
    | split

theorem run_below (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) {first later : StatementCalls E}
    (relation : CallsBelow first later) (path : List Nat) (calls : List Decl)
    (s : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    Below (run G F n nps ph plan known first path calls s locals)
      (run G F (n + 1) nps ph plan known later path calls s locals) := by
  cases s
  case legacy s => exact old_below G F n nps ph relation path calls s locals
  case assume guard next =>
    simp only [run]
    apply Below.bind
    · apply Below.sub
      apply Below.check
      exact BlockCalls.boolean_below relation.toItemsBelow.toCallsBelow F (path ++ [0]) calls guard.expression
    · intro after
      exact relation.statement _ _ _ _ _ _ _
  all_goals simp only [run, block, branch, whileLoop, doWhile, forLoop, tryLibrary, tryCall, AM.lift_bind]
  all_goals repeat' first
    | (with_reducible exact Below.refl _)
    | exact relation.expression _ _ _ _
    | exact relation.statement _ _ _ _ _ _ _
    | exact relation.items _ _ _ _ _ _ _
    | exact relation.loop _ _ _ _ _ _ _ _ _
    | exact relation.converted _ _ _ _
    | exact relation.library _ _ _ _ _ _
    | exact relation.address _ _ _ _ _ _ _
    | (with_reducible apply Below.lift; with_reducible apply encodeVals_below)
    | apply Below.sub
    | apply Below.bind
    | (with_reducible intro value)
    | split

theorem legacy_below (G : Glob E) (n : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    CallsBelow (legacy G n plan known) (legacy G (n + 1) plan known) := by
  have ih : HorizonAt (@Solidity.Source.Below E) G n plan := by
    cases plan with
    | none => exact belowAtKnown G n
    | some points => exact FailureExecution.PlannedBelow.belowAtKnown G points n
  refine ⟨ItemsStep.legacy_below G n plan known, ?_, ?_, ?_, ?_, ?_⟩
  · intro R M u Γ Δ F path calls nps ph cond post body locals
    exact Below.lift (ih.forIter known F nps (ph.map Continuation.erase) cond post body.erase locals)
  · intro Γ ps F path calls args
    exact Below.lift (ih.evalConvArgs known F args)
  · intro F path calls decl ps values rs
    exact Below.lift (ih.callLibrary F decl values rs)
  · intro F path calls a value input static
    exact Below.lift (ih.callAddr F a value input static)
  · intro F
    exact PlaceholderStep.legacy_below G F n plan known

/-- The statement constructor computes the receipt, including changed guard locals. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"statement-false", .assign (.local .here) (.bool false)⟩
    let next : Stmt E [] false .body [.bool] [.bool] := .legacy .skip
    let point : Point E [.bool] := ⟨.statement guard next, [9], [], G, F, 0, none, none, true⟩
    let before : State E [.bool] := (.cons (.bool true) .nil, state)
    let after : State E [.bool] := (.cons (.bool false) .nil, state)
    (run G F 3 0 none none true (legacy G 3 none true) [9] [] (.assume guard next) before.1).run (.nil, state) =
      (.error (.refused ⟨[.bool], point, before, after⟩), (.nil, state)) := by rfl

example (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"statement-true", .assign (.local .here) (.bool true)⟩
    let next : Stmt E [] false .body [.bool] [.bool] := .legacy .skip
    (run G F 3 0 none none true (legacy G 3 none true) [9] [] (.assume guard next)
      (.cons (.bool false) .nil)).run (.nil, state) =
      (.ok (.normal (.cons (.bool true) .nil)), (.nil, state)) := by rfl

/-- Insufficient guard fuel remains timeout, and an admitted ill-operation
remains stuck rather than becoming an assumption refusal. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let next : Stmt E [] false .body [] [] := .legacy .skip
    (run G F 0 0 none none true (legacy G 0 none true) [] []
      (.assume ⟨"fuel", .bool false⟩ next) .nil).run (.nil, state) =
      (.error (.source .timeout), (.nil, state)) ∧
    (run G F 2 0 none none true (legacy G 2 none true) [] []
      (.assume ⟨"stuck", .unary .neg (.bool true)⟩ next) .nil).run (.nil, state) =
      (.error (.source (.stuck "boolean unary")), (.nil, state)) := by exact ⟨rfl, rfl⟩

/-- Real legacy assert/revert expressions retain their distinct ordinary bytes. -/
example (G : Glob E) (F : Fr) (state : St E) :
    let panic : Stmt E [] false .body [] [] := .legacy (.expr (.builtin .assert (.cons (.bool false) .nil) rfl))
    let revert : Stmt E [] false .body [] [] := .legacy (.expr (.builtin .revert .nil rfl))
    (run G F 8 0 none none true (legacy G 8 none true) [] [] panic .nil).run (.nil, state) =
      (.error (.source (.revert (panicData .assert))), (.nil, state)) ∧
    (run G F 8 0 none none true (legacy G 8 none true) [] [] revert .nil).run (.nil, state) =
      (.error (.source (.revert [])), (.nil, state)) := by exact ⟨rfl, rfl⟩

example (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (s : RStmt E R M k Γ Δ)
    (locals : Locals E.layout Γ) (state : State E []) :
    (run G F n nps ph plan known (legacy G n plan known) [] [] (.legacy s) locals).run state =
      AM.inject ((execS G F (n + 1) nps (ph.map Continuation.erase) s locals plan known).run state) := by
  rw [run_legacy]; rfl

/-- A discharged comparison-family control, not the closed decorated family. -/
example (G : Glob E) (F : Fr) (n nps : Nat) (ph : Option (Continuation E))
    (plan : FailureExecution.RuntimePlan) (known : Bool) (s : Stmt E R M k Γ Δ) (locals : Locals E.layout Γ) :
    Below (run G F n nps ph plan known (legacy G n plan known) [] [] s locals)
      (run G F (n + 1) nps ph plan known (legacy G (n + 1) plan known) [] [] s locals) :=
  run_below G F n nps ph plan known (legacy_below G n plan known) [] [] s locals

end StatementStep

/-- Fieldwise stability over every typed input, including arbitrary decorations
and retained continuations. This is discharged for the actual family below. -/
structure FamilyBelow (first later : Family E) : Prop where
  expression : ∀ {Γ τ} F known path calls (e : RExpr E Γ τ), Below (first.expression F known path calls e) (later.expression F known path calls e)
  pair : ∀ {Γ σ τ} F known path calls (a : RExpr E Γ σ) (b : RExpr E Γ τ), Below (first.pair F known path calls a b) (later.pair F known path calls a b)
  args : ∀ {Γ τs} F known path calls (es : RArgs E Γ τs), Below (first.args F known path calls es) (later.args F known path calls es)
  converted : ∀ {Γ τs} F known path calls (es : RConvArgs E Γ τs), Below (first.converted F known path calls es) (later.converted F known path calls es)
  reversed : ∀ {Γ τs} F known path calls (es : RArgs E Γ τs), Below (first.reversed F known path calls es) (later.reversed F known path calls es)
  location : ∀ {Γ τ} F known path calls (l : RLVal E Γ τ), Below (first.location F known path calls l) (later.location F known path calls l)
  builtin : ∀ {Γ σs} F known path calls b (args : RArgs E Γ σs) τ, Below (first.builtin F known path calls b args τ) (later.builtin F known path calls b args τ)
  pay : ∀ {Γ} F known path calls (a : RExpr E Γ (.address true)) value, Below (first.pay F known path calls a value) (later.pay F known path calls a value)
  statement : ∀ {R M k Γ Δ} F known path calls nps ph (s : Stmt E R M k Γ Δ) locals, Below (first.statement F known path calls nps ph s locals) (later.statement F known path calls nps ph s locals)
  items : ∀ {R M k Γ Δ} F known path calls nps ph (s : Items E R M k Γ Δ) locals, Below (first.items F known path calls nps ph s locals) (later.items F known path calls nps ph s locals)
  loop : ∀ {R M u Γ Δ} F known path calls nps ph cond post (body : Stmt E R M ⟨true, u⟩ Γ Δ) locals, Below (first.loop F known path calls nps ph cond post body locals) (later.loop F known path calls nps ph cond post body locals)
  modifiers : ∀ F known b decorated mods locals bodyPath modsPath calls, Below (first.modifiers F known b decorated mods locals bodyPath modsPath calls) (later.modifiers F known b decorated mods locals bodyPath modsPath calls)
  internal : ∀ {ps} F known path calls d (values : Vals E.layout ps) rs, Below (first.internal F known path calls d values rs) (later.internal F known path calls d values rs)
  library : ∀ {ps} F path calls d (values : Vals E.layout ps) rs, Below (first.library F path calls d values rs) (later.library F path calls d values rs)
  address : ∀ F path calls a value input static, Below (first.address F path calls a value input static) (later.address F path calls a value input static)
  entry : ∀ path calls a sender value input static c depth saved, Below (first.entry path calls a sender value input static c depth saved) (later.entry path calls a sender value input static c depth saved)
  environment : ∀ path calls depth static, Below (first.environment path calls depth static) (later.environment path calls depth static)
  dispatch : ∀ F path calls input, Below (first.dispatch F path calls input) (later.dispatch F path calls input)

namespace FamilyBelow
variable {first later : Family E}

theorem arguments (r : FamilyBelow first later) (F : Fr) (known : Bool) (calls : List Decl) {Γ : RCtx} :
    ArgumentStep.HandlerBelow (first.arguments F known calls (Γ := Γ)) (later.arguments F known calls) := by
  intro α path request
  cases request <;> first | exact r.expression _ _ _ _ _ | exact r.args _ _ _ _ _ | exact r.converted _ _ _ _ _ | exact r.reversed _ _ _ _ _

theorem expressionCalls (r : FamilyBelow first later) (F : Fr) (known : Bool) (calls : List Decl) :
    ExpressionStep.CallsBelow (first.expressionCalls F known calls) (later.expressionCalls F known calls) where
  arguments := r.arguments F known calls
  pair path a b := r.pair F known path calls a b
  location path l := r.location F known path calls l
  builtin path b args τ := r.builtin F known path calls b args τ
  internal path d values rs := r.internal F known path calls d values rs
  address path a value input static := r.address F path calls a value input static
  pay path a value := r.pay F known path calls a value

theorem blockCalls (r : FamilyBelow first later) (known : Bool) : BlockCalls.CallsBelow (first.blockCalls known) (later.blockCalls known) where
  expression F path calls e := r.expression F known path calls e
  statement F path calls nps ph s locals := r.statement F known path calls nps ph s locals

theorem itemsCalls (r : FamilyBelow first later) (known : Bool) : ItemsStep.CallsBelow (first.itemsCalls known) (later.itemsCalls known) where
  toCallsBelow := r.blockCalls known
  items F path calls nps ph s locals := r.items F known path calls nps ph s locals

theorem forCalls (r : FamilyBelow first later) (known : Bool) : ForStep.CallsBelow (first.forCalls known) (later.forCalls known) where
  toCallsBelow := r.blockCalls known
  loop F path calls nps ph cond post body locals := r.loop F known path calls nps ph cond post body locals

theorem statementCalls (r : FamilyBelow first later) (known : Bool) : StatementStep.CallsBelow (first.statementCalls known) (later.statementCalls known) where
  toItemsBelow := r.itemsCalls known
  loop F path calls nps ph cond post body locals := r.loop F known path calls nps ph cond post body locals
  converted F path calls args := r.converted F known path calls args
  library F path calls d _ values rs := r.library F path calls d values rs
  address F path calls a value input static := r.address F path calls a value input static
  resume F := fun cont locals => r.modifiers F known cont.body cont.decorated cont.rest locals cont.bodyPath cont.modsPath cont.calls

theorem modifierCalls (r : FamilyBelow first later) (F : Fr) (known : Bool) (calls : List Decl) :
    ModifierStep.CallsBelow (first.modifierCalls F known calls) (later.modifierCalls F known calls) where
  arguments path args := r.converted F known path calls args
  items path active nps ph s locals := r.items F known path active nps ph s locals

theorem bodyCall (r : FamilyBelow first later) (G : Glob E) (program : Program G.prog) (calls : List Decl) :
    InternalStep.BodyBelow (first.bodyCall G program calls) (later.bodyCall G program calls) :=
  fun path F known d b found locals => r.modifiers F known b (program.body d b found) b.mods locals (path ++ [0]) (path ++ [1]) (calls ++ [d])

theorem addressCalls (r : FamilyBelow first later) (calls : List Decl) : AddressStep.CallsBelow (first.addressCalls calls) (later.addressCalls calls) where
  enter path a sender value input static c depth saved := r.entry path calls a sender value input static c depth saved
  environment path depth static := r.environment path calls depth static

theorem dispatchCalls (r : FamilyBelow first later) (G : Glob E) (program : Program G.prog) (F : Fr) (calls : List Decl) :
    DispatchStep.CallsBelow (first.dispatchCalls G program F calls) (later.dispatchCalls G program F calls) where
  expression path _ _ e := r.expression F true path calls e
  internal path d _ values rs := r.internal F true path calls d values rs
  body path d b found locals := r.bodyCall G program calls path F true d b found locals

theorem successor (r : FamilyBelow first later) (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat) :
    FamilyBelow (Family.successor G program plan n first) (Family.successor G program plan (n + 1) later) where
  expression F known path calls e := by simpa only [Family.successor] using ExpressionStep.run_below G F n known (r.expressionCalls F known calls) path e
  pair F known path calls a b := by simpa only [Family.successor] using ArgumentStep.pair_below (r.arguments F known calls) G.pipeline path a b
  args F known path calls es := by simpa only [Family.successor] using ArgumentStep.args_below (r.arguments F known calls) path es
  converted F known path calls es := by simpa only [Family.successor] using ArgumentStep.converted_below (r.arguments F known calls) F n path es
  reversed F known path calls es := by simpa only [Family.successor] using ArgumentStep.reversed_below (r.arguments F known calls) path es
  location F known path calls l := by simpa only [Family.successor] using ArgumentStep.location_below (r.arguments F known calls) F n path l
  builtin F known path calls b args τ := by simpa only [Family.successor] using BuiltinStep.run_below G F n (r.arguments F known calls) path b args τ
  pay F known path calls a value := by simpa only [Family.successor] using PaymentStep.run_below (r.expressionCalls F known calls) path a value
  statement F known path calls nps ph s locals := by simpa only [Family.successor] using StatementStep.run_below G F n nps ph plan known (r.statementCalls known) path calls s locals
  items F known path calls nps ph s locals := by simpa only [Family.successor] using ItemsStep.run_below (r.itemsCalls known) G F nps ph plan known path calls s locals
  loop F known path calls nps ph cond post body locals := by simpa only [Family.successor] using ForStep.run_below (r.forCalls known) F nps ph path calls cond post body locals
  modifiers F known b decorated mods locals bodyPath modsPath calls := by simpa only [Family.successor] using ModifierStep.run_below G F program (r.modifierCalls F known calls) b decorated mods locals bodyPath modsPath calls
  internal F known path calls d values rs := by simpa only [Family.successor] using InternalStep.run_below F n known (r.bodyCall G program calls) path d values rs
  library F path calls d values rs := by simpa only [Family.successor] using LibraryStep.run_below G F n plan (fun child frame known decl ps vs rs => r.internal frame known child calls decl vs rs) path d values rs
  address F path calls a value input static := by simpa only [Family.successor] using AddressStep.run_below G F plan (r.addressCalls calls) path a value input static
  entry path calls a sender value input static c depth saved := by simpa only [Family.successor] using EntryStep.run_below plan (fun child F input => r.dispatch F child calls input) path a sender value input static c depth saved
  environment path calls depth static := by simpa only [Family.successor] using EnvironmentStep.run_below G plan (r.addressCalls calls) path depth static
  dispatch F path calls input := by simpa only [Family.successor] using DispatchStep.run_below F n (r.dispatchCalls G program F calls) path input

theorem zero (later : Family E) : FamilyBelow Family.zero later := by
  constructor <;> intros <;> exact fun _ => Or.inl rfl

end FamilyBelow

/-- Actual closed-family stability: no callback or program-admission premise. -/
theorem family_succ {E : Env} (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n : Nat) :
    FamilyBelow (family G program plan n) (family G program plan (n + 1)) := by
  induction n with
  | zero => exact FamilyBelow.zero _
  | succ n ih => exact ih.successor G program plan n

/-- At larger horizons, actual item execution either was a timeout or preserves
its entire result and outer state, for all typed inputs and runtime plans. -/
theorem family_items_below {E R M k Γ Δ} (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (F : Fr) (known : Bool) (path : List Nat) (calls : List Decl)
    (nps : Nat) (ph : Option (Continuation E)) (items : Items E R M k Γ Δ) (locals : Locals E.layout Γ)
    {n m : Nat} (more : n ≤ m) :
    Below ((family G program plan n).items F known path calls nps ph items locals)
      ((family G program plan m).items F known path calls nps ph items locals) :=
  Below.mono (fun h => (family_succ G program plan h).items F known path calls nps ph items locals) more

namespace FamilyExamples
/-- The actual loop refusal persists with its full receipt/state at every larger horizon. -/
theorem loop_stable (G : Glob E) (F : Fr) (state : St E) {n : Nat} (more : 12 ≤ n) :
    ((family G (Program.legacy G.prog) none n).items F true [] [] 0 none (loopItems E)
      (.cons (.bool true) .nil)).run (.nil, state) =
    ((family G (Program.legacy G.prog) none 12).items F true [] [] 0 none (loopItems E)
      (.cons (.bool true) .nil)).run (.nil, state) := by
  rcases family_items_below G (Program.legacy G.prog) none F true [] [] 0 none (loopItems E)
    (.cons (.bool true) .nil) more (.nil, state) with timeout | same
  · have refused := loop_refusal G F state
    dsimp only at refused
    rw [refused] at timeout
    cases timeout
  · exact same.symm

/-- Stability is discharged for the entered callee computation, not assumed for an arbitrary family. -/
theorem callee_stable (G : Glob E) (F : Fr) (state : St E) {n : Nat} (more : 8 ≤ n) :
    let e : RExpr E [] (.ret []) := .call calleeDecl (by rfl) .nil
    ((family (calleeGlob G) (calleeProgram G) none n).expression F true [] [] e).run (.nil, state) =
    ((family (calleeGlob G) (calleeProgram G) none 8).expression F true [] [] e).run (.nil, state) := by
  dsimp only
  have stable := Below.mono (fun h => (family_succ (calleeGlob G) (calleeProgram G) none h).expression
    F true [] [] (.call calleeDecl (by rfl) .nil : RExpr E [] (.ret []))) more (.nil, state)
  rcases stable with timeout | same
  · have refused := callee_refusal G F state
    dsimp only at refused
    rw [refused] at timeout
    cases timeout
  · exact same.symm
end FamilyExamples

namespace FamilyExamples
/-- The exported stability laws imply persistent actual refusals, not only
agreement of an arbitrary family of observations. -/
example (G : Glob E) (F : Fr) (state : St E) {n : Nat} (more : 12 ≤ n) :
    ∃ receipt, ((family G (Program.legacy G.prog) none n).items F true [] [] 0 none
      (loopItems E) (.cons (.bool true) .nil)).run (.nil, state) =
      (.error (.refused receipt), (.nil, state)) := by
  rw [loop_stable G F state more, loop_refusal]; exact ⟨_, rfl⟩

example (G : Glob E) (F : Fr) (state : St E) {n : Nat} (more : 8 ≤ n) :
    ∃ receipt, ((family (calleeGlob G) (calleeProgram G) none n).expression F true [] []
      (.call calleeDecl (by rfl) .nil : RExpr E [] (.ret []))).run (.nil, state) =
      (.error (.refused receipt), (.nil, state)) := by
  rw [callee_stable G F state more, callee_refusal]; exact ⟨_, rfl⟩

/-- The controls cannot be mistaken for an assumption refusal. -/
example (G : Glob E) (F : Fr) (state : St E) (receipt : Refusal E) :
    (((family G (Program.legacy G.prog) none 12).items F true [] [] 0 none
      (loopItems E) (.cons (.bool false) .nil)).run (.nil, state)).1 ≠ .error (.refused receipt) := by
  rw [loop_skipped]; intro impossible; cases impossible

example (G : Glob E) (F : Fr) (state : St E) (receipt : Refusal E) :
    let items : Items E [] false .body [.bool] [.bool] := .assume ⟨"true", .assign (.local .here) (.bool true)⟩ .nil
    (((family G (Program.legacy G.prog) none 8).items F true [] [] 0 none items
      (.cons (.bool false) .nil)).run (.nil, state)).1 ≠ .error (.refused receipt) := by
  dsimp only; rw [true_completion]; intro impossible; cases impossible

example (G : Glob E) (F : Fr) (state : St E) (receipt : Refusal E) :
    let items : Items E [] false .body [] [] := .legacy (.stmt (.expr (.builtin .assert (.cons (.bool false) .nil) rfl)) .nil)
    (((family G (Program.legacy G.prog) none 12).items F true [] [] 0 none items .nil).run
      (.nil, state)).1 ≠ .error (.refused receipt) := by
  dsimp only; rw [(ordinary_failures G F state).1]; intro impossible; cases impossible

example (G : Glob E) (F : Fr) (state : St E) (receipt : Refusal E) :
    let items : Items E [] false .body [] [] := .legacy (.stmt (.expr (.unary .neg (.bool true))) .nil)
    (((family G (Program.legacy G.prog) none 8).items F true [] [] 0 none items .nil).run
      (.nil, state)).1 ≠ .error (.refused receipt) := by
  dsimp only; rw [ordinary_stuck]; intro impossible; cases impossible

example {R M k Γ Δ} (G : Glob E) (program : Program G.prog) (F : Fr) (plan : FailureExecution.RuntimePlan)
    (items : Items E R M k Γ Δ) (locals : Locals E.layout Γ) (state : State E []) (receipt : Refusal E) :
    (((family G program plan 0).items F false [] [] 0 none items locals).run state).1 ≠ .error (.refused receipt) := by
  rw [items_timeout]; intro impossible; cases impossible
end FamilyExamples

end Solidity.Source.AssumptionV2
