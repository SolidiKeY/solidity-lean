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

end Solidity.Source.AssumptionV2
