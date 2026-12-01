import Solidity.Source.AssumptionV2.Execution
import Solidity.Source.HorizonFuel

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

theorem Below.timeout (action : AM E Γ α) : Below (AM.halt .timeout) action := fun _ => .inl rfl

theorem Below.trans {first middle last : AM E Γ α}
    (left : Below first middle) (right : Below middle last) : Below first last :=
  fun state => (left state).elim Or.inl (fun eq =>
    (right state).elim (fun timeout => .inl ((congrArg Prod.fst eq).trans timeout))
      (fun eq' => .inr (eq.trans eq')))

/-- Applies equally to normal results, ordinary failures and assumption refusals.
The all-input disjunction is Below; this is its non-timeout consequence. -/
theorem Below.eq_of_done {first later : AM E Γ α} (relation : Below first later)
    (state : State E Γ) (done : (first.run state).1 ≠ .error (.source .timeout)) :
    later.run state = first.run state :=
  match relation state with
  | .inl timeout => absurd timeout done
  | .inr eq => eq.symm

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

theorem Below.sub {Δ : RCtx} (locals : Locals E.layout Δ) {first later : AM E Δ α}
    (relation : Below first later) : Below (AM.sub (Γ := Γ) locals first) (AM.sub locals later) := by
  rintro ⟨outer, state⟩
  rw [AM.run_sub, AM.run_sub]
  rcases relation (locals, state) with ht | he
  · left
    rcases h : first.run (locals, state) with ⟨result, next, after⟩
    rw [h] at ht
    cases ht
    rfl
  · right
    rw [he]

/-- A catch continuation must propagate timeout. This local algebraic obligation
must be discharged by the interpreter's handler, not imposed on Source programs. -/
theorem Below.attempt_bind {β : Type} {first later : AM E Γ α}
    {next next' : Except Solidity.Source.Halt α → AM E Γ β}
    (head : Below first later) (tail : ∀ value, Below (next value) (next' value))
    (timeout : ∀ state, ((next (.error .timeout)).run state).1 = .error (.source .timeout)) :
    Below (AM.attempt first >>= next) (AM.attempt later >>= next') := by
  intro state
  rw [AM.run_bind, AM.run_bind, AM.run_attempt, AM.run_attempt]
  rcases head state with ht | he
  · left
    rcases h : first.run state with ⟨result, after⟩
    rw [h] at ht
    cases ht
    exact timeout after
  · rw [← he]
    rcases first.run state with ⟨result, after⟩
    cases result with
    | ok value => exact tail (.ok value) after
    | error why =>
      cases why with
      | source why => exact tail (.error why) after
      | refused receipt => exact .inr rfl

theorem Below.preflight (plan : FailureExecution.RuntimePlan) {first later : AM E Γ α}
    (relation : Below first later) : Below (AM.preflight plan first) (AM.preflight plan later) := by
  cases plan with
  | none => exact relation
  | some points => exact Below.bind (Below.refl _) (fun _ => relation)

theorem Below.withLibraryCalldata (known : Bool) (ty : STy) {first later : AM E Γ α}
    (relation : Below first later) :
    Below (AM.withLibraryCalldata known ty first) (AM.withLibraryCalldata known ty later) := by
  cases known <;> simp only [AM.withLibraryCalldata]
  · split
    · exact Below.refl _
    · exact relation
  · exact relation

theorem Below.mono {family : Nat → AM E Γ α}
    (step : ∀ n, Below (family n) (family (n + 1))) {n m : Nat} (more : n ≤ m) :
    Below (family n) (family m) :=
  Nat.le.rec (Below.refl _) (fun {k} _ ih => Below.trans ih (step k)) more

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

end Solidity.Source.AssumptionV2
