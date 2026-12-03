import Solidity.Source.FailureEvaluatorStability
import Solidity.Source.FailureEvaluatorApprox

/-! Lossless horizon observations. Timeout describes a finite evaluation budget;
it is not a divergence claim. All state, including failure state, is retained. -/
namespace Solidity.Source.ExecutionObservation

abbrev Result (E : Env) (Γ Δ : RCtx) :=
  R (Out E.layout Γ Δ) × (Locals E.layout [] × St E)

/-- The complete result, including control tags, data, journal and state. -/
structure Observation (E : Env) (Γ Δ : RCtx) where
  result : Result E Γ Δ

def observe {E Γ Δ} (r : Result E Γ Δ) : Observation E Γ Δ := ⟨r⟩

theorem result_observe {E Γ Δ} (r : Result E Γ Δ) : (observe r).result = r := rfl

theorem observe_injective {E Γ Δ} {a b : Result E Γ Δ} :
    observe a = observe b ↔ a = b :=
  ⟨fun h => congrArg Observation.result h, congrArg observe⟩

/-- No horizons or intermediate timeout states are discarded. -/
def family {E Γ Δ} (run : Nat → Result E Γ Δ) : Nat → Observation E Γ Δ :=
  fun n => observe (run n)

/-- Exhaustion of this evaluator horizon, with its state still in the observation. -/
def TimedOut {E Γ Δ} (o : Observation E Γ Δ) : Prop := o.result.1 = .error .timeout

/-- The full family has no non-timeout result. This is not an EVM divergence theorem. -/
def Unresolved {E Γ Δ} (f : Nat → Observation E Γ Δ) : Prop := ∀ n, TimedOut (f n)

theorem unresolved_iff {E Γ Δ} (run : Nat → Result E Γ Δ) :
    Unresolved (family run) ↔ ∀ n, (run n).1 = .error .timeout := Iff.rfl

/-- Every family either has a non-timeout observation or remains unresolved.
This covers stuck results and failures as well as successful control exits. -/
theorem full_domain {E Γ Δ} (f : Nat → Observation E Γ Δ) :
    (∃ n, ¬ TimedOut (f n)) ∨ Unresolved f := by
  classical
  by_cases h : ∃ n, ¬ TimedOut (f n)
  · exact Or.inl h
  · exact Or.inr (fun n => Classical.byContradiction (fun hn => h ⟨n, hn⟩))

/-- Observation of the unchanged executor, with every execution input explicit. -/
def execute {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Ph E)) (items : RItems E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : Locals E.layout [] × St E) (plan : FailureExecution.RuntimePlan)
    (calldataKnown : Bool) : Observation E Γ Δ :=
  observe ((execItems G F n nps ph items locals plan calldataKnown).run state)

theorem execute_result {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Ph E)) (items : RItems E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : Locals E.layout [] × St E) (plan : FailureExecution.RuntimePlan)
    (calldataKnown : Bool) :
    (execute G F n nps ph items locals state plan calldataKnown).result =
      (execItems G F n nps ph items locals plan calldataKnown).run state :=
  result_observe _

/-- Once an actual execution completes, every larger horizon retains its
entire result and state. No plan, calldata or admission restriction is added. -/
theorem execute_stable {E R M k Γ Δ} (G : Glob E) (F : Fr) (n m nps : Nat)
    (ph : Option (Ph E)) (items : RItems E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : Locals E.layout [] × St E) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (le : n ≤ m)
    (done : ¬ TimedOut (execute G F n nps ph items locals state plan known)) :
    execute G F m nps ph items locals state plan known =
      execute G F n nps ph items locals state plan known := by
  apply congrArg observe
  apply Below.eq_of_done (Below.mono (f := fun fuel => execItems G F fuel nps ph items locals plan known)
    (fun fuel => ?_) le) state done
  cases plan with
  | none => exact (belowAtKnown G fuel).execItems known F nps ph items locals
  | some points =>
    exact (FailureExecution.PlannedBelow.belowAtKnown G points fuel).execItems
      known F nps ph items locals

/-- Increasing the actual evaluator horizon extends its complete ordered event
trace, including at timeout. All runtime plans and calldata inputs are retained. -/
theorem execute_events_mono {E R M k Γ Δ} (G : Glob E) (F : Fr) (n m nps : Nat)
    (ph : Option (Ph E)) (items : RItems E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : Locals E.layout [] × St E) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (le : n ≤ m) :
    (execute G F n nps ph items locals state plan known).result.2.2.events <+:
      (execute G F m nps ph items locals state plan known).result.2.2.events := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    apply ih.trans
    let m := n + d
    have step : Approx (execItems G F m nps ph items locals plan known)
        (execItems G F (m + 1) nps ph items locals plan known) := by
      cases plan with
      | none => exact (approxAtKnown G m).execItems known F nps ph items locals
      | some points =>
        exact (FailureExecution.PlannedApprox.approxAtKnown G (points := points) m).execItems
          known F nps ph items locals
    rcases step.2.2 state with timeout | same
    · exact timeout.2
    · change ((execItems G F m nps ph items locals plan known).run state).2.2.events <+:
        ((execItems G F (m + 1) nps ph items locals plan known).run state).2.2.events
      rw [same]
      exact List.prefix_refl _

/-- Actual events at every horizon, with the entire result when non-timeout.
The separate Observation still retains timeout state; this prefix does not
reinterpret finite timeout as divergence or select a transaction-outcome policy. -/
noncomputable def completedPrefix {E Γ Δ} (o : Observation E Γ Δ) :
    Roadmap.Prefix Roadmap.Event (Result E Γ Δ) := by
  classical
  exact ⟨o.result.2.2.events, if TimedOut o then none else some o.result⟩

/-- No event is filtered, reordered or replaced by a synthetic event. -/
theorem completedPrefix_events {E Γ Δ} (o : Observation E Γ Δ) :
    (completedPrefix o).events = o.result.2.2.events := rfl

/-- Every non-timeout result, including stuck and abrupt exits, is preserved
with its complete post-state. The equality is not a successful-termination test. -/
theorem completedPrefix_final_iff {E Γ Δ} (o : Observation E Γ Δ) (r : Result E Γ Δ) :
    (completedPrefix o).final = some r ↔ ¬ TimedOut o ∧ o.result = r := by
  classical
  simp only [completedPrefix]
  split <;> simp_all

/-- The actual Source family forms consistent event prefixes with complete
terminal results, without any admission, termination or matching premise. -/
theorem completedPrefix_consistent {E R M k Γ Δ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (items : RItems E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : Locals E.layout [] × St E) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    Roadmap.Prefixes.Consistent (fun n =>
      completedPrefix (execute G F n nps ph items locals state plan known)) := by
  intro n m le
  refine ⟨execute_events_mono G F n m nps ph items locals state plan known le, ?_⟩
  classical
  by_cases timeout : TimedOut (execute G F n nps ph items locals state plan known)
  · exact Or.inl (by simp [completedPrefix, timeout])
  · exact Or.inr (congrArg completedPrefix
      (execute_stable G F n m nps ph items locals state plan known le timeout))

end Solidity.Source.ExecutionObservation
