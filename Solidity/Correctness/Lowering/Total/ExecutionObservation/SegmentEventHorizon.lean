import Solidity.Correctness.Lowering.Total.ExecutionObservation

namespace Solidity.Correctness.Lowering.Total.LoopExhaustionReference

open Solidity.Source Solidity.Roadmap

/-- All segment runs retain the events already present in the starting Source state. -/
theorem run_events_grow {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Ph E)) (code : Items E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : EMState E []) (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) :
    state.2.events <+: (run G F n nps ph code locals state plan known path).2.2.events := by
  exact AnnotationInputProposal.segment_events_grow G F n nps ph code locals state plan known path

/-- The actual ordered Source events of any segment run are preserved at a
larger horizon, including when the smaller run times out inside a real guard
or a legacy prefix. No annotation, callback or plan admission is required. -/
theorem run_events_prefix {E R M k Γ Δ} (G : Glob E) (F : Fr) (n m nps : Nat)
    (ph : Option (Ph E)) (code : Items E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : EMState E []) (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat)
    (le : n ≤ m) :
    (run G F n nps ph code locals state plan known path).2.2.events <+:
      (run G F m nps ph code locals state plan known path).2.2.events := by
  cases n with
  | zero =>
    have first : (run G F 0 nps ph code locals state plan known path).2.2.events =
        state.2.events := by
      cases code <;> rfl
    rw [first]
    exact run_events_grow G F m nps ph code locals state plan known path
  | succ n =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih =>
      exact ih.trans (AnnotationInputProposal.segment_events_step G F (n + 1 + d) nps ph code
        locals state plan known path)

/-- At timeout retain an ordered prefix of the actual Source events. For every
non-timeout result retain its complete snapshot, including fuel-independent refusal data. -/
theorem run_eventBelow {E R M k Γ Δ} (G : Glob E) (F : Fr) (n m nps : Nat)
    (ph : Option (Ph E)) (code : Items E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : EMState E []) (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat)
    (le : n ≤ m) :
    let first := run G F n nps ph code locals state plan known path
    let later := run G F m nps ph code locals state plan known path
    (TimedOut first ∧ first.2.2.events <+: later.2.2.events) ∨ snapshot first = snapshot later := by
  rcases run_below G F n m nps ph code locals state plan known path le with timeout | same
  · exact .inl ⟨timeout, run_events_prefix G F n m nps ph code locals state plan known path le⟩
  · exact .inr same


end Solidity.Correctness.Lowering.Total.LoopExhaustionReference
