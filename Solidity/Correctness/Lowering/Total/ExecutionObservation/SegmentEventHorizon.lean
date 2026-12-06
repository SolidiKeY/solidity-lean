import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Source.FailureEvaluatorApprox

namespace Solidity.Correctness.Lowering.Total.LoopExhaustionReference

open Solidity.Source Solidity.Roadmap

private theorem guard_approx {E Γ} (G : Glob E) (F : Fr) (guard : RExpr E Γ .bool)
    (plan : FailureExecution.RuntimePlan) (known : Bool) {n m : Nat} (le : n ≤ m) :
    Approx (guardRun G F n guard plan known) (guardRun G F m guard plan known) := by
  have adjacent (fuel : Nat) :
      Approx (evalE G F fuel guard plan known) (evalE G F (fuel + 1) guard plan known) := by
    cases plan with
    | none => exact (approxAtKnown G fuel).evalE known F guard
    | some points =>
      exact (FailureExecution.PlannedApprox.approxAtKnown G (points := points) fuel).evalE known F guard
  unfold guardRun
  apply Approx.bind (Approx.mono adjacent (fun fuel => (adjacent fuel).1) le)
  intro val
  apply Approx.refl
  apply Grow.bind (getV_grow val)
  intro bit
  cases bit <;> first | exact Grow.pure _ | contradiction

private theorem items_approx {E R M k Γ Δ} (G : Glob E) (F : Fr) (nps : Nat)
    (ph : Option (Ph E)) (code : RItems E R M k Γ Δ) (locals : Locals E.layout Γ)
    (plan : FailureExecution.RuntimePlan) (known : Bool) {n m : Nat} (le : n ≤ m) :
    Approx (execItems G F n nps ph code locals plan known)
      (execItems G F m nps ph code locals plan known) := by
  have adjacent (fuel : Nat) : Approx (execItems G F fuel nps ph code locals plan known)
      (execItems G F (fuel + 1) nps ph code locals plan known) := by
    cases plan with
    | none => exact (approxAtKnown G fuel).execItems known F nps ph code locals
    | some points =>
      exact (FailureExecution.PlannedApprox.approxAtKnown G (points := points) fuel).execItems
        known F nps ph code locals
  exact Approx.mono adjacent (fun fuel => (adjacent fuel).1) le

private def afterEvents {α β} (events : β → List Event) (next : α → β → List Event)
    (out : R α × β) : List Event :=
  match out with
  | (.error _, state) => events state
  | (.ok value, state) => next value state

private theorem prefix_after {α β} (events : β → List Event) (next : α → β → List Event)
    (out : R α × β) (grows : ∀ value state, events state <+: next value state) :
    events out.2 <+: afterEvents events next out := by
  rcases out with ⟨error | value, state⟩
  · exact List.prefix_refl _
  · exact grows value state

private theorem compare_after {α β} (events : β → List Event)
    {first later : R α × β} (next more : α → β → List Event)
    (compared : (first.1 = .error .timeout ∧ events first.2 <+: events later.2) ∨ first = later)
    (grows : ∀ value state, events state <+: more value state)
    (tails : ∀ value state, next value state <+: more value state) :
    afterEvents events next first <+: afterEvents events more later := by
  rcases compared with ⟨timedOut, evtPrefix⟩ | same
  · rcases first with ⟨first, state⟩
    cases timedOut
    exact evtPrefix.trans (prefix_after events more later grows)
  · subst later
    rcases first with ⟨error | value, state⟩
    · exact List.prefix_refl _
    · exact tails value state

private theorem assume_events {E R M k Γ Δ} (G : Glob E) (F : Fr) (fuel nps : Nat)
    (ph : Option (Ph E)) (label : String) (guard : RExpr E Γ .bool)
    (rest : Items E R M k Γ Δ) (locals : Locals E.layout Γ) (state : EMState E [])
    (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) :
    (run G F (fuel + 1) nps ph (.assume label guard rest) locals state plan known path).2.2.events =
      afterEvents (fun s => s.2.events)
        (fun b s => if b then
          (run G F fuel nps ph rest s.1 (state.1, s.2) plan known (path ++ [0])).2.2.events
          else s.2.events)
        ((guardRun G F fuel guard plan known).run (locals, state.2)) := by
  simp only [run]
  split <;> rename_i eq
  all_goals
    conv => rhs; rw [eq]
    rfl

private theorem sequence_events {E R M k Γ Θ Δ} (G : Glob E) (F : Fr) (fuel nps : Nat)
    (ph : Option (Ph E)) (first : RItems E R M k Γ Θ) (rest : Items E R M k Θ Δ)
    (locals : Locals E.layout Γ) (state : EMState E []) (plan : FailureExecution.RuntimePlan)
    (known : Bool) (path : List Nat) :
    (run G F (fuel + 1) nps ph (.thenLegacy first rest) locals state plan known path).2.2.events =
      afterEvents (fun s => s.2.events)
        (fun out s => match out with
          | .normal next => (run G F fuel nps ph rest next s plan known (path ++ [1])).2.2.events
          | .brk _ | .cont _ | .ret _ => s.2.events)
        ((execItems G F fuel nps ph first locals plan known).run state) := by
  simp only [run]
  split <;> rename_i eq
  all_goals
    conv => rhs; rw [eq]
    simp only [afterEvents]
  all_goals first | rfl | skip
  rename_i next prior
  rcases run G F fuel nps ph rest next prior plan known (path ++ [1]) with ⟨result, finish⟩
  cases result <;> rfl

/-- All segment runs retain the events already present in the starting Source state. -/
theorem run_events_grow {E R M k Γ Δ} (G : Glob E) (F : Fr) (n nps : Nat)
    (ph : Option (Ph E)) (code : Items E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : EMState E []) (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat) :
    state.2.events <+: (run G F n nps ph code locals state plan known path).2.2.events := by
  induction code generalizing n state path with
  | legacy items =>
    exact (items_approx G F nps ph items locals plan known (Nat.le_refl n)).1 state
  | assume label guard rest ih =>
    cases n with
    | zero => exact List.prefix_refl _
    | succ n =>
      rw [assume_events]
      have evtPrefix := (guard_approx G F guard plan known (Nat.le_refl n)).1 (locals, state.2)
      apply evtPrefix.trans
      refine prefix_after (fun s : EMState E _ => s.2.events) _
        ((guardRun G F n guard plan known).run (locals, state.2)) ?_
      intro b s
      cases b
      · exact List.prefix_refl _
      · exact ih n s.1 (state.1, s.2) (path ++ [0])
  | thenLegacy first rest ih =>
    cases n with
    | zero => exact List.prefix_refl _
    | succ n =>
      rw [sequence_events]
      have evtPrefix := (items_approx G F nps ph first locals plan known (Nat.le_refl n)).1 state
      apply evtPrefix.trans
      refine prefix_after (fun s : EMState E [] => s.2.events) _
        ((execItems G F n nps ph first locals plan known).run state) ?_
      intro out s
      cases out with
      | normal next => exact ih n next s (path ++ [1])
      | brk _ | cont _ | ret _ => exact List.prefix_refl _

/-- The actual ordered Source events of any segment run are preserved at a
larger horizon, including when the smaller run times out inside a real guard
or a legacy prefix. No annotation, callback or plan admission is required. -/
theorem run_events_prefix {E R M k Γ Δ} (G : Glob E) (F : Fr) (n m nps : Nat)
    (ph : Option (Ph E)) (code : Items E R M k Γ Δ) (locals : Locals E.layout Γ)
    (state : EMState E []) (plan : FailureExecution.RuntimePlan) (known : Bool) (path : List Nat)
    (le : n ≤ m) :
    (run G F n nps ph code locals state plan known path).2.2.events <+:
      (run G F m nps ph code locals state plan known path).2.2.events := by
  induction code generalizing n m state path with
  | legacy items =>
    rcases (items_approx G F nps ph items locals plan known le).2.2 state with ⟨_, evtPrefix⟩ | same
    · exact evtPrefix
    · simp only [run, same]; exact List.prefix_refl _
  | assume label guard rest ih =>
    cases n with
    | zero => exact run_events_grow G F m nps ph (.assume label guard rest) locals state plan known path
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [assume_events, assume_events]
        apply compare_after
        · exact (guard_approx G F guard plan known (Nat.le_of_succ_le_succ le)).2.2 _
        · intro b s
          cases b
          · exact List.prefix_refl _
          · exact run_events_grow G F m nps ph rest s.1 (state.1, s.2) plan known (path ++ [0])
        · intro b s
          cases b
          · exact List.prefix_refl _
          · exact ih n m s.1 (state.1, s.2) (path ++ [0]) (Nat.le_of_succ_le_succ le)
  | thenLegacy first rest ih =>
    cases n with
    | zero => exact run_events_grow G F m nps ph (.thenLegacy first rest) locals state plan known path
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [sequence_events, sequence_events]
        apply compare_after
        · exact (items_approx G F nps ph first locals plan known (Nat.le_of_succ_le_succ le)).2.2 state
        · intro out s
          cases out with
          | normal next => exact run_events_grow G F m nps ph rest next s plan known (path ++ [1])
          | brk _ | cont _ | ret _ => exact List.prefix_refl _
        · intro out s
          cases out with
          | normal next => exact ih n m next s (path ++ [1]) (Nat.le_of_succ_le_succ le)
          | brk _ | cont _ | ret _ => exact List.prefix_refl _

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
