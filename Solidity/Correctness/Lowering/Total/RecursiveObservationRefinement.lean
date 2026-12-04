import Solidity.Correctness.Lowering.Total.SemanticAdapter

/-! Draft terminal observations only. Decoration is independent input indexed
by the complete execution; this neither adopts the canonical adapter nor proves
the lowering finish line. Ordered events belong to the event-prefix lane. -/
namespace Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3.RecursiveObservation

open Solidity.Roadmap Solidity.Roadmap.G49Final
open LoopExhaustionReference

/-- Actual recursive refusal is a terminal distinct from ordinary completion. -/
def terminal {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (r : Source.AssumptionV2.Result E Γ α) : Option Outcome :=
  match r.1 with
  | .error (.refused _) => some .exhausted
  | .error (.source h) => (Observe.sourceOutcome (.error h : Source.R Unit)).map .completed
  | .ok _ => some (.completed (.success []))

def observeResult {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (r : Source.AssumptionV2.Result E Γ α) : Prefix Event Outcome :=
  ⟨[], terminal r⟩

/-- Every horizon, without an admission restriction on the Source inputs. -/
theorem consistent {s : SourceProgram} {e : SourceExecution s}
    (d : Recursive.Decoration s e) :
    Prefixes.Consistent (fun n => observeResult (Recursive.execute d n)) := by
  intro n m more
  rcases Recursive.execute_below d more with timeout | stable
  · exact ⟨List.prefix_refl _, Or.inl (by
      change terminal (Recursive.execute d n) = none
      unfold terminal
      rw [timeout]
      rfl)⟩
  · change (observeResult (Recursive.execute d n)).Le (observeResult (Recursive.execute d m))
    rw [← stable]
    exact Prefix.Le.refl _

/-- Fixed program and independent decorations for every complete execution.
The observer reads its supplied result family, not a target or erased input. -/
def policy (s : SourceProgram) (decorate : (e : SourceExecution s) → Recursive.Decoration s e) :
    Policy (fun e n => Recursive.execute (decorate e) n) where
  observe _ n run := observeResult (run n)
  consistent e := consistent (decorate e)

theorem terminal_exhausted_iff {s : SourceProgram} {e : SourceExecution s}
    (d : Recursive.Decoration s e) (n : Nat) :
    (observeResult (Recursive.execute d n)).final = some .exhausted ↔ Recursive.Exhausted d n := by
  unfold observeResult terminal Recursive.Exhausted
  cases h : (Recursive.execute d n).1 with
  | ok value => simp
  | error why => cases why with
    | refused receipt => simp
    | source why => cases why <;> simp [Observe.sourceOutcome]

/-- Finite unresolved execution has no terminal observation. -/
theorem timeout_unresolved {s : SourceProgram} {e : SourceExecution s}
    (d : Recursive.Decoration s e) (n : Nat) (timeout : Recursive.TimedOut d n) :
    observeResult (Recursive.execute d n) = ⟨[], none⟩ := by
  unfold observeResult terminal
  rw [timeout]
  rfl

/-- The legacy embedding projects the actual result at the same horizon. -/
theorem legacy_terminal (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    (forget (observeResult (Recursive.execute (Recursive.Decoration.legacy s e) n))).final =
      Observe.sourceOutcome (e.result n).1 := by
  have compatible := Recursive.legacy_compatibility s e n
  unfold Source.AssumptionV2.AM.forget at compatible
  cases h : (Recursive.execute (Recursive.Decoration.legacy s e) n).1 with
  | ok value =>
    simp only [h, Option.some.injEq] at compatible
    rw [← compatible]
    simp [forget, observeResult, terminal, h, Observe.sourceOutcome]
  | error why => cases why with
    | refused receipt => simp [h] at compatible
    | source why =>
      simp only [h, Option.some.injEq] at compatible
      rw [← compatible]
      cases why <;> simp [forget, observeResult, terminal, h, Observe.sourceOutcome]

private theorem first_eq_current (f : Nat → Option Solidity.Roadmap.Outcome)
    (stable : ∀ n m, n ≤ m → f n ≠ none → f n = f m) (n : Nat) :
    Observe.first f n = f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Observe.first, ih]
    cases h : f n with
    | none => rfl
    | some value =>
      simpa only [h] using stable n (n + 1) (Nat.le_succ n) (by simp [h])

/-- Exact whole-prefix equality, including unresolved horizons. All original
plans, calldata knowledge, frames and arbitrary placeholders are quantified. -/
theorem legacy_projection (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    forget (observeResult (Recursive.execute (Recursive.Decoration.legacy s e) n)) =
      (Observe.source s).observe e n e.result := by
  have current := first_eq_current (fun m => Observe.sourceOutcome (e.result m).1) (by
    intro i j more completed
    change Observe.sourceOutcome (e.result i).1 = Observe.sourceOutcome (e.result j).1
    rw [← legacy_terminal s e i, ← legacy_terminal s e j]
    rcases Recursive.execute_below (Recursive.Decoration.legacy s e) more with timeout | same
    · have unresolved := timeout_unresolved (Recursive.Decoration.legacy s e) i timeout
      have absent : Observe.sourceOutcome (e.result i).1 = none := by
        rw [← legacy_terminal s e i, unresolved]
        rfl
      exact (completed absent).elim
    · rw [same]) n
  have final := legacy_terminal s e n
  change (⟨[], _⟩ : Prefix Event Solidity.Roadmap.Outcome) = ⟨[], _⟩
  congr 1
  exact final.trans current.symm

end Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3.RecursiveObservation
