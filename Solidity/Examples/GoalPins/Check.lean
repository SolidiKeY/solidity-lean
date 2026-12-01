import Solidity.Tools.GoalPins.Check

namespace Solidity.Examples.GoalPins.Check

open Lean Solidity.Goals.GoalPinSpec Solidity.Goals.GoalPinSpecV2 Solidity.GoalPins
open Solidity.GoalPins.Check

private def manifest : Manifest := ⟨"checker-fixture", []⟩
private def malformed : Pin := ⟨`fixture, [], 0⟩

/-- Duplicate entries win over malformed digests. -/
example (s : Snapshot) : Solidity.GoalPins.Check.check s 0 manifest [malformed, malformed] = .error .duplicatePin := by
  simp [Solidity.GoalPins.Check.check, structural, Unique, malformed, bind, Except.bind]

/-- A single malformed digest fails before consulting the registry. -/
example (s : Snapshot) : CheckGraph s manifest [malformed] 0 (.error .malformedPin) := by
  apply (check_exact s 0 manifest [malformed] _).1
  simp [Solidity.GoalPins.Check.check, structural, Unique, malformed, Pin.WellFormed, bind, Except.bind]

/-- A concrete malformed input has only one relational result. -/
example (s : Snapshot) (out : Except Error Unit)
    (h : CheckGraph s manifest [malformed] 0 out) : out = .error .malformedPin := by
  apply check_graph_deterministic s manifest [malformed] 0 out _ h
  apply (check_exact s 0 manifest [malformed] _).1
  simp [Solidity.GoalPins.Check.check, structural, Unique, malformed, Pin.WellFormed, bind, Except.bind]

/-- A clean empty list succeeds even at zero fuel: no recomputation is needed. -/
private theorem empty_check_ok (env : Environment) (fuel : Nat) :
    Solidity.GoalPins.Check.check ⟨env, []⟩ fuel manifest [] = .ok () := by
  simp [Solidity.GoalPins.Check.check, structural, Unique, Covers, manifest, Manifest.WellFormed,
    AuthorizedTriples, collect, encodeAll, matchBytes, bind, Except.bind,
    Pure.pure, Except.pure]

/-- The executable checker accepts the clean empty fixture with no fuel. -/
example (env : Environment) : Solidity.GoalPins.Check.check ⟨env, []⟩ 0 manifest [] = .ok () := by
  exact empty_check_ok env 0

/-- At zero fuel the reference graph also has exactly the successful empty result. -/
example (env : Environment) (out : Except Error Unit)
    (h : CheckGraph ⟨env, []⟩ manifest [] 0 out) : out = .ok () := by
  apply check_graph_deterministic ⟨env, []⟩ manifest [] 0 out _ h
  exact (check_exact ⟨env, []⟩ 0 manifest [] _).1 (empty_check_ok env 0)

/-- No pins are required in this snapshot; the independent manifest is well formed. -/
example (env : Environment) :
    ∃ bound, ∀ fuel, bound ≤ fuel → Solidity.GoalPins.Check.check ⟨env, []⟩ fuel manifest [] = .ok () := by
  apply correct_pins_complete
  constructor
  · simp [Clean, issues, Unique, Covers, manifest, Manifest.WellFormed, AuthorizedTriples]
  · simp

end Solidity.Examples.GoalPins.Check
