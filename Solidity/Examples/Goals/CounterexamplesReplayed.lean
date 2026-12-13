import Solidity.Goals.CounterexamplesReplayed

/-! Pin and controls for the plan goal `counterexamplesReplayed`. -/

namespace Solidity.Goals.CounterexampleReplay

/-- The committed fixture table meets the goal: a decision, by `decide`. -/
theorem counterexamples_replayed : counterexamplesReplayed := by
  unfold counterexamplesReplayed; decide

/--
info: proved Solidity.Goals.counterexamplesReplayed ← Solidity.Goals.CounterexampleReplay.counterexamples_replayed plan ag1-counterexample-replay
-/
#guard_msgs in
#roadmap_goal counterexamplesReplayed

/-- info: 'Solidity.Goals.CounterexampleReplay.counterexamples_replayed' does not depend on any axioms -/
#guard_msgs in
#print axioms counterexamples_replayed

/-! The decision is not vacuous: a refuted row without a replay, with a
disagreeing replay, or uncertified fails it, and so does a missing fixture. -/
private def holds (fx : List String) (t : List Row) : Bool :=
  fx.all (fun f => t.any (·.source == f)) && t.any (·.verdict == .refuted) &&
    t.all fun r => r.verdict != .refuted || (r.certified && r.replayed)

example : holds fixtures table = true := by decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, true, none⟩ :: table) = false := by decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, true, some ⟨false, true, "C.f.t.sol"⟩⟩ :: table) = false := by
  decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, true, some ⟨true, false, "C.f.t.sol"⟩⟩ :: table) = false := by
  decide
example : holds fixtures (⟨"Buggy.sol", "C", "f", .refuted, false, some ⟨true, true, "C.f.t.sol"⟩⟩ :: table) = false := by
  decide
example : holds ("Missing.sol" :: fixtures) table = false := by decide
example : holds fixtures (table.filter (·.verdict != .refuted)) = false := by decide

end Solidity.Goals.CounterexampleReplay
