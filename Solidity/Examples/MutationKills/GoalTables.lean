import Solidity.Goals.AgentServerAgrees
import Solidity.Goals.CounterexamplesReplayed
import Solidity.Goals.FailureReportsReadable
import Solidity.Goals.SpecStrengthChecked

/-!
# Mutation kills: the checkers inside the table goals

Some goals hold because a Boolean checker returns `true` on a recorded table.  Each
theorem of the first four sections, but the control `checked_verdicts`, fails under a
small change of such a checker that the goal's own module and its checks accepted; the
docstrings name the change.  Most give a small bad table that the checker refuses.  The last section gives two tables
that a checker, or a goal's conditions, accept against the words of their docstring.
-/

namespace Solidity.Examples.MutationKills.GoalTables

/-! ## `SpecStrength.checked` -/

section SpecStrength
open Solidity.Goals.SpecStrength

/-- A table with all three verdicts. -/
def verdicts : List Row :=
  [⟨"A.sol", "A.f", .strong⟩, ⟨"A.sol", "A.g", .weak ["A.g/m"]⟩, ⟨"A.sol", "A.h", .vacuous⟩]

/-- The checker accepts `verdicts` against itself, so each refusal below is due to the
one change it makes. -/
theorem checked_verdicts : checked verdicts verdicts = true := by decide

/-- One changed verdict is refused.  Mutants: `recorded == reported` is replaced by
`true`, by equal lengths, or by equal function names. -/
theorem checked_refuses_changed_verdict : checked verdicts
    [⟨"A.sol", "A.f", .vacuous⟩, ⟨"A.sol", "A.g", .weak ["A.g/m"]⟩, ⟨"A.sol", "A.h", .vacuous⟩] =
      false := by decide

/-- A reported row repeated or out of order is refused.  Mutant: every recorded row is
some reported row. -/
theorem checked_refuses_duplicate_or_reordered :
    checked verdicts (verdicts ++ verdicts) = false ∧
      checked verdicts verdicts.reverse = false := by decide

/-- Equal tables without a strong row are refused.  Mutants: the strong conjunct is
`true`; `Verdict.isStrong` is constantly `true`. -/
theorem checked_refuses_no_strong : checked verdicts.tail verdicts.tail = false := by decide

/-- Equal tables without a vacuous row are refused.  Mutant: the vacuous conjunct is
`true`. -/
theorem checked_refuses_no_vacuous :
    checked (verdicts.take 2) (verdicts.take 2) = false := by decide

end SpecStrength

/-! ## `CounterexampleReplay.Row.replayed` -/

section CounterexampleReplay
open Solidity.Goals.CounterexampleReplay

/-- An agreeing, violating replay that names no Foundry test does not count as a replay.
Mutant: the `foundryTest` conjunct is `true`. -/
theorem replayed_refuses_unnamed_test :
    Row.replayed ⟨"A.sol", "A", "f", .refuted, true, some ⟨true, true, ""⟩⟩ = false := by decide

end CounterexampleReplay

/-! ## `FailureReports.Row.readable` -/

section FailureReports
open Solidity.Goals.FailureReports

/-- A report that stops before its function's first line is refused.  Mutant: the
first-line conjunct is `true`. -/
theorem readable_refuses_line_before_function :
    Row.readable declared ⟨"set", "pending", 8, 10, some ⟨7, [], "callback"⟩⟩ = false := by decide

/-- A row of any status but `"proved"` needs a report.  Mutant: only `"pending"` rows
are checked. -/
theorem readable_refuses_missing_report {status : String} (h : status ≠ "proved")
    (names : List String) (f : String) (first last : Nat) :
    Row.readable names ⟨f, status, first, last, none⟩ = false := by
  simp [Row.readable, h]

/-- A state name is looked up in the names given, not in the fixture's `declared`.
Mutants: the `src` case, or the `old` case, reads `declared`. -/
theorem readable_refuses_name_not_given :
    StateName.readable ["y"] (.src "x") = false ∧
      StateName.readable ["y"] (.old "x") = false := by decide

/-- The stuck classes accepted are exactly these six.  Mutant: `classes` also lists
`"unknown"`. -/
theorem readable_class_iff (stuck : String) :
    Row.readable declared ⟨"set", "pending", 8, 10, some ⟨9, [], stuck⟩⟩ = true ↔
      stuck = "needs-invariant" ∨ stuck = "nonlinear" ∨ stuck = "search-budget" ∨
        stuck = "callback" ∨ stuck = "unsupported-feature" ∨ stuck = "likely-false" := by
  simp [Row.readable, classes]

end FailureReports

/-! ## `AgentServer.agrees` -/

section AgentServer
open Solidity.Goals.AgentServer

/-- A disagreement in a fresh row is refused.  Mutant: only cached rows are compared. -/
theorem agrees_refuses_fresh_disagreement :
    agrees [⟨1, "main", "f()", "proved", "pending", false⟩,
      ⟨2, "main", "f()", "proved", "proved", true⟩] = false := by decide

/-- A disagreement in the last row is refused.  Mutant: the last row is not compared. -/
theorem agrees_refuses_last_disagreement :
    agrees [⟨1, "main", "f()", "proved", "proved", false⟩,
      ⟨2, "main", "f()", "proved", "proved", true⟩,
      ⟨3, "main", "f()", "proved", "pending", true⟩] = false := by decide

end AgentServer

/-! ## Tables accepted against a docstring -/

section Accepted

open Solidity.Goals.AgentServer in
/-- The docstring of `agrees` says that "each side has exactly one row per function
(neither `"missing"` nor `"ambiguous"`)".  The checker tests only those two status
markers: it accepts two transcript rows for one function of one call, with different
statuses. -/
theorem agrees_accepts_two_rows_for_one_function :
    agrees [⟨1, "main", "f()", "proved", "proved", true⟩,
      ⟨1, "main", "f()", "refuted", "refuted", false⟩] = true := by decide

open Solidity.Goals.CounterexampleReplay in
/-- The docstring of `counterexamplesReplayed` says that every fixture contract has rows,
but its three conditions ask only for a row per source file: they hold of the recorded
table without the rows of `Vault`, a contract of `Buggy.sol`. -/
theorem conditions_hold_without_vault :
    let t := table.filter (·.contract != "Vault")
    (∃ r ∈ table, r.contract = "Vault") ∧ (∀ r ∈ t, r.contract ≠ "Vault") ∧
      (∀ f ∈ fixtures, ∃ r ∈ t, r.source = f) ∧
      (∃ r ∈ t, r.verdict = .refuted) ∧
      ∀ r ∈ t, r.verdict = .refuted → r.certified = true ∧ r.replayed = true := by decide

end Accepted

/-- info: 'Solidity.Examples.MutationKills.GoalTables.checked_verdicts' does not depend on any axioms -/
#guard_msgs in #print axioms checked_verdicts
/-- info: 'Solidity.Examples.MutationKills.GoalTables.checked_refuses_changed_verdict' does not depend on any axioms -/
#guard_msgs in #print axioms checked_refuses_changed_verdict
/-- info: 'Solidity.Examples.MutationKills.GoalTables.checked_refuses_duplicate_or_reordered' does not depend on any axioms -/
#guard_msgs in #print axioms checked_refuses_duplicate_or_reordered
/-- info: 'Solidity.Examples.MutationKills.GoalTables.checked_refuses_no_strong' does not depend on any axioms -/
#guard_msgs in #print axioms checked_refuses_no_strong
/-- info: 'Solidity.Examples.MutationKills.GoalTables.checked_refuses_no_vacuous' does not depend on any axioms -/
#guard_msgs in #print axioms checked_refuses_no_vacuous
/-- info: 'Solidity.Examples.MutationKills.GoalTables.replayed_refuses_unnamed_test' does not depend on any axioms -/
#guard_msgs in #print axioms replayed_refuses_unnamed_test
/-- info: 'Solidity.Examples.MutationKills.GoalTables.readable_refuses_line_before_function' does not depend on any axioms -/
#guard_msgs in #print axioms readable_refuses_line_before_function
/-- info: 'Solidity.Examples.MutationKills.GoalTables.readable_refuses_missing_report' depends on axioms: [propext] -/
#guard_msgs in #print axioms readable_refuses_missing_report
/-- info: 'Solidity.Examples.MutationKills.GoalTables.readable_refuses_name_not_given' does not depend on any axioms -/
#guard_msgs in #print axioms readable_refuses_name_not_given
/-- info: 'Solidity.Examples.MutationKills.GoalTables.readable_class_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms readable_class_iff
/-- info: 'Solidity.Examples.MutationKills.GoalTables.agrees_refuses_fresh_disagreement' does not depend on any axioms -/
#guard_msgs in #print axioms agrees_refuses_fresh_disagreement
/-- info: 'Solidity.Examples.MutationKills.GoalTables.agrees_refuses_last_disagreement' does not depend on any axioms -/
#guard_msgs in #print axioms agrees_refuses_last_disagreement
/-- info: 'Solidity.Examples.MutationKills.GoalTables.agrees_accepts_two_rows_for_one_function' does not depend on any axioms -/
#guard_msgs in #print axioms agrees_accepts_two_rows_for_one_function
/-- info: 'Solidity.Examples.MutationKills.GoalTables.conditions_hold_without_vault' does not depend on any axioms -/
#guard_msgs in #print axioms conditions_hold_without_vault

end Solidity.Examples.MutationKills.GoalTables
