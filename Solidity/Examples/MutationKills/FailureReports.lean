import Solidity.Goals.FailureReportsReadable

/-!
# Mutation kills: failure reports

One-change mutants of `Goals/FailureReportsReadable.lean` (protocol of
`docs/audits/direction-tools/mutation-run/`) which still satisfied that module and its
check `Examples/Goals/FailureReportsReadable.lean`.  The docstrings name the changes.
Some of them are also refused by the sync test of `scripts/verify.test.mjs`, which no
default gate runs.

Equivalent mutants, so nothing here refuses them: reordering or repeating an entry of
`classes` or `declared` (both are read by `contains` only), reordering `fixtureRows` (the
goal is about every row), swapping the conjuncts of `Row.readable`, and testing the status
after the report.

Not covered here: a changed field of a row of `fixtureRows`, or an added, repeated or
deleted row, which leaves every row readable, the proved rows those without a report, and
every class and status shown; the sync test refuses these.  Nothing in Lean runs the
builder `scripts/verify-report.mjs`, so its mutants are not refused here; the tests of
`scripts/verify.test.mjs` are what checks it.
-/

namespace Solidity.Examples.MutationKills.FailureReports

open Solidity.Goals Solidity.Goals.FailureReports

/-! ## The lists -/

/-- The stuck classes are these six.  Mutant: one more class is listed. -/
theorem mem_classes (c : String) : c ∈ classes ↔
    c = "needs-invariant" ∨ c = "nonlinear" ∨ c = "search-budget" ∨ c = "callback" ∨
      c = "unsupported-feature" ∨ c = "likely-false" := by
  simp only [classes, List.mem_cons, List.not_mem_nil]; grind

/-- The declared names are these twelve.  Mutants: a name no fixture report uses
(`r`, `i`, `ok`, `k`, `data`) is dropped; one more name is declared. -/
theorem mem_declared (n : String) : n ∈ declared ↔
    n = "value" ∨ n = "total" ∨ n = "x" ∨ n = "a" ∨ n = "b" ∨ n = "r" ∨ n = "n" ∨ n = "i" ∨
      n = "target" ∨ n = "ok" ∨ n = "k" ∨ n = "data" := by
  simp only [declared, List.mem_cons, List.not_mem_nil]; grind

/-! ## The checker, for every list of names -/

/-- A source name is readable exactly when it is given.
Mutant: `.src` is looked up in `declared`, whatever names are given. -/
theorem src_readable (names : List String) (n : String) :
    (StateName.src n).readable names = true ↔ n ∈ names := by
  simp [StateName.readable]

/-- An entry value is readable exactly when its name is given.
Mutants: `.old` is looked up in `declared`; `.old` also accepts the empty name. -/
theorem old_readable (names : List String) (n : String) :
    (StateName.old n).readable names = true ↔ n ∈ names := by
  simp [StateName.readable]

/-- What the checker accepts, in full.  Mutants: the lower bound of the line is dropped
or off by one; only the first state names are checked; names are looked up in `declared`;
`refuted`, `error` or `unsupported` is excused like `proved`; a proved row must have no
report; the empty class is accepted. -/
theorem row_readable (names : List String) (row : Row) : row.readable names = true ↔
    row.status = "proved" ∨ ∃ r, row.report = some r ∧ row.first ≤ r.line ∧ r.line ≤ row.last ∧
      (∀ s ∈ r.state, s.readable names = true) ∧ r.stuck ∈ classes := by
  cases h : row.report <;> simp [Row.readable, h] <;> grind

/-! ## The table and the goal -/

/-- The table shows every listed class.  Mutants: `fixtureRows` is empty; the only row of
a class is dropped. -/
theorem classes_shown : ∀ c ∈ classes, ∃ row ∈ fixtureRows, ∃ r, row.report = some r ∧
    r.stuck = c := by
  simp [classes, fixtureRows]

/-- The table shows every one of these statuses.  Mutants: the proved row is dropped;
the only row of another status is dropped. -/
theorem statuses_shown : ∀ s ∈ ["refuted", "pending", "error", "unsupported", "proved"],
    ∃ row ∈ fixtureRows, row.status = s := by
  simp [fixtureRows]

/-- In the table the proved rows are those without a report.  Mutants: the proved row has
a report; a `pending` row is marked `proved`. -/
theorem proved_iff_no_report : ∀ row ∈ fixtureRows, row.status = "proved" ↔ row.report = none := by
  simp [fixtureRows]

/-- The goal is about every row.  Mutants: `all` becomes `any`; the first row is skipped;
the names are not `declared`.  Under the first two this proof no longer checks, though the
statement stays true: the table is not empty and all its rows are readable. -/
theorem goal_iff : failureReportsReadable ↔
    ∀ row ∈ fixtureRows, row.readable declared = true := by
  unfold failureReportsReadable; exact List.all_eq_true

/-- info: 'Solidity.Examples.MutationKills.FailureReports.mem_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_classes
/-- info: 'Solidity.Examples.MutationKills.FailureReports.mem_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_declared
/-- info: 'Solidity.Examples.MutationKills.FailureReports.src_readable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms src_readable
/-- info: 'Solidity.Examples.MutationKills.FailureReports.old_readable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms old_readable
/-- info: 'Solidity.Examples.MutationKills.FailureReports.row_readable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms row_readable
/-- info: 'Solidity.Examples.MutationKills.FailureReports.classes_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms classes_shown
/-- info: 'Solidity.Examples.MutationKills.FailureReports.statuses_shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statuses_shown
/-- info: 'Solidity.Examples.MutationKills.FailureReports.proved_iff_no_report' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms proved_iff_no_report
/-- info: 'Solidity.Examples.MutationKills.FailureReports.goal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms goal_iff

end Solidity.Examples.MutationKills.FailureReports
