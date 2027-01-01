import Solidity.Examples.Goals.FailureReportsReadable

/-! Non-vacuity of `failureReportsReadable` (`ag3-failure-reports`).

The committed table has rows that need a report (`rows_nonempty`,
`reported_rows`), they give every listed class and no other
(`classes_covered`, `classes_exact`), and `Row.readable` is false on committed
rows whose report is changed to use an undeclared or internal name
(`undeclared_unreadable`, `internal_unreadable`, `old_internal_unreadable`);
the goal's check fails on a table with such a row (`bad_table_rejected`).
A `proved` row is accepted whatever report it carries (`proved_unchecked`).
Like the goal, this is about the committed snapshot, not about `verify`. -/

namespace Solidity.Examples.NonVacuity.FailureReports

open Solidity.Goals.FailureReports

/-- The stuck classes given by the rows that are not proved. -/
def givenClasses (rows : List Row) : List String :=
  rows.filterMap fun row => if row.status == "proved" then none else row.report.map (·.stuck)

/-- `row` with the state names of its report, if any, replaced by `names`. -/
def withState (row : Row) (names : List StateName) : Row :=
  { row with report := row.report.map ({ · with state := names }) }

/-- The committed row of `square`; the default is not in the table, so
`square_readable` fails if that row is gone. -/
def square : Row :=
  (fixtureRows.find? (·.function == "square")).getD ⟨"", "", 0, 0, none⟩

theorem rows_nonempty : fixtureRows ≠ [] := by decide

/-- Seven of the eight rows are not proved, and each of the seven has a report. -/
theorem reported_rows :
    fixtureRows.length = 8 ∧ (givenClasses fixtureRows).length = 7 ∧
      (fixtureRows.filter (·.status != "proved")).length = 7 := by decide

/-- Every listed class is given by a row that is not proved: no class lacks a row. -/
theorem classes_covered : ∀ c ∈ classes, c ∈ givenClasses fixtureRows := by decide

/-- The rows that are not proved give listed classes only. -/
theorem classes_exact : ∀ c ∈ givenClasses fixtureRows, c ∈ classes := by decide

/-- Some rows name state, both directly and as an entry value `old(x)`. -/
theorem state_names_occur :
    (∃ row ∈ fixtureRows, ∃ r ∈ row.report, .src "value" ∈ r.state) ∧
      ∃ row ∈ fixtureRows, ∃ r ∈ row.report, .old "total" ∈ r.state := by decide

/-- `square` is a committed row that is not proved and is readable, so the failures below come
from the changed state names alone. -/
theorem square_readable :
    square ∈ fixtureRows ∧ (square.status != "proved") = true ∧
      square.readable declared = true := by decide

/-- A name the fixture contract does not declare. -/
theorem undeclared_unreadable :
    "balance" ∉ declared ∧
      (withState square [.src "a", .src "balance"]).readable declared = false := by decide

/-- Names of the prover, not of the source: a position and an inaccessible variable. -/
theorem internal_unreadable :
    (withState square [.src "pos(0)"]).readable declared = false ∧
      (withState square [.src "a✝"]).readable declared = false := by decide

/-- `old(...)` does not hide an undeclared or internal name. -/
theorem old_internal_unreadable :
    (withState square [.old "balance"]).readable declared = false ∧
      (withState square [.old "pos(0)"]).readable declared = false := by decide

/-- The goal's check fails once a row with an internal name joins the table. -/
theorem bad_table_rejected :
    (withState square [.src "pos(0)"] :: fixtureRows).all (Row.readable declared) = false := by
  decide

/-- The limit of the check: the report of a `proved` row is not inspected. -/
theorem proved_unchecked (names : List String) (function : String) (first last : Nat)
    (report : Option Report) :
    Row.readable names ⟨function, "proved", first, last, report⟩ = true := rfl

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.rows_nonempty' does not depend on any axioms -/
#guard_msgs in #print axioms rows_nonempty

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.reported_rows' does not depend on any axioms -/
#guard_msgs in #print axioms reported_rows

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.classes_covered' depends on axioms: [propext] -/
#guard_msgs in #print axioms classes_covered

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.classes_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms classes_exact

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.state_names_occur' depends on axioms: [propext] -/
#guard_msgs in #print axioms state_names_occur

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.square_readable' depends on axioms: [propext] -/
#guard_msgs in #print axioms square_readable

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.undeclared_unreadable' depends on axioms: [propext] -/
#guard_msgs in #print axioms undeclared_unreadable

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.internal_unreadable' does not depend on any axioms -/
#guard_msgs in #print axioms internal_unreadable

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.old_internal_unreadable' does not depend on any axioms -/
#guard_msgs in #print axioms old_internal_unreadable

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.bad_table_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms bad_table_rejected

/-- info: 'Solidity.Examples.NonVacuity.FailureReports.proved_unchecked' does not depend on any axioms -/
#guard_msgs in #print axioms proved_unchecked

end Solidity.Examples.NonVacuity.FailureReports
