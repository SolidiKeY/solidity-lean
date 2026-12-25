import Solidity.Goals.AgentServerAgrees

/-!
# Mutation kills: the agent-server transcript check

`Solidity/Goals/AgentServerAgrees.lean` checks a committed transcript with `agrees`. The controls
in `Solidity/Examples/Goals/AgentServerAgrees.lean` try it on one- and two-row tables whose bad
row comes first, is cached and is `"proved"`, `"missing"` or `"ambiguous"` on the server side.
The checks here fail under the one-change mutants of that module (protocol of
`docs/audits/direction-tools/mutation-run/`) which those controls accept; each docstring lists its
mutants.

Three surviving mutants of `agrees` are equivalent, so no check can fail under them: dropping
`!rows.isEmpty` (a table with a cached row is not empty), and testing `oneShot` in place of
`server` against `"missing"` or against `"ambiguous"` (the row's statuses are already equal).

Nothing here speaks about the server or the recorder: they are JavaScript, and only
`scripts/verify-server.test.mjs` runs them. That test also compares the table with
`scripts/verify-server/fixtures/transcript.json`, so it rejects an edited status or a dropped row.
-/

namespace Solidity.Examples.MutationKills.AgentServer
open Solidity.Goals.AgentServer

/-- **What `agrees` decides**, for every table. Fails when statuses are compared by length or only
as proved against not proved; when only the first row is checked or the last one is skipped; when
fresh rows, rows `"pending"` or `"refuted"` on the server, rows `"proved"` one-shot, calls after
the first or batch candidates are skipped; and when a table of more than two rows is not checked. -/
theorem agrees_iff (rows : List Row) : agrees rows = true ↔
    (∀ r ∈ rows, r.server = r.oneShot ∧ r.server ≠ "missing" ∧ r.server ≠ "ambiguous") ∧
      (∃ r ∈ rows, r.cached = true) ∧ ∃ r ∈ rows, r.cached = false := by
  simp only [agrees, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  cases rows <;> grind

/-- **A row's columns** are call, candidate, function, server, one-shot and cached, in this order.
Fails when `candidate` and `function`, or `server` and `oneShot`, change places in `Row`, and when
`Row` loses its decidable equality. -/
theorem row_columns : (⟨3, "main", "set(uint)", "refuted", "pending", false⟩ : Row) =
    { call := 3, candidate := "main", function := "set(uint)", server := "refuted",
      oneShot := "pending", cached := false } := by decide

-- The goal's statement. Every true closed statement is equivalent to it, so no theorem tells it
-- from a weaker one; this pin fails when the goal gains `∨ True`, compares `agrees transcript`
-- with itself, leaves out the first call or counts the rows only.
/--
info: def Solidity.Goals.agentServerAgrees : Prop :=
agrees transcript = true
-/
#guard_msgs in #print Solidity.Goals.agentServerAgrees

/-- info: 'Solidity.Examples.MutationKills.AgentServer.agrees_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agrees_iff
/-- info: 'Solidity.Examples.MutationKills.AgentServer.row_columns' does not depend on any axioms -/
#guard_msgs in #print axioms row_columns

end Solidity.Examples.MutationKills.AgentServer
