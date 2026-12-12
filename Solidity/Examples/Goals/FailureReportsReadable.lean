import Solidity.Goals.FailureReportsReadable

/-! Check for the plan goal `failureReportsReadable`. -/

namespace Solidity.Goals.FailureReports

theorem fixtures_readable : Solidity.Goals.failureReportsReadable := by
  unfold Solidity.Goals.failureReportsReadable; decide

-- The check rejects a report outside its function, a non-source name, an
-- unlisted class, and a non-proved row without a report.
#guard !(Row.readable declared ⟨"set", "pending", 8, 10, some ⟨11, [], "search-budget"⟩⟩)
#guard !(Row.readable declared ⟨"set", "pending", 8, 10, some ⟨9, [.src "pos(0)"], "search-budget"⟩⟩)
#guard !(Row.readable declared ⟨"set", "pending", 8, 10, some ⟨9, [.old "x✝"], "search-budget"⟩⟩)
#guard !(Row.readable declared ⟨"set", "pending", 8, 10, some ⟨9, [], "stuck"⟩⟩)
#guard !(Row.readable declared ⟨"set", "pending", 8, 10, none⟩)

end Solidity.Goals.FailureReports

namespace Solidity.Goals

/--
info: proved Solidity.Goals.failureReportsReadable ← Solidity.Goals.FailureReports.fixtures_readable plan ag3-failure-reports
-/
#guard_msgs in
#roadmap_goal failureReportsReadable

/-- info: 'Solidity.Goals.FailureReports.fixtures_readable' does not depend on any axioms -/
#guard_msgs in
#print axioms Solidity.Goals.FailureReports.fixtures_readable

end Solidity.Goals
