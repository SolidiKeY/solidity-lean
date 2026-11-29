import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The memoryLoopScopes recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem memoryLoopScopes_total : BranchTotal .memoryLoopScopes := branch_total .memoryLoopScopes

end Solidity.Backend.CompilerTotalWide
