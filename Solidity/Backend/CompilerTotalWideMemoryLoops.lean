import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The memoryLoops recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem memoryLoops_total : BranchTotal .memoryLoops := branch_total .memoryLoops

end Solidity.Backend.CompilerTotalWide
