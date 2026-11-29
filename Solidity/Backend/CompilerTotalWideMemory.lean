import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The memory recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem memory_total : BranchTotal .memory := branch_total .memory

end Solidity.Backend.CompilerTotalWide
