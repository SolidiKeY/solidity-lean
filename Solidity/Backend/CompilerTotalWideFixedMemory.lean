import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The fixedMemory recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem fixedMemory_total : BranchTotal .fixedMemory := branch_total .fixedMemory

end Solidity.Backend.CompilerTotalWide
