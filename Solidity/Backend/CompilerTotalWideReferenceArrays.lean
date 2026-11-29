import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The referenceArrays recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem referenceArrays_total : BranchTotal .referenceArrays := branch_total .referenceArrays

end Solidity.Backend.CompilerTotalWide
