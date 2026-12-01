import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The memoryCopy recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem memoryCopy_total : BranchTotal .memoryCopy := branch_total .memoryCopy

end Solidity.Backend.CompilerTotalWide
