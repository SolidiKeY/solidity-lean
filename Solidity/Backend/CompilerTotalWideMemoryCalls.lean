import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The memoryCalls recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem memoryCalls_total : BranchTotal .memoryCalls := branch_total .memoryCalls

end Solidity.Backend.CompilerTotalWide
