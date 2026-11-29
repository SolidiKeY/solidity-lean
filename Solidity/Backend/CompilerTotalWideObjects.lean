import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The objects recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem objects_total : BranchTotal .objects := branch_total .objects

end Solidity.Backend.CompilerTotalWide
