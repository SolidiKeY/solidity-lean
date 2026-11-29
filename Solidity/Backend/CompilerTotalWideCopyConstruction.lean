import Solidity.Backend.CompilerTotalWideCommon

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Goals.AcceptedCoverage

/-- The copyConstruction recognizer's entire domain survives public cascade selection,
with exact numeric refusal boundaries for both candidate and selected result. -/
theorem copyConstruction_total : BranchTotal .copyConstruction := branch_total .copyConstruction

end Solidity.Backend.CompilerTotalWide
