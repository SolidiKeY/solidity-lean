import Solidity.Goals.OffCriticalPath

/-! The approved controls contract, using the full classifier inventory (H3449; re-approved by H4586). -/

namespace Solidity.Controls

/-- Every classified, registered control is outside the complete reflexive-transitive
source import closure of the finish assembly. Metadata is freshly validated in the example. -/
theorem classified_off_path : ∀ control, classifiedControl control →
    ¬ ImportClosure sourceImports "Solidity.Finish.Assembly" control :=
  (namedCertificate Source.lookup Source.edges Source.inventory "Solidity.Finish.Assembly"
    Source.root_lookup Source.root_bound).offPath

/-- The exact registered roadmap goal, with no disjointness or reachability premise. -/
theorem off_critical_path : Solidity.Goals.controlsOffCriticalPath := classified_off_path

end Solidity.Controls
