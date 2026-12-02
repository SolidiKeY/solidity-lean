import Solidity.Goals.OffCriticalPath



namespace Solidity.Controls


theorem classified_off_path : ∀ control, classifiedControl control →
    ¬ ImportClosure sourceImports "Solidity.Finish.Assembly" control :=
  (namedCertificate Source.lookup Source.edges Source.inventory "Solidity.Finish.Assembly"
    Source.root_lookup Source.root_bound).offPath


theorem off_critical_path : Solidity.Goals.controlsOffCriticalPath := classified_off_path

end Solidity.Controls
