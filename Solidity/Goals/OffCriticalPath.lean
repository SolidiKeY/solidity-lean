import Solidity.Tools.Goal
import Solidity.Controls.ImportClosure

/-! The plan goal `controlsOffCriticalPath` (`t2-controls-off-path`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

/-- Every library `*Controls` module reported by the unchanged classifier, validated
against both generated roots (CO1-Q1, H3449; re-approved by H4586), is outside the reflexive-transitive
import closure of the finish assembly, including the assembly itself. -/
@[goal Solidity.Controls.off_critical_path "t2-controls-off-path"]
def controlsOffCriticalPath : Prop :=
  ∀ control : String, Solidity.Controls.classifiedControl control →
    ¬ Solidity.Controls.ImportClosure Solidity.Controls.sourceImports
      "Solidity.Finish.Assembly" control

end Solidity.Goals
