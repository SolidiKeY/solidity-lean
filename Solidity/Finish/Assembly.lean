import Solidity.Goals.Finish
import Solidity.Theorems
import Solidity.Backend.CompilerEndpoint
import Solidity.Hash.CompilerCorrect.Prefix
import Solidity.Calculus.RuleShapes
import Solidity.Backend.CompilerTotal

namespace Solidity.Finish

/-- `projectFinished` from its two remaining components, kept abstract. -/
theorem project_finished_of_open (hLoops : Solidity.Goals.lowerLoopsCorrect)
    (hPanic : Solidity.Goals.runCarriesPanicCodes) : Solidity.Goals.projectFinished :=
  ⟨fun hP hm hL => Solidity.Main.compiler_correct hP hm hL,
    Solidity.Backend.compiler_endpoint_correct, hLoops,
    Solidity.Hash.compiler_correct_collisionFree, hPanic,
    Solidity.RuleShapes.taclets_partitioned, Solidity.Backend.compiler_total⟩

end Solidity.Finish
