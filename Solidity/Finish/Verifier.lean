import Solidity.Finish.VerifierAssembly
import Solidity.Finish.Taclets

namespace Solidity.Finish

/-- The verifier finish line holds. -/
theorem verifier_finished : Solidity.Goals.verifierFinished :=
  verifier_finished_of_claimed storage_memory_taclets_claimed

end Solidity.Finish
