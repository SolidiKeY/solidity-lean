import Solidity.Finish.VerifierAssembly
import Solidity.Finish.Taclets

/-! The verifier finish line: the assembled components applied to the claimed
storage and memory taclets. -/

namespace Solidity.Finish

/-- The verifier finish line holds. -/
theorem verifier_finished : Solidity.Goals.verifierFinished :=
  verifier_finished_of_claimed storage_memory_taclets_claimed

end Solidity.Finish
