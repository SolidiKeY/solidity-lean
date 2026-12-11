import Solidity.Goals.Verifier
import Solidity.Finish.Calculus
import Solidity.Calculus.RuleShapes
import Solidity.Correctness.IntrinsicSession.Storage
import Solidity.Correctness.IntrinsicSession.Main

/-! Assembly of the verifier finish line (plan step `vf1-verifier-assembly`):
`verifierFinished` from the taclet-claim component, with the other four conjuncts
supplied by their existing theorems. -/

namespace Solidity.Finish

/-- `verifierFinished` holds once the storage and memory taclets are claimed. -/
theorem verifier_finished_of_claimed (h : Solidity.Goals.storageMemoryTacletsClaimed) :
    Solidity.Goals.verifierFinished :=
  ⟨calculus_sound, Solidity.RuleShapes.taclets_partitioned, h,
    Solidity.Semantics.IntrinsicSession.storage_accounting_correct,
    Solidity.Semantics.IntrinsicSession.session_semantics_correct⟩

end Solidity.Finish
