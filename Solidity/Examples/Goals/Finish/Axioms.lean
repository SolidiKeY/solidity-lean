import Solidity.Controls.VerifierPackageIndependent
import Solidity.Finish

/-! The axioms of `project_finished` and of its seven components, recorded once from the proofs
(`#record_axioms`), so that `Examples/Goals/Finish.lean` reads them instead of walking the
proofs again for each status. -/

open Solidity.Controls.VerifierPackage

#record_axioms Solidity.Finish.project_finished
#record_axioms Solidity.Main.compiler_correct
#record_axioms Solidity.Backend.compiler_endpoint_correct
#record_axioms Solidity.XProg.lowerLoops_correct
#record_axioms Solidity.Hash.compiler_correct_collisionFree
#record_axioms Solidity.Semantics.run_panic_codes
#record_axioms Solidity.RuleShapes.taclets_partitioned
#record_axioms Solidity.Backend.compiler_total
