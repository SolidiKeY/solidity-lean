import Solidity.Site.Playground.LoopReturnClosed

open Solidity.Site.Playground.LoopReturnProof

/--
info: 'Solidity.Site.Playground.LoopReturnProof.hasLoopReturnEq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms hasLoopReturnEq

/--
info: 'Solidity.Site.Playground.LoopReturnProof.hasLoopReturn_unrollStmt_of_returnEq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms hasLoopReturn_unrollStmt_of_returnEq

/--
info: 'Solidity.Site.Playground.LoopReturnProof.any_hasLoopReturn_unrollLoops_of_returnEq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms any_hasLoopReturn_unrollLoops_of_returnEq
