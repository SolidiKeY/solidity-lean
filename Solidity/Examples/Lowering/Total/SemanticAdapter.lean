import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! Interface checks only: no candidate boundary, exhaustion semantics or
canonical goal binding is installed by the versioned draft. -/
namespace Solidity.Examples.Lowering.Total.SemanticAdapter
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3

#guard Outcome.exhausted != Outcome.completed (.success [])
#guard Outcome.exhausted != Outcome.completed (.revert [])
#check LowerLoopsCorrectContractV3Draft
#check CoupledRefinement
#check CoupledRefinement.legacy
#check CoupledRefinement.rich
#check CoupledRefinement.need_eq
#check Solidity.Roadmap.Cert.need_ok
#check Solidity.Roadmap.Cert.back
#check LowerLoopsCorrectContractV3Draft.v1
#check LowerLoopsCorrectContractV3Draft.initial
#check LowerLoopsCorrectContractV3Draft.bound
#check Solidity.Correctness.Lowering.Total.LowerLoopsCorrectContractV2

end Solidity.Examples.Lowering.Total.SemanticAdapter

/-! The annotation-preserving interface keeps the frozen obligation explicit.
These are signature checks, not witnesses for the proposed contract. -/
namespace Solidity.Examples.Lowering.Total.SemanticAdapter.AnnotationInput
open Solidity.Correctness.Lowering.Total.AnnotationInputProposal

#check Specification
#check Matches
#check SimulatesAt
#check InitialMatching
#check Bound
#check ProposedContract
#check RetainedObligations
#check ProposedContract.productionCoverage
#check ProposedContract.sourceExecutions
#check ProposedContract.sourceResources
#check ProposedContract.legacyPolicy
#check ProposedContract.sourceProjection
#check ProposedContract.initial
#check ProposedContract.bound

end Solidity.Examples.Lowering.Total.SemanticAdapter.AnnotationInput
