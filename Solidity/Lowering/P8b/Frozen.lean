import Solidity.Roadmap.Contracts

/-! Frozen P8b consumer interface: types and undischarged record obligations
only. A SourceSpec argument is not evidence that P8a has been delivered. -/
namespace Solidity.Lowering.P8b.Frozen
open Roadmap

/-- EXPLICIT P8a PREMISE. The concrete independent Source specification and
its admitted-profile interpretation must come from the P8a producer. -/
structure SourceInput where
  source : SourceSpec

structure Producer (A : SourceInput) (I : IntrinsicSpec) extends Lowering A.source I

end Solidity.Lowering.P8b.Frozen
