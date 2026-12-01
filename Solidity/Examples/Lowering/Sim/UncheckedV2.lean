import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2

namespace Solidity.Examples.Lowering.Sim.UncheckedV2
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering

example : diagramV3.Assoc Coverage.uncheckedBody Coverage.uncheckedEmitted
    Solidity.Lowering.V07.ContextMap.empty := UncheckedV2.unchecked_associated

example (b : Body) (u : Emitted) (m : Solidity.Lowering.V07.ContextMap b.ctx u.Γ)
    (h : AssociationV2.AssocV2 b u m) : diagramV3.Assoc b u m :=
  UncheckedV2.of_assocV2 h

example [FreshNames] : diagramV3.FrameTotal := UncheckedV2.frame_matching

#print axioms UncheckedV2.unchecked_associated
#print axioms UncheckedV2.initial_matching
#print axioms UncheckedV2.frame_matching
#print axioms UncheckedV2.empty_normalization

end Solidity.Examples.Lowering.Sim.UncheckedV2
