import Solidity.Correctness.Lowering.Sim.Match.AssociationV2

/-! Statement-level checks and the trivial frozen-association embedding.
These supply no full compatibility, initial-matching, coverage or provenance
proof for the proposed association contract. -/
namespace Solidity.Examples.Lowering.Sim.AssociationV2

/-- The proposed compatibility, initial matching and coverage obligations form
one well-typed proposition, not a claimed theorem. -/
example : Prop := Solidity.Correctness.Lowering.Sim.AssociationV2.Contract

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

/-- The existing association enters only the preserved branch of the new one. -/
example (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ)
    (h : Solidity.Correctness.Lowering.Sim.Assoc b u m) :
    Solidity.Correctness.Lowering.Sim.AssociationV2.AssocV2 b u m :=
  Solidity.Correctness.Lowering.Sim.AssociationV2.of_assoc h

end Solidity.Examples.Lowering.Sim.AssociationV2
