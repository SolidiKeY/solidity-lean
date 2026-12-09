import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Match.CompositionV2

/-!
# The elaborator kernel, total, with induction over its generators (v2, H9591)

Additive: `elabKernelTotal` is unchanged. Version 2 adds, at every contract,
`CompositionV2.AssembledInduction`: predicates on the runs of the knot's three
generators (`hoist`, `elabStmtP`, `elabCallRet`) that the arms keep over every
assembled record hold of the knot. Version 1's induction clause ranges over
every record and constrains five fields, so it cannot carry a predicate through
an arm that calls another field. Proving the added clause belongs to the
knot's totalization (w1-kernel-total).
-/

namespace Solidity.Goals

open Solidity

/-- **The elaborator kernel, total, v2**: version 1 and induction over the
runs of the three generators at assembled records. -/
@[goal Solidity.elabKernel_totalV2 "w1-kernel-total"]
def elabKernelTotalV2 : Prop :=
  elabKernelTotal ∧
    ∀ [FreshNames] (C : Contract), Correctness.Lowering.Sim.CompositionV2.AssembledInduction C

end Solidity.Goals
