import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Match.CompositionV2

/-!
# The elaborator kernel, total, with induction over its generators (v2, H9591)

Additive: `elabKernelTotal` is unchanged. Its induction clause ranges over
every record and constrains five fields, so it cannot carry a predicate through
an arm that calls another field. Version 2 adds `AssembledInduction` at every
contract; proving it belongs to the knot's totalization (w1-kernel-total-v2).
-/
namespace Solidity.Goals

/-- **The elaborator kernel, total, v2**: version 1 and induction over the
runs of the three generators (`hoist`, `elabStmtP`, `elabCallRet`) at assembled records. -/
@[goal Solidity.elabKernel_totalV2 "w1-kernel-total-v2"]
def elabKernelTotalV2 : Prop :=
  elabKernelTotal ∧
    ∀ [FreshNames] (C : Contract), Correctness.Lowering.Sim.CompositionV2.AssembledInduction C

end Solidity.Goals
