import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Match.CompositionV2

/-!
# The elaborator kernel, total, with induction over its generators (v2, H9591)

The unchanged `elabKernelTotal` induction clause constrains five fields of every record,
so it cannot carry a predicate through an arm calling another field. V2 adds `AssembledInduction`
at every contract; its proof belongs to knot totalization (w1-kernel-total-v2).
-/
namespace Solidity.Goals

/-- **The elaborator kernel, total, v2**: version 1 and induction over the
runs of the three generators (`hoist`, `elabStmtP`, `elabCallRet`) at assembled records. -/
@[goal Solidity.elabKernel_totalV2 "w1-kernel-total-v2"]
def elabKernelTotalV2 : Prop :=
  elabKernelTotal ∧
    ∀ [FreshNames] (C : Contract), Correctness.Lowering.Sim.CompositionV2.AssembledInduction C

end Solidity.Goals
