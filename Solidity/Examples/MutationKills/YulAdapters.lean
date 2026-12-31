import Solidity.Yul.Adapters.ComputedFrameHeap
import Solidity.Source.Semantics

/-!
# Mutation kills: Yul adapters

`prepare_placement_error` is a law of `ComputedFrameHeap.prepare` (`Yul/Adapters/`) that
one small change of the definition breaks, where the modules depending on the definition
still checked.  Its docstring names the change; `prepare_scalarHeap` is one instance.
-/

namespace Solidity.MutationKillsYulAdapters
open Solidity.Yul Solidity.Yul.Adapters Solidity.Yul.Views
open Solidity.Backend.MemoryOps.Physical Solidity.Evm.TryByteImage

variable {E : Source.Env} {Ξ : Source.RCtx} {C : Contract} {Γ : Ctx}

/-- A heap without a computed placement is reported with the placement's own reason.
Mutant: `prepare` answers `.frameRoom 0 0` for every placement error. -/
theorem prepare_placement_error (s : Source.EMState E Ξ) (carrier : FrameMem C Γ)
    (residual : ByteView) (fits : MemoryAgreement.Fits carrier residual)
    {reason : ComputedPlacement.Error}
    (failed : ComputedPlacement.prepare s.2.heap = .error reason) :
    ComputedFrameHeap.prepare s carrier residual fits = .error (.placement reason) := by
  unfold ComputedFrameHeap.prepare
  rw [failed]

/-- A state whose heap holds a `bool`, which is no memory object, at address `0`. -/
def scalarHeap : Source.EMState ⟨[]⟩ [] :=
  (.nil, { Source.St.init ⟨[]⟩ with
    heap := (Source.Heap.empty.alloc ⟨.bool, .val (.bool true)⟩).1 })

/-- The premise above is met: whatever the frame, `prepare` reports the unsupported
address `0` of `scalarHeap`. -/
theorem prepare_scalarHeap (carrier : FrameMem C Γ) (residual : ByteView)
    (fits : MemoryAgreement.Fits carrier residual) :
    ComputedFrameHeap.prepare scalarHeap carrier residual fits =
      .error (.placement (.unsupported [0])) :=
  prepare_placement_error scalarHeap carrier residual fits rfl

end Solidity.MutationKillsYulAdapters

/-- info: 'Solidity.MutationKillsYulAdapters.prepare_placement_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulAdapters.prepare_placement_error
/-- info: 'Solidity.MutationKillsYulAdapters.prepare_scalarHeap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsYulAdapters.prepare_scalarHeap
