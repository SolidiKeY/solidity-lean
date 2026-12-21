import Solidity.Backend.InternalFlow.RuntimeFrameResult

/-! Export a reached memory reference into an old caller binding. Pointer
identity is derived from the actual reached representation, not guessed from
an allocation frontier. The heap and all post-body fields survive scope drop;
no preservation of pre-call heap contents or fragile storage liveness follows.
-/
namespace Solidity.Backend.InternalFlow.RuntimeFrame.Reference
open Evm Evm.Memory
variable {C : Contract} {Γ Δ : Ctx} {R : RefTy}

def code (b : Nat) (scope : Ext Γ Δ) (destination : Idx Γ (.mem R))
    (result : Idx Δ (.mem R)) : List Instr :=
 [.mload (cellOf b result), .mstore (cellOf b (destination.ext scope))]

theorem allocator {L b frame : Nat} {F : Frag Δ}
    {σ : State C Δ} {base : Nat → Fin W} {m : Machine}
    (represented : StateRepr L b frame F σ base m)
    (scope : Ext Γ Δ) (destination : Idx Γ (.mem R)) (result : Idx Δ (.mem R)) :
 GrowsAllocator b frame 0 σ base m
   ((σ.setLocal (destination.ext scope) (TEnv.get result σ.env)).drop scope) base
   (writeMachine m (cellOf b destination) (m.mem (cellOf b result))) := by
 intro cursor positive allocation space
 have lower : 0 < cellOf b destination :=
   Nat.lt_of_lt_of_le positive (le_lvl b destination)
 have upper : cellOf b destination < frame := by
   have h := lvl_lt b (destination.ext scope)
   have hn := represented.locals
   simp only [lvl_ext] at h
   exact Nat.lt_of_lt_of_le h hn
 simpa only [Nat.add_zero] using
   allocation.localWrite (cellOf b destination) lower upper (m.mem (cellOf b result))



end Solidity.Backend.InternalFlow.RuntimeFrame.Reference
