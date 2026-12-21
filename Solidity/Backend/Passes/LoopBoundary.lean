import Solidity.Backend.Passes.CoreBoundary
import Solidity.Backend.Passes.MappedTail
import Solidity.Evm.MemoryLoopScopeBudget

/-! Exact reached-cost adapters over the published loop certificates. Source
prefix capacity, cost/heap-extension witnesses and actual maps stay correlated.
No loop algorithm, evaluator or representation is introduced here. -/
namespace Solidity.Backend.Passes
open Evm Evm.Compiler
variable {C : Contract} {b L frame : Nat} {Γ Δ Ξ : Ctx}
  {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ}
  {base : Nat → Fin W} {σ : State C Γ} {m : Machine}

/-- Every successful scope cost is zero or an ACTUAL reached allocation demand.
The selected condition and successful prefix runs remain in the constructors. -/
theorem scope_cost_prefix {G : Frag Δ} {code : List Instr}
    {hp : Memory.LoopScopes.ProgCert b F G P code}
    {o : Solidity.Out C σ.H Δ} {amount : Nat}
    (hc : Memory.LoopScopes.Cost hp σ o amount) :
    amount = 0 ∨ Memory.LoopScopes.Demand hp σ amount := by
  induction hc using Memory.LoopScopes.Cost.rec
    (motive_1 := fun {Γ Δ F G s code} hs σ o amount _ =>
      amount = 0 ∨ Memory.LoopScopes.StmtDemand hs σ amount) with
  | base hc =>
    exact .inr (.base (Memory.LoopScopes.base_success_demand _ (.base hc)))
  | block ho hc ih =>
    rcases ih with hz | hd
    · exact .inl hz
    · exact .inr (.block hd)
  | iteTrue hv ho hc ih =>
    rcases ih with hz | hd
    · exact .inl hz
    · exact .inr (.iteTrue hv hd)
  | iteFalse hv ho hc ih =>
    rcases ih with hz | hd
    · exact .inl hz
    · exact .inr (.iteFalse hv hd)
  | nil => exact .inl rfl
  | cons ho hc ht ihs iht =>
    rcases iht with hzTail | hdTail
    · rcases ihs with hz | hd
      · exact .inl (by rw [hz,hzTail])
      · exact .inr (by simpa only [hzTail,Nat.add_zero] using Memory.LoopScopes.Demand.head hd)
    · exact .inr (.tail ho hc hdTail)

theorem scope_cost_allocation_input {G : Frag Δ} {code : List Instr}
    {hp : Memory.LoopScopes.ProgCert b F G P code}
    {o : Solidity.Out C σ.H Δ} {amount : Nat}
    (room : Memory.LoopScopes.Room hp frame σ base m)
    (hc : Memory.LoopScopes.Cost hp σ o amount) :
    Memory.AllocationInput b frame amount σ base m := by
  rcases scope_cost_prefix hc with hz | hd
  · exact .inl hz
  · exact room amount hd



theorem loop_scopes_memory_link (left : Memory.LoopScopes.CompiledProg b F P)
    (right : Memory.CompiledProg b left.frag Q)
    (capacity : b + Memory.frameNeedProg Q ≤ frame)
    (nonallocating : Memory.hasAllocation Q = false) :
    MappedBoundaryLink (.memoryLoopScopes left) (.memory right) L frame base σ m := by
  intro o mid selected _ _ output
  rcases output with ⟨amount,ext,hcost,state,hbase,hgrowth⟩
  exact ⟨state,capacity,.inl (Memory.allocationCostProg_zero Q nonallocating o.st)⟩


end Solidity.Backend.Passes
