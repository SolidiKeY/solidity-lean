import Solidity.Backend.Passes.Bytes.FullMachine.Intrinsic

/-!
# Lossless source/intrinsic observations (H2944)

Retain the existing full typed source result alongside the intrinsic machine
result. In particular source halt tags and revert payloads are not reconstructed
from intrinsic revert/fault. Both evaluators remain unchanged. Byte observations
are independent (the raw byte core imports neither this module nor the source
runner); their full agreement and completion policy remain separate obligations.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine

structure SourceIntrinsic (C : Contract) (H : HTy) (Δ : Ctx) where
  source : TRes (Solidity.Out C H Δ)
  intrinsic : Evm.Out

/-- Defined for every source state and intrinsic input, with no entry premise. -/
noncomputable def observe {C : Contract} {Γ Δ : Ctx}
    (P : Solidity.Prog C Γ Δ) (σ : Solidity.State C Γ)
    (ir : List Evm.Instr) (m : Evm.Machine) : SourceIntrinsic C σ.H Δ :=
  ⟨P.run σ, Evm.run ir m⟩

/-- The pair retains both entire independently evaluated results in both directions. -/
theorem observe_eq_iff {C : Contract} {Γ Δ : Ctx}
    (P : Solidity.Prog C Γ Δ) (σ : Solidity.State C Γ)
    (ir : List Evm.Instr) (m : Evm.Machine) (o : SourceIntrinsic C σ.H Δ) :
    observe P σ ir m = o ↔ P.run σ = o.source ∧ Evm.run ir m = o.intrinsic := by
  cases o
  simp only [observe, SourceIntrinsic.mk.injEq]

/-- Existing intrinsic compatibility only: its original Input premise is unchanged.
This is not a byte-entry condition or a source/byte divergence theorem. -/
theorem observed_fault_iff_diverges {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {σ : Solidity.State C Γ} {m : Evm.Machine}
    (input : r.Input L frame base σ m) :
    (observe P σ r.code m).intrinsic = .fault ↔
      (observe P σ r.code m).source = .error .diverge :=
  Intrinsic.fault_iff_diverges r input

#print axioms observe_eq_iff
#print axioms observed_fault_iff_diverges

end Solidity.Backend.Passes.Bytes.FullMachine
