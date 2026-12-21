import Solidity.Backend.Passes.SourceTerminalFailure

/-! Exact INTERNAL divergence transport. Target fault is reflected only
under the original typed Input/payment-free certificate, never by a raw
fault-tail rule. Revert/panic remain separate terminal alternatives. -/
namespace Solidity.Backend.Passes
open Solidity.Evm Solidity.Evm.Compiler
variable {C : Contract} {b L frame : Nat} {Γ Δ Ξ Ω : Ctx}
  {F : Frag Γ} {P : Prog C Γ Δ} {Q : Prog C Δ Ξ} {R : Prog C Ξ Ω}

theorem compilation_fault_iff (a : Compilation b F P)
    {base : Nat → Fin W} {σ : State C Γ} {m : Machine}
    (hi : a.Input L frame base σ m) (hp : Evm.Prog.pays P = false) :
    run a.code m = .fault ↔ P.run σ = .error .diverge := by
  constructor
  · intro ht
    rcases compilation_exact a hi hp with
      ⟨_, _, _, hm, _, _⟩ | ⟨_, hm⟩ | ⟨hs, _⟩
    · rw [ht] at hm
      cases hm
    · rw [ht] at hm
      cases hm
    · exact hs
  · intro hs
    rcases compilation_exact a hi hp with
      ⟨_, _, hs', _, _, _⟩ | ⟨hs' | ⟨_, hs'⟩, _⟩ | ⟨_, ht⟩
    · rw [hs] at hs'
      cases hs'
    · rw [hs] at hs'
      cases hs'
    · rw [hs] at hs'
      cases hs'
    · exact ht




end Solidity.Backend.Passes
