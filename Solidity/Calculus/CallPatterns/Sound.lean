import Solidity.Goals.ExternalCallPatterns

/-! The proof of `Solidity.Goals.externalCallPatterns`. -/

namespace Solidity.CallPatterns

open Semantics

/-- Without `standardERC20` the pattern and SafeERC20 part on empty data. -/
theorem SafeCall.run_ne_safe_of_empty {C : Contract} {Γ : Ctx} (c : SafeCall C Γ)
    (σ : State C Γ) (h : c.outcome σ = some (.ok [])) : c.stmt.runR σ ≠ c.safeResult σ := by
  rw [run]
  unfold safeResult resultBy
  rw [h]
  simp [strictAccepts, safeAccepts]

/-- A token that keeps its books but takes a fee of one: `2` sent, `1` credited. -/
def feeMove : TokenMove :=
  ⟨fun _ => 10, fun a => if a = 0 then 8 else if a = 1 then 11 else 10, 0, 1, 2, 1⟩

theorem feeMove_accounting : feeMove.Accounting := by
  refine ⟨by decide, rfl, rfl, fun a h0 h1 => ?_⟩
  have h0' : a ≠ 0 := h0
  have h1' : a ≠ 1 := h1
  simp [feeMove, h0', h1']

theorem feeMove_breaks : feeMove.post feeMove.dst ≠ feeMove.pre feeMove.dst + feeMove.amount := by
  decide

theorem ProtocolAssumption.deny_refuses (used : List ProtocolAssumption) (key : ProtocolAssumption)
    (h : key ∈ used) : ProtocolAssumption.allows [] [key] used = false := by
  cases hk : ProtocolAssumption.allows [] [key] used
  · rfl
  · exact absurd ((ProtocolAssumption.allows_iff _ _ _).1 hk |>.2 key h) (by simp)

theorem ProtocolAssumption.require_refuses (used : List ProtocolAssumption)
    (key : ProtocolAssumption) (h : key ∉ used) :
    ProtocolAssumption.allows [key] [] used = false := by
  cases hk : ProtocolAssumption.allows [key] [] used
  · rfl
  · exact absurd ((ProtocolAssumption.allows_iff _ _ _).1 hk |>.1 key (by simp)) h

theorem externalCallPatterns_sound : Solidity.Goals.externalCallPatterns :=
  ⟨fun _ _ c σ => c.run_safe σ,
   fun _ _ c σ h => c.run_ne_safe_of_empty σ h,
   fun _ _ c J σ exit => c.callbackFree J σ exit,
   fun _ _ c σ => c.run σ,
   fun m self h => m.mirror_in self h,
   fun m self h => m.mirror_out self h,
   ⟨feeMove, feeMove_accounting, feeMove_breaks⟩,
   fun _ _ call σ => call.run σ,
   fun _ _ call J σ exit => call.callbackAccounting J σ exit,
   ProtocolAssumption.deny_refuses,
   ProtocolAssumption.require_refuses⟩

end Solidity.CallPatterns
