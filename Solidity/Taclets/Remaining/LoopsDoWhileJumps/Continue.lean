import Solidity.Taclets.Remaining.LoopsUnwound.Continue
import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Walk

/-!
# `invariantDoWhileContinueInFirstIteration`, derived

One turn unwound by `Proves.unwindInv`, the loop left with `I && !first` (`pastFirst`).  The
walk leaves the four leaves of `LoopsUnwound.doWhileContinue`: the body's two as they are, the
exit's two with the end of the rule's scope, an update that pops nothing, in their context.
-/

namespace Solidity.Taclets.Remaining.LoopsDoWhileJumps

open Solidity Solidity.Seq
open scoped Scoped

variable {C : Contract}

/-- The sequent with the last `n` entries of its context moved into the goal; `none` past a
context's start, or at an entry these leaves do not have there. -/
def cut : Nat → {Γ : Ctx} → Hyps C [] Γ → Fml C Γ → Option (SLeaf C)
  | 0, _, H, φ => some ⟨_, H, φ⟩
  | n + 1, _, .pre H a, φ => cut n H (.imp a φ)
  | n + 1, _, .upd H m U, φ => cut n H (.upd m U φ)
  | n + 1, _, .bind H m x t, φ => cut n H (.bind m x t φ)
  | _ + 1, _, _, _ => none

theorem wrap_cut (n : Nat) {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} {l : SLeaf C}
    (h : cut n H φ = some l) : l.2.1.wrap l.2.2 = H.wrap φ := by
  fun_induction cut n H φ with
  | case1 => cases h; rfl
  | case5 => cases h
  | _ => rename_i ih; exact ih h

/-- **An update that pops nothing**, `n` entries before the end of a leaf's context, may be
added. -/
theorem addPop (n : Nat) {Γ Γ' Δ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} {K : Hyps C [] Γ'}
    {χ : Fml C Γ'} {H' : Hyps C [] Δ} {ψ : Fml C Δ} {m : Modality} (d : Proves C .all [] H φ)
    (hK : cut n K χ = some ⟨Δ, .upd H' m (.pop .nil .refl), ψ⟩)
    (hH : cut n H φ = some ⟨Δ, H', ψ⟩) (hm : (K.wrap χ).modalFree = true) :
    Proves C .all [] K χ := by
  refine .closeHolds (fun σ => ?_) hm
  rw [← wrap_cut n hK]
  refine H'.wrap_mono (φ := ψ) (ψ := .upd m (.pop .nil .refl) ψ) (fun τ hτ => ?_) σ ?_
  · exact (holds_upd_popNil m .refl τ ψ).2 hτ
  · rw [wrap_cut n hH]
    exact d.sound σ

end Solidity.Taclets.Remaining.LoopsDoWhileJumps

open Solidity Solidity.Taclets.Remaining Solidity.Taclets.Remaining.LoopsDoWhileJumps
open scoped Scoped

/-- The first turn continues at `i == 1`; the loop left keeps `I && !first`. -/
theorem Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem := by
  sol_prove_unwinding (steps := 512) pastFirst
  case leaf1 => exact LoopsUnwound.doWhileContinue_preserved
  case leaf2 => exact LoopsUnwound.doWhileContinue_continues
  case leaf3 => exact addPop 12 LoopsUnwound.doWhileContinue_sum rfl rfl rfl
  case leaf4 => exact addPop 8 LoopsUnwound.doWhileContinue_exit rfl rfl rfl

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.proved
