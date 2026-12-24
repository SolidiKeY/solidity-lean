import Solidity.Calculus.ProvesSound
import Solidity.Calculus.Sound.LoopAnnUnwind.Premise

/-!
# The soundness case of a rule that unwinds an annotated loop

`loopStep` unwinds `while (c) body` only where its annotation says so (`LoopUnwind`); a loop
annotated `inv` has the invariant rule alone.  `Proves.sound_loopTurns` is what a constructor
of `Proves` that unwinds it needs, from the premise `H ⊢ ⟨[ loopTurns a' c body n ]⟩ …` to
`H ⊢ ⟨[ while (c) body; ω ]⟩ …`.  Nothing is registered here.  In `Proves.sound_of`, which
cannot import this file, its proof is the case: `Hyps.wrap_mono` of `Premise.sound_loopTurns`.

**Where the constructor holds.**  The lemma is for every annotation `a`.  The constructor
should ask for `a = .inv …` and the full rule set: a program of the `solkey` fragment has only
`auto` loops, so `Proves.toSolkey` and `Proves.solkey_blocked` then have no such case.

**The annotation of the loop left** is the rule's argument `a'`: the written invariant; that
invariant with a conjunct that holds from the second head on; or `unwind k`, `k` turns more.

**Automatic search.**  The walk follows `Stmt.step`, which does not unwind a loop annotated
`inv` (`loopStep_inv_ne_unfold`), so it never uses the rule by itself.  A tactic that does must
take `n` and `a'` from its user, with `n ≥ 1` (`n = 0` only changes the annotation) and `a'`
not `auto`, which the walk unwinds without a bound.
-/

namespace Solidity
open Solidity (Modality)

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- **The soundness case of the rule**: behind any context `H`, with the rest `ω`, the frames
`κ` and the postcondition `φ`, the goal with `n` turns written out gives the goal with the
annotated loop.  `h` is the induction hypothesis of the premise, shaped as `Proves.unfold`'s. -/
theorem Proves.sound_loopTurns {Γ₀ Γ₂ Γ₃ : Ctx} {H : Hyps C Γ₀ Γ} {m : Modality} (n : Nat)
    {a : LoopAnn C Γ} (a' : LoopAnn C Γ) {c : Val C Γ .bool} {body : Prog C Γ Γ₁}
    {ω : Prog C Γ Γ₂} {κ : Frames C Γ₂ Γ₃} {φ : Fml C Γ₃}
    (h : ∀ σ, holds σ (H.wrap (.modal m (.cons (loopTurns a' c body n) .nil)
      (.pop .capture .refl (.seq ω κ)) φ))) :
    ∀ σ, holds σ (H.wrap (.modal m (.cons (.loop a c body) ω) κ φ)) :=
  fun σ => H.wrap_mono
    (fun τ hτ => (Premise.sound_loopTurns (m := m) n a a' c body τ).sound ω κ φ hτ) σ (h σ)

/-- info: 'Solidity.Proves.sound_loopTurns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proves.sound_loopTurns

end Solidity
