import Solidity.Calculus.SoundLoops
import Solidity.Calculus.ProvesSound

/-!
# Turns of a loop that keeps its annotation are sound

`loopStep` unwinds `while (c) body` only where its annotation says so (`LoopUnwind`): a loop
with a written invariant has the invariant rule alone.  Here is what a rule that unwinds any
loop needs.  Nothing here is registered: no constructor of `Proves` and no arm of `Stmt.step`
uses it.

* `loopTurns a' c body n` is `n` turns written out, each `if (c) { { body } … }`, then
  `while (c) body` annotated `a'`.  `loopAnnUnwindStep a' c body` is the premise of one turn,
  `whileUnwind`'s with `a'` for the annotation left (`loopUnwindStep_eq`).
* `Premise.sound_loopTurns`: it is sound for a loop with any annotation `a`, under either
  modality, in every typed state: a run reads no annotation.
* `Proves.sound_loopTurns` is the soundness case of a constructor of `Proves` with the premise
  `H ⊢ ⟨[ loopTurns a' c body n ]⟩ …` and the conclusion `H ⊢ ⟨[ while (c) body; ω ]⟩ …`.

**The annotation of the loop left** is the rule's argument `a'`.  Three choices matter: the
written invariant, which the invariant rule then takes; that invariant with a conjunct that
holds from the second head on; `unwind k`, which ends the loop after `k` more turns.

**Why a search with this rule ends.**  The number of turns is an argument of the rule, so one
use writes out `n` turns and no more.  A kept invariant does not start another use by itself:
`Stmt.step` never unwinds it (`loopStep_inv_ne_unfold`), and `unwind k` counts down to
`loopExit`.  Only `auto` may go on, as it does today, so a strategy must not choose it for `a'`.
-/

namespace Solidity
open Solidity (Modality)

variable {C : Contract} {Γ Γ₁ : Ctx}

/-- `n` turns of `while (c) body` written out, then the loop annotated `a'`:
`if (c) { { body } if (c) { { body } while (c) body } }` for `n = 2`. -/
def loopTurns (a' : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) : Nat → Stmt C Γ Γ
  | 0 => .loop a' c body
  | n + 1 => .ite c (.cons (.block body) (.cons (loopTurns a' c body n) .nil)) .nil

/-- One turn of a loop with any annotation: `⟨[ while (c) body ]⟩ ⇝
⟨[ if (c) { { body } while (c) body } ]⟩`, the loop left annotated `a'`. -/
def loopAnnUnwindStep (a' : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    Premise C Γ Γ :=
  .unfold (.cons (loopTurns a' c body 1) .nil) .refl

/-- `whileUnwind`'s premise is this one, at the annotation it leaves. -/
theorem loopUnwindStep_eq (u : LoopUnwind) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    loopUnwindStep u c body = loopAnnUnwindStep u.after c body := rfl

/-- The step `Stmt.step` takes on a loop annotated `unwind (n + 1)` is this one too, so past
the loop the derivation of a program so annotated is the one this rule starts. -/
theorem step_unwind_eq (k n : Nat) (m : Modality) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    Stmt.step k m (.loop (.unwind (n + 1)) c body) = loopAnnUnwindStep (.unwind n) c body := rfl

/-- **The turns written out run as the loop**, whatever annotation either loop carries. -/
theorem Stmt.runSt_loopTurns (a a' : LoopAnn C Γ) (c : Val C Γ .bool) (body : Prog C Γ Γ₁) :
    ∀ (n : Nat) (σ : State C Γ),
      Stmt.runSt σ (loopTurns a' c body n) = Stmt.runSt σ (.loop a c body)
  | 0, σ => Stmt.runSt_loop_ann σ a' a c body
  | n + 1, σ => by
    unfold loopTurns
    rw [Stmt.runSt_ite, Stmt.runSt_loop_unfold]
    cases c.evalT σ with
    | error => rfl
    | ok v =>
      cases v with
      | false => rfl
      | true =>
        show (Prog.runSt σ (.cons (.block body) (.cons (loopTurns a' c body n) .nil))).map
          (State.drop (Prog.cons (.block body) (.cons (loopTurns a' c body n) .nil)).ext) = _
        rw [TRes.map_drop_self, Prog.runSt_cons, Stmt.runSt_block]
        cases (Prog.runSt σ body).map (State.drop body.ext) with
        | error => rfl
        | ok τ =>
          show Prog.runSt τ (.cons (loopTurns a' c body n) .nil) = _
          rw [Prog.runSt_single]
          exact Stmt.runSt_loopTurns a a' c body n τ

/-- **`n` turns of a loop with any annotation are sound**, under either modality. -/
theorem Premise.sound_loopTurns {m : Modality} (n : Nat) (a a' : LoopAnn C Γ)
    (c : Val C Γ .bool) (body : Prog C Γ Γ₁) (σ : State C Γ) :
    Premise.Runs m (.loop a c body) (.unfold (.cons (loopTurns a' c body n) .nil) .refl) σ := by
  refine Premise.sound_unfold σ ?_
  rw [Prog.runSt_single, TRes.map_drop_self]
  exact Stmt.runSt_loopTurns a a' c body n σ

/-- **One turn of a loop with any annotation is sound**: `Premise.sound_whileUnwind` for every
annotation, before and after. -/
theorem Premise.sound_loopAnnUnwind {m : Modality} (a a' : LoopAnn C Γ) (c : Val C Γ .bool)
    (body : Prog C Γ Γ₁) (σ : State C Γ) :
    Premise.Runs m (.loop a c body) (loopAnnUnwindStep a' c body) σ :=
  Premise.sound_loopTurns 1 a a' c body σ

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

/-- A kept invariant is not unwound again: no premise `Stmt.step` gives a loop annotated
`inv` is a program. -/
theorem loopStep_inv_ne_unfold (k : Nat) (m : Modality) (I : Val C Γ .bool)
    (dec : Option (Val C Γ .uint)) (brk : Bool) (qs : List (LoopQ C Γ)) (c : Val C Γ .bool)
    (body : Prog C Γ Γ₁) {Δ : Ctx} (P : Prog C Γ Δ) (e : Ext Γ Δ) :
    Stmt.step k m (.loop (.inv I dec brk qs) c body) ≠ .unfold P e := by
  show loopStep k m (.inv I dec brk qs) c body ≠ _
  unfold loopStep
  cases body.frame with
  | none => nofun
  | some f => cases m <;> cases dec <;> nofun

/-- info: 'Solidity.Premise.sound_loopTurns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Premise.sound_loopTurns

/-- info: 'Solidity.Premise.sound_loopAnnUnwind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Premise.sound_loopAnnUnwind

/-- info: 'Solidity.Proves.sound_loopTurns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Proves.sound_loopTurns

/-- info: 'Solidity.loopStep_inv_ne_unfold' depends on axioms: [propext] -/
#guard_msgs in #print axioms loopStep_inv_ne_unfold

end Solidity
