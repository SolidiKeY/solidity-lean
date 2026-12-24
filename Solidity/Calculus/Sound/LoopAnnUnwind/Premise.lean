import Solidity.Calculus.SoundLoops
import Solidity.Calculus.Sound.LoopAnnUnwind.Turns

/-!
# Turns of a loop with any annotation are a sound premise

A run reads no annotation, so `loopTurns` runs as the loop, whatever annotation either has.
Nothing here needs `Proves`, so `Calculus/ProvesSound.lean` can import it.
-/

namespace Solidity
open Solidity (Modality)

variable {C : Contract} {Γ Γ₁ : Ctx}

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

/-- No premise `Stmt.step` gives a loop annotated `inv` is a program. -/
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

end Solidity
