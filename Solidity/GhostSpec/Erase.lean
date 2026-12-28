import Solidity.GhostSpec.Translate
import Solidity.Calculus.GhostState.Goal

/-!
# A property without ghost variables, carried back to the contract

The translation of a block erases to the program the elaborator gives for it
(`erase_translate`), and ghost code does not interfere with the run
(`ghost_erasure`): so what is proved of the annotated program, and names no
ghost variable, holds of the elaborator's program.
-/

namespace Solidity.GhostSpec

open Solidity.GhostState

variable [FreshNames] {G : GhostDecls} {C : Contract}

private theorem erase_translateBlock {ss : List RawStmt} {st : ECtx × Nat}
    {own : List GhostLine} {call : Bool} {r : Annotated C (ECtx.toNCtx st.1).ctx × List Placing}
    (h : G.translateBlock C ss st own call = .ok r) :
    elabProgAtS.go C 0 ss st = .ok ⟨r.1.out, r.1.prog.erase⟩ := by
  simp only [GhostDecls.translateBlock, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x hx
      cases hg : elabProgAtS.go C 0 ss st with
      | error e => rw [hg] at hx; cases hx
      | ok P =>
        rw [hg] at hx
        cases hx
        repeat' split at h
        all_goals first
          | cases h; done
          | cases h
            rename_i hg _
            exact congrArg (fun Q => Except.ok (⟨x.1, Q⟩ : Blk C _)) hg.symm

/-- **The translation erases to the elaborator's program**: whatever ghost
code is accepted, without it the program is the one the elaborator gives. -/
theorem erase_translate {ss : List RawStmt} {st : ECtx × Nat} {own : List GhostLine} {call : Bool}
    {r : Annotated C (ECtx.toNCtx st.1).ctx} (h : G.translate C ss st own call = .ok r) :
    elabProgAtS.go C 0 ss st = .ok ⟨r.out, r.prog.erase⟩ := by
  simp only [GhostDecls.translate, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hb
    split at h <;> cases h
    exact erase_translateBlock hb

/-- **What a ghost proof says of the contract.** -/
theorem holds_translate {ss : List RawStmt} {st : ECtx × Nat} {own : List GhostLine} {call : Bool}
    {r : Annotated C (ECtx.toNCtx st.1).ctx} (h : G.translate C ss st own call = .ok r) :
    ∃ P : Prog C (ECtx.toNCtx st.1).ctx r.out, elabProgAtS.go C 0 ss st = .ok ⟨r.out, P⟩ ∧
      ∀ (m : Modality) (φ : Spec C r.out) (σ : State C _) (g : GSt (r.fields.map (·.2)) []),
        (GSpec.modal m r.prog (.base φ)).sat σ g ↔ (specModal m P φ).sat σ :=
  ⟨r.prog.erase, erase_translate h, fun m φ σ g => (ghost_erasure.1 r.prog σ g).2 m φ⟩

/-- `erase_translate` for the call of a function on its parameters. -/
theorem erase_translateFun {f : Name} {st : ECtx × Nat} {r : Annotated C (ECtx.toNCtx st.1).ctx}
    (h : G.translateFun C f = .ok ⟨st, r⟩) :
    ∃ ss, callOf C f = .ok (st, ss) ∧ elabProgAtS.go C 0 ss st = .ok ⟨r.out, r.prog.erase⟩ := by
  simp only [GhostDecls.translateFun, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hc _ _ ht
      cases h
      exact ⟨_, hc, erase_translate ht⟩

end Solidity.GhostSpec
