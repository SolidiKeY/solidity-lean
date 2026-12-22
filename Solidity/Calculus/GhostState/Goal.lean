import Solidity.Goals.GhostErasure
import Solidity.Calculus.GhostState.Rules
import Solidity.Calculus.GhostState.SourceErase

/-!
# The ghost erasure goal

The proof of `Goals.ghostErasure` from the two noninterference theorems
(`GProg.run_erase`, `Src.GItems.exec_erase`).
-/

namespace Solidity.GhostState

/-- A program of ghost code alone ends where it starts. -/
theorem GProg.run_ghostOnly {C : Contract} {F : GCtx} {Γ : Ctx} {Δ Δ' : GCtx}
    (P : GProg C F Γ Δ Γ Δ') (h : P.erase = .nil) (σ : State C Γ) (g : GSt F Δ) :
    ∃ g', P.run σ g = .ok (⟨σ, List.prefix_refl _⟩, g') := by
  have hr := P.run_erase σ g
  rw [h, Prog.run_nil] at hr
  cases hp : P.run σ g with
  | error e => rw [hp] at hr; exact nomatch hr
  | ok o =>
    rw [hp] at hr
    obtain ⟨o, g'⟩ := o
    exact ⟨g', congrArg (fun o => (.ok (o, g') : TRes _)) (Except.ok.inj hr)⟩

/-- A triple on a mapped computation is one on the computation. -/
theorem Src.hoare_map {E : Source.Env} {Γ : Source.RCtx} {α β : Type} (f : α → β)
    (m : Source.EM E Γ α) (pre : Source.EMState E Γ → Prop) (post : β → Source.EMState E Γ → Prop)
    (halted : Source.Halt → Source.EMState E Γ → Prop) :
    Source.Hoare pre m (fun a => post (f a)) halted ↔ Source.Hoare pre (f <$> m) post halted := by
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [← bind_pure_comp, Source.Hoare.run_bind]
  rcases m.run x with ⟨r, y⟩
  cases r <;> rfl

/-- **Ghost erasure.** -/
theorem ghost_erasure : Goals.ghostErasure :=
  ⟨fun P σ g => ⟨P.run_erase σ g, fun m φ => sat_modal_base m P φ σ g⟩,
    fun P h σ g => P.run_ghostOnly h σ g,
    fun b G Fr₀ n nps ph l g plan cd =>
      ⟨b.exec_erase G Fr₀ n nps ph l g plan cd, fun pre post halted => by
        rw [← b.exec_erase G Fr₀ n nps ph l g plan cd]
        exact Src.hoare_map _ _ pre post halted⟩⟩

end Solidity.GhostState
