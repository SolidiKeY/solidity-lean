import Solidity.Tools.Goal
import Solidity.Calculus.GhostState.Spec
import Solidity.Calculus.GhostState.Source
import Solidity.Source.Hoare

namespace Solidity.Goals

open Solidity.Goal Solidity.GhostState

/-- **Ghost state does not interfere with the run, and erases.**

The first two clauses are about the calculus's programs, which have no `emit`: the
annotated program runs as the erased one, and ghost code alone cannot call, revert
or diverge. The callee a `catch` runs again, only to read its revert data, is plain.

The last is about the bodies the Source evaluator runs, one body at a time: what it
calls, and the function a modifier wraps, run as the plain program table has them,
and leave the ghost state alone. -/
@[goal Solidity.GhostState.ghost_erasure "dv5-ghost-state"]
def ghostErasure : Prop :=
  (∀ {C : Contract} {F : GCtx} {Γ Γ' : Ctx} {Δ Δ' : GCtx} (P : GProg C F Γ Δ Γ' Δ')
      (σ : State C Γ) (g : GSt F Δ),
    (P.run σ g).map Prod.fst = Prog.run σ P.erase ∧
    (∀ (m : Modality) (φ : Spec C Γ'),
      (GSpec.modal m P (.base φ)).sat σ g ↔ (specModal m P.erase φ).sat σ)) ∧
  (∀ {C : Contract} {F : GCtx} {Γ : Ctx} {Δ Δ' : GCtx} (P : GProg C F Γ Δ Γ Δ'),
    P.erase = .nil → ∀ (σ : State C Γ) (g : GSt F Δ),
      ∃ g', P.run σ g = .ok (⟨σ, List.prefix_refl _⟩, g')) ∧
  (∀ {E : Source.Env} {F : GCtx} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
      {Γ Γ' : Source.RCtx} {Δ Δ' : GCtx} (b : Src.GItems E F R M k Γ Δ Γ' Δ')
      (G : Source.Glob E) (Fr₀ : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph E))
      (l : Source.Locals E.layout Γ) (g : GSt F Δ) (plan : Source.FailureExecution.RuntimePlan)
      (cd : Bool),
    Src.GOut.rt <$> b.exec G Fr₀ n nps ph l g plan cd =
      Source.execItems G Fr₀ n nps ph b.erase l plan cd ∧
    ∀ (pre : Source.EMState E [] → Prop)
      (post : Source.Out E.layout Γ Γ' → Source.EMState E [] → Prop)
      (halted : Source.Halt → Source.EMState E [] → Prop),
      Source.Hoare pre (b.exec G Fr₀ n nps ph l g plan cd) (fun o => post o.rt) halted ↔
        Source.Hoare pre (Source.execItems G Fr₀ n nps ph b.erase l plan cd) post halted)

end Solidity.Goals
