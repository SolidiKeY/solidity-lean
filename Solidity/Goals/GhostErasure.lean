import Solidity.Tools.Goal
import Solidity.Calculus.GhostState.Spec
import Solidity.Calculus.GhostState.Source
import Solidity.Source.Hoare

namespace Solidity.Goals

open Solidity.Goal Solidity.GhostState

/-- **Ghost state does not interfere with the run, and erases.**

Ghost variables hold typed values (`GTy`) in a state of their own (`GSt`);
ghost code assigns or declares them from ghost and runtime reads.

For the calculus's programs, with ghost code in every body that a run enters
(the callee a `catch` runs again, only to read its revert data, is plain),
read by the typed run `Prog.run`:

1. from every runtime state and every ghost state, the annotated program with
   its ghost state forgotten runs as the erased one.  The equation is on the
   whole typed result: the state of a normal end (storage, memory, locals,
   ledger and own balance), or the halt (a revert with its data, a panic,
   exhaustion, divergence);
2. so a statement that names no ghost variable holds after the annotated
   program exactly where it holds after the erased one, under both modalities;
3. a program of ghost code alone (its erasure is empty) ends normally, in the
   runtime state it started in: ghost code cannot call, revert or diverge.

Those programs have no `emit`.  For the bodies the Source evaluator runs,
which have, at every fuel, for one body at a time (what it calls, and the
function a modifier wraps, run as the plain program table has them, and leave
the ghost state alone):

4. the annotated body, its ghost state forgotten, is the evaluator's own
   computation on the erased body: from every state the same end or halt (a
   revert with the same data) and the same transaction state, with its logs,
   events, journal, accounts and balances;
5. so a triple that names no ghost variable holds of the annotated body
   exactly where it holds of the erased one. -/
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
