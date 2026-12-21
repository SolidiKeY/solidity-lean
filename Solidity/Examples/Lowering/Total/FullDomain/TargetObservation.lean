import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! Controls for the unreviewed target-observation draft options. They
exercise the draft laws on actual target runs; they do not supply a
`Specification`, bind `Solidity.Goals.lowerLoopsCorrect` or approve the draft. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.TargetObservation

open Solidity.Roadmap Solidity.Roadmap.G49Final
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3 (forget)

/-- `assume(false);` as a target block. -/
def assumeFalseBlk (C : Contract) (Γ : Ctx) : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩

/-- The empty target block. -/
def skipBlk (C : Contract) (Γ : Ctx) : Blk C Γ := ⟨Γ, .nil⟩

namespace TargetTerminalDraft
open Solidity.Correctness.Lowering.Total.TargetTerminalDraft

/-- `assume(false)` is intrinsically exhausted and the draft policy observes
exactly the terminal `exhausted`, at every horizon. -/
theorem assumeFalse_control {C : Contract} {Γ : Ctx} (e : State C Γ) (n : Nat) :
    ((policy (assumeFalseBlk C Γ)).observe e n
      (fun _ => (assumeFalseBlk C Γ).2.run e)).final = some .exhausted :=
  (policy_exhausted _ e n).2 rfl

end TargetTerminalDraft

namespace TerminalProjectionDraft
open Solidity.Correctness.Lowering.Total.TerminalProjectionDraft

/-- The projection keeps a completion. -/
theorem projection_keeps_completion (events : List Event) (o : Outcome) :
    terminalProjection ⟨events, some (.completed o)⟩ = Observe.silent (some o) := rfl

/-- The projection hides exhaustion as an unfinished prefix: the legacy
alphabet cannot tell exhaustion from divergence. -/
theorem projection_hides_exhaustion (events : List Event) :
    terminalProjection ⟨events, some .exhausted⟩ = Observe.silent none := rfl

/-- On the draft target policy the projection is the landed target observation. -/
theorem projection_target {C : Contract} {Γ : Ctx} (p : Blk C Γ) (e : State C Γ) (n : Nat) :
    terminalProjection ((TargetTerminalDraft.policy p).observe e n (fun _ => p.2.run e)) =
      (Observe.target p).observe e n (fun _ => p.2.run e) := by
  rw [terminalProjection_of_silent (by
    rw [TargetTerminalDraft.policy_observe]; rfl)]
  exact TargetTerminalDraft.policy_projection p e n

end TerminalProjectionDraft

open Solidity.Correctness.Lowering.Total.TargetTerminalDraft

/-- Successful completion: the empty block completes and the draft policy
keeps the landed completion. -/
theorem completion_control {C : Contract} {Γ : Ctx} (e : State C Γ) (n : Nat) :
    ((policy (skipBlk C Γ)).observe e n
      (fun _ => (skipBlk C Γ).2.run e)).final = some (.completed (.success [])) := rfl

/-- Exhaustion: the landed target observation of `assume(false)` is
unfinished, the rich prefix is terminally `exhausted`, and they agree under the
projection. -/
theorem exhaustion_control {C : Contract} {Γ : Ctx} (e : State C Γ) (n : Nat) :
    ((Observe.target (assumeFalseBlk C Γ)).observe e n
      (fun _ => (assumeFalseBlk C Γ).2.run e)).final = none ∧
    ((policy (assumeFalseBlk C Γ)).observe e n
      (fun _ => (assumeFalseBlk C Γ).2.run e)).final = some .exhausted ∧
    forget ((policy (assumeFalseBlk C Γ)).observe e n (fun _ => (assumeFalseBlk C Γ).2.run e)) =
      (Observe.target (assumeFalseBlk C Γ)).observe e n
        (fun _ => (assumeFalseBlk C Γ).2.run e) :=
  ⟨rfl, TargetTerminalDraft.assumeFalse_control e n, policy_projection _ e n⟩

/-- Exhaustion stays distinct from divergence: divergence has no terminal,
exhaustion has `exhausted`. -/
theorem exhaustion_ne_divergence {α : Type} :
    (terminalPrefix (.error .diverge : TRes α)).final = none ∧
    (terminalPrefix (.error .exhausted : TRes α)).final = some .exhausted :=
  ⟨rfl, rfl⟩

/-- Uniqueness: every rich policy for `assume(false)` meeting the two draft laws
observes exactly the terminal `exhausted` with no events. -/
theorem assumeFalse_unique {C : Contract} {Γ : Ctx}
    (rich : Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3.Policy
      (fun (e : State C Γ) (_ : Nat) => (assumeFalseBlk C Γ).2.run e))
    (hproj : ∀ e n, forget (rich.observe e n (fun _ => (assumeFalseBlk C Γ).2.run e)) =
      (Observe.target (assumeFalseBlk C Γ)).observe e n
        (fun _ => (assumeFalseBlk C Γ).2.run e))
    (hexh : ∀ e n, (rich.observe e n (fun _ => (assumeFalseBlk C Γ).2.run e)).final =
      some .exhausted ↔ (assumeFalseBlk C Γ).2.run e = .error .exhausted)
    (e : State C Γ) (n : Nat) :
    rich.observe e n (fun _ => (assumeFalseBlk C Γ).2.run e) = ⟨[], some .exhausted⟩ :=
  (policy_unique _ rich hproj hexh e n).trans (policy_observe _ e n _)

/-! Interface checks: a rich comparison certificate projects to the legacy
`PassCorrect` and couples with it; no certificate is supplied here. -/
#check @Solidity.Correctness.Lowering.Total.TerminalProjectionDraft.terminalProjection_mono
#check @Solidity.Correctness.Lowering.Total.TerminalProjectionDraft.projectPass
#check @Solidity.Correctness.Lowering.Total.TerminalProjectionDraft.coupled

end Solidity.Examples.Lowering.Total.FullDomain.TargetObservation
