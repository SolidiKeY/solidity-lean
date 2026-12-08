import Solidity.Correctness.Lowering.Total.FullDomain.TargetObservation

/-! Controls for the UNREVIEWED H3765 target-observation draft options. They
exercise the draft laws on actual target runs; they do not supply a
`Specification`, bind `Solidity.Goals.lowerLoopsCorrect` or approve the draft. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.TargetObservation

open Solidity.Roadmap Solidity.Roadmap.G49Final
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3 (forget)

/-- A horizon-independent legacy target policy reading only the actual result. -/
def constPolicy {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (view : (e : State C Γ) → TRes (Out C e.H p.1) → Prefix Event Outcome) :
    ObservationPolicy (fun (e : State C Γ) (_ : Nat) => p.2.run e) where
  allowed _ := True
  admissible _ := True
  forward _ _ := True
  guard _ _ := True
  observe e n f := view e (f n)
  consistent _ _ _ _ := Prefix.Le.refl _

/-- Legacy view: success completes, every halt is unfinished (legacy has no
exhaustion terminal, so an exhausted run looks like a divergent one). -/
def legacyView {C : Contract} {Γ Δ : Ctx} (e : State C Γ) :
    TRes (Out C e.H Δ) → Prefix Event Outcome
  | .ok _ => ⟨[], some (.success [])⟩
  | .error _ => ⟨[], none⟩

theorem legacyView_quiet {C : Contract} {Γ : Ctx} (p : Blk C Γ) :
    TargetTerminalDraft.ExhaustionQuiet p (constPolicy p legacyView) := by
  intro e hx _
  refine ⟨rfl, ?_⟩
  show (legacyView e (p.2.run e)).final = none
  rw [hx]; rfl

/-- `assume(false);` as a target block. -/
def assumeFalseBlk (C : Contract) (Γ : Ctx) : Blk C Γ := ⟨Γ, .cons .assumeFalse .nil⟩

/-- The empty target block. -/
def skipBlk (C : Contract) (Γ : Ctx) : Blk C Γ := ⟨Γ, .nil⟩

namespace TargetTerminalDraft
open Solidity.Correctness.Lowering.Total.TargetTerminalDraft

/-- `assume(false)` is intrinsically exhausted and the draft policy observes
exactly the terminal `exhausted`, at every horizon. -/
theorem assumeFalse_control {C : Contract} {Γ : Ctx} (e : State C Γ) (n : Nat) :
    ((policy (assumeFalseBlk C Γ) (constPolicy _ legacyView) (legacyView_quiet _)).observe e n
      (fun _ => (assumeFalseBlk C Γ).2.run e)).final = some .exhausted :=
  (policy_exhausted _ _ _ e n).2 rfl

end TargetTerminalDraft

namespace TerminalProjectionDraft
open Solidity.Correctness.Lowering.Total.TerminalProjectionDraft

/-- The projection keeps a completion and its events. -/
theorem projection_keeps_completion (events : List Event) (o : Outcome) :
    terminalProjection ⟨events, some (.completed o)⟩ = ⟨events, some o⟩ := rfl

/-- The projection hides exhaustion as an unfinished prefix: the legacy
alphabet cannot tell exhaustion from divergence. -/
theorem projection_hides_exhaustion (events : List Event) :
    terminalProjection ⟨events, some .exhausted⟩ = ⟨events, none⟩ := rfl

end TerminalProjectionDraft

open Solidity.Correctness.Lowering.Total.TargetTerminalDraft

/-- Successful completion: the empty block completes and the draft policy
keeps the legacy completion. -/
theorem completion_control {C : Contract} {Γ : Ctx} (e : State C Γ) (n : Nat) :
    ((policy (skipBlk C Γ) (constPolicy _ legacyView) (legacyView_quiet _)).observe e n
      (fun _ => (skipBlk C Γ).2.run e)).final = some (.completed (.success [])) := rfl

/-- Exhaustion: the legacy prefix of `assume(false)` is unfinished, the rich
prefix is terminally `exhausted`, and they agree under the projection. -/
theorem exhaustion_control {C : Contract} {Γ : Ctx} (e : State C Γ) (n : Nat) :
    ((constPolicy (assumeFalseBlk C Γ) legacyView).observe e n
      (fun _ => (assumeFalseBlk C Γ).2.run e)).final = none ∧
    ((policy (assumeFalseBlk C Γ) (constPolicy _ legacyView) (legacyView_quiet _)).observe e n
      (fun _ => (assumeFalseBlk C Γ).2.run e)).final = some .exhausted ∧
    forget ((policy (assumeFalseBlk C Γ) (constPolicy _ legacyView)
      (legacyView_quiet _)).observe e n (fun _ => (assumeFalseBlk C Γ).2.run e)) =
      (constPolicy (assumeFalseBlk C Γ) legacyView).observe e n
        (fun _ => (assumeFalseBlk C Γ).2.run e) :=
  ⟨rfl, TargetTerminalDraft.assumeFalse_control e n, policy_projection _ _ _ e n⟩

/-- Exhaustion stays distinct from divergence: a diverging result with an
unfinished legacy prefix gets no terminal, an exhausted one does. -/
theorem exhaustion_ne_divergence {α : Type} (events : List Event) :
    (terminalPrefix (.error .diverge : TRes α) ⟨events, none⟩).final = none ∧
    (terminalPrefix (.error .exhausted : TRes α) ⟨events, none⟩).final = some .exhausted :=
  ⟨rfl, rfl⟩

/-- Necessity round trip: the draft policy's own laws re-derive the quiet
condition on its legacy policy. -/
theorem quiet_round_trip {C : Contract} {Γ : Ctx} (p : Blk C Γ) :
    ExhaustionQuiet p (constPolicy p legacyView) :=
  quiet_necessary p _ (policy p _ (legacyView_quiet p))
    (policy_projection p _ _) (policy_exhausted p _ _)

/-- Uniqueness: every rich policy for `assume(false)` meeting the two draft laws
over the legacy view observes exactly the terminal `exhausted` with no events. -/
theorem assumeFalse_unique {C : Contract} {Γ : Ctx}
    (rich : Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3.Policy
      (fun (e : State C Γ) (_ : Nat) => (assumeFalseBlk C Γ).2.run e))
    (hproj : ∀ e n, forget (rich.observe e n (fun _ => (assumeFalseBlk C Γ).2.run e)) =
      (constPolicy (assumeFalseBlk C Γ) legacyView).observe e n
        (fun _ => (assumeFalseBlk C Γ).2.run e))
    (hexh : ∀ e n, (rich.observe e n (fun _ => (assumeFalseBlk C Γ).2.run e)).final =
      some .exhausted ↔ (assumeFalseBlk C Γ).2.run e = .error .exhausted)
    (e : State C Γ) (n : Nat) :
    rich.observe e n (fun _ => (assumeFalseBlk C Γ).2.run e) = ⟨[], some .exhausted⟩ :=
  policy_unique _ _ (legacyView_quiet _) rich hproj hexh e n

/-! Interface checks: a rich comparison certificate projects to the legacy
`PassCorrect` and couples with it; no certificate is supplied here. -/
#check @Solidity.Correctness.Lowering.Total.TerminalProjectionDraft.terminalProjection_mono
#check @Solidity.Correctness.Lowering.Total.TerminalProjectionDraft.projectPass
#check @Solidity.Correctness.Lowering.Total.TerminalProjectionDraft.coupled

end Solidity.Examples.Lowering.Total.FullDomain.TargetObservation
