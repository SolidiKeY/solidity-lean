import Solidity.Correctness.Lowering.Total.SemanticAdapter
import Solidity.Correctness.Lowering.Total.ObservationRefinement

/-! UNREVIEWED H3765 DRAFT OPTIONS for the target terminal observation of the
V3 draft (`SemanticAdapter.DraftV3`). Nothing here states, approves or binds
`Solidity.Goals.lowerLoopsCorrect`, supplies a `Specification`, a Source
exhaustion interpretation, an association or a decoder binding, or changes the
frozen V2 contract. Adoption requires the separate H3765 user review.

`TargetTerminalDraft` observes a target block `p` through the landed target
policy `Observe.target p` only: its legacy outcome is kept, and the actual
intrinsic exhaustion result (`.error .exhausted`) alone gains the terminal
`exhausted`. Divergence (`.error .diverge`) stays unfinished, so exhaustion is
never identified with divergence. The policy is `intrinsicTarget p` from
`ObservationRefinement`; its two draft laws are reused from there.
`TerminalProjectionDraft` projects a rich prefix to the silent legacy prefix of
its legacy outcome (`Observe.silent (forget p).final`) and reuses
`CoupledRefinement.ofRich` for the coupled refinement. The projection hides
exhaustion, which is why the rich alphabet is needed at all. -/
namespace Solidity.Correctness.Lowering.Total.TargetTerminalDraft

open Solidity.Roadmap Solidity.Roadmap.G49Final
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3 (Policy forget intrinsicTarget
  intrinsicTarget_forget intrinsicTarget_exhausted)

/-- Rich terminal of one target result: intrinsic exhaustion is `exhausted`;
every other result keeps its `Observe.targetOutcome`, so divergence has none. -/
def terminal {α : Type} : TRes α → Option SemanticAdapter.DraftV3.Outcome
  | .error .exhausted => some .exhausted
  | r => (Observe.targetOutcome r).map .completed

/-- The rich prefix of one target result: no events, rich terminal. -/
def terminalPrefix {α : Type} (r : TRes α) : Prefix Event SemanticAdapter.DraftV3.Outcome :=
  ⟨[], terminal r⟩

/-- The proposed rich target policy of `p`: the landed intrinsic target policy. -/
def policy {C : Contract} {Γ : Ctx} (p : Blk C Γ) :
    Policy (fun (e : State C Γ) (_ : Nat) => p.2.run e) :=
  intrinsicTarget p

/-- The compatibility projection recovers the landed target observation. -/
theorem forget_prefix {α : Type} (r : TRes α) :
    forget (terminalPrefix r) = Observe.silent (Observe.targetOutcome r) := by
  cases r with
  | ok => rfl
  | error why => cases why <;> rfl

/-- The rich prefix is terminally exhausted exactly at intrinsic exhaustion. -/
theorem prefix_exhausted {α : Type} (r : TRes α) :
    (terminalPrefix r).final = some .exhausted ↔ r = .error .exhausted := by
  cases r with
  | ok => simp [terminalPrefix, terminal, Observe.targetOutcome]
  | error why => cases why <;> simp [terminalPrefix, terminal, Observe.targetOutcome]

/-- The policy observes the rich prefix of the actual result at every horizon. -/
theorem policy_observe {C : Contract} {Γ : Ctx} (p : Blk C Γ) (e : State C Γ) (n : Nat)
    (f : Nat → TRes (Out C e.H p.1)) :
    (policy p).observe e n f = terminalPrefix (f n) := by
  show (⟨[], _⟩ : Prefix Event _) = ⟨[], terminal (f n)⟩
  cases f n with
  | ok => rfl
  | error why => cases why <;> rfl

/-- The draft `targetProjection` law for `Observe.target p`. -/
theorem policy_projection {C : Contract} {Γ : Ctx} (p : Blk C Γ) (e : State C Γ) (n : Nat) :
    forget ((policy p).observe e n (fun _ => p.2.run e)) =
      (Observe.target p).observe e n (fun _ => p.2.run e) :=
  intrinsicTarget_forget p e n

/-- The draft `targetExhaustion` law. -/
theorem policy_exhausted {C : Contract} {Γ : Ctx} (p : Blk C Γ) (e : State C Γ) (n : Nat) :
    ((policy p).observe e n (fun _ => p.2.run e)).final = some .exhausted ↔
      p.2.run e = .error .exhausted :=
  intrinsicTarget_exhausted p e n

/-- The projection and exhaustion laws determine the rich prefix. -/
theorem prefix_unique {α : Type} (r : TRes α)
    (q : Prefix Event SemanticAdapter.DraftV3.Outcome)
    (hproj : forget q = Observe.silent (Observe.targetOutcome r))
    (hexh : q.final = some .exhausted ↔ r = .error .exhausted) :
    q = terminalPrefix r := by
  rw [← forget_prefix r] at hproj
  rcases q with ⟨events, final⟩
  have hev : events = [] := congrArg Prefix.events hproj
  have hfin : final.bind (fun o => match o with
      | .completed value => some value | .exhausted => none) =
      (terminal r).bind (fun o => match o with
      | .completed value => some value | .exhausted => none) := congrArg Prefix.final hproj
  subst hev
  show (⟨[], final⟩ : Prefix _ _) = ⟨[], terminal r⟩
  congr 1
  have hex' := (prefix_exhausted r).trans hexh.symm
  change terminal r = some .exhausted ↔ final = some .exhausted at hex'
  match final, ht : terminal r with
  | none, none => rfl
  | none, some .exhausted => exact absurd (hex'.1 ht) nofun
  | none, some (.completed _) => rw [ht] at hfin; cases hfin
  | some .exhausted, t => exact (hex'.2 rfl).symm.trans ht
  | some (.completed _), none => rw [ht] at hfin; cases hfin
  | some (.completed _), some .exhausted => exact absurd (hex'.1 ht) nofun
  | some (.completed a), some (.completed b) =>
    rw [ht] at hfin
    cases hfin
    rfl

/-- Any rich target policy meeting the two draft laws for `Observe.target p`
observes as `policy p`. -/
theorem policy_unique {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (rich : Policy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (hproj : ∀ e n, forget (rich.observe e n (fun _ => p.2.run e)) =
      (Observe.target p).observe e n (fun _ => p.2.run e))
    (hexh : ∀ e n, (rich.observe e n (fun _ => p.2.run e)).final = some .exhausted ↔
      p.2.run e = .error .exhausted) (e : State C Γ) (n : Nat) :
    rich.observe e n (fun _ => p.2.run e) = (policy p).observe e n (fun _ => p.2.run e) := by
  rw [policy_observe]
  exact prefix_unique _ _ (hproj e n) (hexh e n)

end Solidity.Correctness.Lowering.Total.TargetTerminalDraft

/-! Projection of rich refinement to the legacy alphabet. -/
namespace Solidity.Correctness.Lowering.Total.TerminalProjectionDraft

open Solidity.Roadmap Solidity.Roadmap.G49Final
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3

/-- The silent legacy view of a rich prefix: its legacy outcome under the draft
`forget`. It sends exhaustion to an unfinished prefix, so it is NOT an
exhaustion/divergence law. -/
def terminalProjection (p : Prefix Event SemanticAdapter.DraftV3.Outcome) :
    Prefix Event Solidity.Roadmap.Outcome :=
  Observe.silent (forget p).final

/-- On a silent rich prefix the projection is the draft `forget`. -/
theorem terminalProjection_of_silent {p : Prefix Event SemanticAdapter.DraftV3.Outcome}
    (h : p.events = []) : terminalProjection p = forget p := by
  rcases p with ⟨events, final⟩
  subst h
  rfl

/-- The projection is monotone in the prefix order. -/
theorem terminalProjection_mono {a b : Prefix Event SemanticAdapter.DraftV3.Outcome}
    (h : a.Le b) : (terminalProjection a).Le (terminalProjection b) :=
  ⟨List.prefix_refl _, (forget_preserves_prefix h).2.imp id fun same => by
    show Observe.silent (forget b).final = Observe.silent (forget a).final
    rw [same]⟩

/-- A rich certificate of the fixed-program comparison, under the draft
projection laws on both sides, couples with the legacy refinement it proves
(`CoupledRefinement.ofRich`): same abstraction and resource translation. -/
def coupled {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
    {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
    {sl : Total.ObservationPolicy se} {tl : Total.ObservationPolicy te}
    {sr : Policy se} {tr : Policy te} {abs : TE → SE}
    (c : Cert (comparison sl tl sr tr abs))
    (hs : ∀ e n, forget (sr.observe e n (se e)) = sl.observe e n (se e))
    (ht : ∀ e n, forget (tr.observe e n (te e)) = tl.observe e n (te e)) :
    CoupledRefinement sl tl sr tr :=
  CoupledRefinement.ofRich abs c hs ht

/-- The legacy `PassCorrect` projected from a rich comparison certificate. -/
def projectPass {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
    {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
    {sl : Total.ObservationPolicy se} {tl : Total.ObservationPolicy te}
    {sr : Policy se} {tr : Policy te} {abs : TE → SE}
    (c : Cert (comparison sl tl sr tr abs))
    (hs : ∀ e n, forget (sr.observe e n (se e)) = sl.observe e n (se e))
    (ht : ∀ e n, forget (tr.observe e n (te e)) = tl.observe e n (te e)) :
    PassCorrect sl.behaviour tl.behaviour :=
  (coupled c hs ht).legacy

end Solidity.Correctness.Lowering.Total.TerminalProjectionDraft
