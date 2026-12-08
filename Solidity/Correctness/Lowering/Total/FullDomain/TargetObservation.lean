import Solidity.Correctness.Lowering.Total.SemanticAdapter

/-! UNREVIEWED H3765 DRAFT OPTIONS for the target terminal observation of the
V3 draft (`SemanticAdapter.DraftV3`). Nothing here states, approves or binds
`Solidity.Goals.lowerLoopsCorrect`, supplies a `Specification`, a Source
exhaustion interpretation, an association or a decoder binding, or changes the
frozen V2 contract. Adoption requires the separate H3765 user review.

`TargetTerminalDraft` derives the rich target observation from a legacy target
policy: the legacy prefix is kept verbatim and only a legacy *non-final* prefix
of an intrinsically exhausted target run (`.error .exhausted`) gains the
terminal `exhausted`. Divergence (`.error .diverge`) and every other halt stay
as the legacy policy observes them, so exhaustion is never identified with
divergence. `TerminalProjectionDraft` shows that a rich certificate projects to
the legacy `PassCorrect` and so yields a `CoupledRefinement`; the projection
hides exhaustion, which is why the rich alphabet is needed at all. -/
namespace Solidity.Correctness.Lowering.Total.TargetTerminalDraft

open Solidity.Roadmap Solidity.Roadmap.G49Final
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3 (Policy forget)

/-- Rich terminal of one target result given the legacy terminal: a legacy
completion is kept; an unfinished legacy prefix is `exhausted` exactly when the
actual target run is intrinsically exhausted. -/
def terminal {α : Type} (r : TRes α) (legacy : Option Outcome) :
    Option SemanticAdapter.DraftV3.Outcome :=
  match legacy, r with
  | some o, _ => some (.completed o)
  | none, .error .exhausted => some .exhausted
  | none, _ => none

/-- The rich prefix: legacy events verbatim, rich terminal. -/
def terminalPrefix {α : Type} (r : TRes α) (q : Prefix Event Outcome) :
    Prefix Event SemanticAdapter.DraftV3.Outcome :=
  ⟨q.events, terminal r q.final⟩

/-- Review condition on a legacy target policy: an exhausted run has one
unfinished legacy prefix at every horizon. Without it no consistent rich
policy can extend the legacy one with a terminal `exhausted` (`quiet_necessary`).
For the V3 draft this is a condition on `i.target p` that the H3765 review must
accept; this module does not establish it for any concrete interpretation. -/
def ExhaustionQuiet {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (legacy : Total.ObservationPolicy (fun (e : State C Γ) (_ : Nat) => p.2.run e)) : Prop :=
  ∀ e, p.2.run e = .error .exhausted → ∀ n,
    legacy.observe e n (fun _ => p.2.run e) = legacy.observe e 0 (fun _ => p.2.run e) ∧
      (legacy.observe e 0 (fun _ => p.2.run e)).final = none

/-- The compatibility projection recovers the legacy prefix unconditionally. -/
theorem forget_prefix {α : Type} (r : TRes α) (q : Prefix Event Outcome) :
    forget (terminalPrefix r q) = q := by
  rcases q with ⟨events, final⟩
  cases final with
  | some o => rfl
  | none =>
    show (⟨events, (terminal r none).bind _⟩ : Prefix Event Outcome) = ⟨events, none⟩
    match r with
    | .ok _ => rfl
    | .error .exhausted => rfl
    | .error .revert => rfl
    | .error .panic => rfl
    | .error .diverge => rfl
    | .error (.revertWith _) => rfl

/-- The rich prefix is terminally exhausted exactly at intrinsic exhaustion,
provided the legacy prefix of an exhausted run is unfinished. -/
theorem prefix_exhausted {α : Type} (r : TRes α) (q : Prefix Event Outcome)
    (quiet : r = .error .exhausted → q.final = none) :
    (terminalPrefix r q).final = some .exhausted ↔ r = .error .exhausted := by
  show terminal r q.final = some .exhausted ↔ r = .error .exhausted
  match r, hq : q.final with
  | .error .exhausted, f =>
    have hf : f = none := hq ▸ quiet rfl
    subst hf; simp [terminal]
  | .ok _, some o => simp [terminal]
  | .ok _, none => simp [terminal]
  | .error .revert, some o => simp [terminal]
  | .error .revert, none => simp [terminal]
  | .error .panic, some o => simp [terminal]
  | .error .panic, none => simp [terminal]
  | .error .diverge, some o => simp [terminal]
  | .error .diverge, none => simp [terminal]
  | .error (.revertWith _), some o => simp [terminal]
  | .error (.revertWith _), none => simp [terminal]

/-- Outside exhaustion the rich terminal is the legacy one, lifted. -/
theorem terminal_of_ne {α : Type} {r : TRes α} (h : r ≠ .error .exhausted)
    (o : Option Outcome) : terminal r o = o.map .completed := by
  match o, r with
  | some _, _ => rfl
  | none, .error .exhausted => exact absurd rfl h
  | none, .ok _ => rfl
  | none, .error .revert => rfl
  | none, .error .panic => rfl
  | none, .error .diverge => rfl
  | none, .error (.revertWith _) => rfl

/-- Consistency of the rich family at one fixed target result. -/
theorem terminalPrefix_le {α : Type} (r : TRes α) {a b : Prefix Event Outcome}
    (h : a.Le b) (hr : r ≠ .error .exhausted) : (terminalPrefix r a).Le (terminalPrefix r b) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ha | hb
  · exact .inl (by simp [terminalPrefix, terminal_of_ne hr, ha])
  · exact .inr (by rw [hb])

/-- The proposed rich target policy derived from a quiet legacy policy. -/
def policy {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (legacy : Total.ObservationPolicy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (quiet : ExhaustionQuiet p legacy) :
    Policy (fun (e : State C Γ) (_ : Nat) => p.2.run e) where
  observe e n f := terminalPrefix (f n) (legacy.observe e n f)
  consistent e n n' hn := by
    by_cases hx : p.2.run e = .error .exhausted
    · show (terminalPrefix _ _).Le (terminalPrefix _ _)
      rw [(quiet e hx n).1, (quiet e hx n').1]
      exact Prefix.Le.refl _
    · exact terminalPrefix_le _ (legacy.consistent e n n' hn) hx

/-- With `legacy := i.target p`, the draft `targetProjection` law. -/
theorem policy_projection {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (legacy : Total.ObservationPolicy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (quiet : ExhaustionQuiet p legacy) (e : State C Γ) (n : Nat) :
    forget ((policy p legacy quiet).observe e n (fun _ => p.2.run e)) =
      legacy.observe e n (fun _ => p.2.run e) :=
  forget_prefix _ _

/-- With `legacy := i.target p`, the draft `targetExhaustion` law. -/
theorem policy_exhausted {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (legacy : Total.ObservationPolicy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (quiet : ExhaustionQuiet p legacy) (e : State C Γ) (n : Nat) :
    ((policy p legacy quiet).observe e n (fun _ => p.2.run e)).final = some .exhausted ↔
      p.2.run e = .error .exhausted :=
  prefix_exhausted _ _ fun hx => by rw [(quiet e hx n).1]; exact (quiet e hx n).2

/-- The projection and exhaustion laws determine the rich prefix. -/
theorem prefix_unique {α : Type} (r : TRes α) (q : Prefix Event Outcome)
    (q' : Prefix Event SemanticAdapter.DraftV3.Outcome) (hproj : forget q' = q)
    (hexh : q'.final = some .exhausted ↔ r = .error .exhausted) :
    q' = terminalPrefix r q := by
  subst hproj
  rcases q' with ⟨events, final⟩
  show (⟨events, final⟩ : Prefix _ _) = ⟨events, terminal r (final.bind _)⟩
  congr 1
  by_cases hx : r = .error .exhausted
  · subst hx
    have := hexh.2 rfl
    simp only at this
    subst this
    rfl
  · rw [terminal_of_ne hx]
    match final with
    | none => rfl
    | some (.completed _) => rfl
    | some .exhausted => exact absurd (hexh.1 rfl) hx

/-- Any rich target policy meeting the two draft laws observes as `policy`. -/
theorem policy_unique {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (legacy : Total.ObservationPolicy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (quiet : ExhaustionQuiet p legacy)
    (rich : Policy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (hproj : ∀ e n, forget (rich.observe e n (fun _ => p.2.run e)) =
      legacy.observe e n (fun _ => p.2.run e))
    (hexh : ∀ e n, (rich.observe e n (fun _ => p.2.run e)).final = some .exhausted ↔
      p.2.run e = .error .exhausted) (e : State C Γ) (n : Nat) :
    rich.observe e n (fun _ => p.2.run e) =
      (policy p legacy quiet).observe e n (fun _ => p.2.run e) :=
  prefix_unique _ _ _ (hproj e n) (hexh e n)

/-- `ExhaustionQuiet` is necessary: any consistent rich target policy meeting
the two draft laws forces it on its legacy projection. -/
theorem quiet_necessary {C : Contract} {Γ : Ctx} (p : Blk C Γ)
    (legacy : Total.ObservationPolicy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (rich : Policy (fun (e : State C Γ) (_ : Nat) => p.2.run e))
    (hproj : ∀ e n, forget (rich.observe e n (fun _ => p.2.run e)) =
      legacy.observe e n (fun _ => p.2.run e))
    (hexh : ∀ e n, (rich.observe e n (fun _ => p.2.run e)).final = some .exhausted ↔
      p.2.run e = .error .exhausted) : ExhaustionQuiet p legacy := by
  intro e hx n
  have h0 := (hexh e 0).2 hx
  have heq : rich.observe e n (fun _ => p.2.run e) = rich.observe e 0 (fun _ => p.2.run e) :=
    (rich.consistent e 0 n (Nat.zero_le n)).final_eq h0
  refine ⟨by rw [← hproj e n, ← hproj e 0, heq], ?_⟩
  rw [← hproj e 0]
  simp [forget, h0]

end Solidity.Correctness.Lowering.Total.TargetTerminalDraft

/-! Projection of rich refinement to the legacy alphabet. -/
namespace Solidity.Correctness.Lowering.Total.TerminalProjectionDraft

open Solidity.Roadmap Solidity.Roadmap.G49Final
open Solidity.Correctness.Lowering.Total.SemanticAdapter.DraftV3

/-- The legacy view of a rich prefix: the draft `forget`. It sends exhaustion
to an unfinished prefix, so it is NOT an exhaustion/divergence law. -/
def terminalProjection (p : Prefix Event SemanticAdapter.DraftV3.Outcome) :
    Prefix Event Solidity.Roadmap.Outcome :=
  forget p

/-- The projection is monotone in the prefix order. -/
theorem terminalProjection_mono {a b : Prefix Event SemanticAdapter.DraftV3.Outcome}
    (h : a.Le b) : (terminalProjection a).Le (terminalProjection b) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ha | hb
  · exact .inl (by simp [terminalProjection, forget, ha])
  · exact .inr (by rw [hb])

/-- A rich certificate of the fixed-program comparison, under the projection
laws on both sides, is a legacy `PassCorrect` with the same abstraction and
resource translation. -/
def projectPass {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
    {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
    {sl : Total.ObservationPolicy se} {tl : Total.ObservationPolicy te}
    {sr : Policy se} {tr : Policy te} {abs : TE → SE}
    (c : Cert (comparison sl tl sr tr abs))
    (hs : ∀ e n, terminalProjection (sr.observe e n (se e)) = sl.observe e n (se e))
    (ht : ∀ e n, terminalProjection (tr.observe e n (te e)) = tl.observe e n (te e)) :
    PassCorrect sl.behaviour tl.behaviour where
  envAbs := abs
  envSound := c.envSound
  envOnto := c.envOnto
  need := c.need () trivial
  need_ok e r he ready := by
    obtain ⟨ha, hf, hg, hle⟩ := c.need_ok () trivial e r he ready.1 ready.2.1 ready.2.2
    refine ⟨⟨ha, hf, hg⟩, ?_⟩
    have := terminalProjection_mono hle
    simp only [Policy.language, comparison] at this
    rw [hs, ht] at this
    exact this
  back e r he ha hg := by
    obtain ⟨r', ha', hg', hle⟩ := c.back () trivial e r he ha hg
    refine ⟨r', ha', hg', ?_⟩
    have := terminalProjection_mono hle
    simp only [Policy.language, comparison] at this
    rw [hs, ht] at this
    exact this

/-- The projected pass and the rich certificate form the draft coupled
refinement, sharing abstraction and resource translation by construction. -/
def coupled {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
    {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
    {sl : Total.ObservationPolicy se} {tl : Total.ObservationPolicy te}
    {sr : Policy se} {tr : Policy te} {abs : TE → SE}
    (c : Cert (comparison sl tl sr tr abs))
    (hs : ∀ e n, terminalProjection (sr.observe e n (se e)) = sl.observe e n (se e))
    (ht : ∀ e n, terminalProjection (tr.observe e n (te e)) = tl.observe e n (te e)) :
    CoupledRefinement sl tl sr tr where
  legacy := projectPass c hs ht
  rich := c
  need_eq _ _ := rfl

end Solidity.Correctness.Lowering.Total.TerminalProjectionDraft
