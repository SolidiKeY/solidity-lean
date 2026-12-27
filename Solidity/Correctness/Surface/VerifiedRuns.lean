import Solidity.Calculus.ExactRun
import Solidity.Calculus.Sound.TryConditions
import Solidity.Semantics.Surface.Lower

/-!
# A verified lowered body verifies the surface body

The calculus proves a modality over the lowered block `s` of a surface body
`X` (`X.lowerLoops = .ok s`).  Here that modality is read as a statement
about `X.runTop`, the run of the body with its jumps.

**Conditional.** Every theorem that takes `correct : LowerLoopsCorrect` holds
only under that hypothesis, which is not proved here: it is the open goal
`Solidity.Goals.lowerLoopsCorrectV2`, owned by the plan step
`ss4e-surface-lower-assembly`, whose proof discharges it.

* **Box** (`box_lowered_iff`): `X.runTop` does not panic, and each normal end
  satisfies the postcondition.  Every other halt (`revert`, `revertWith`,
  `diverge`, `exhausted`) is allowed (`box_lowered_halt`, `box_lowered_of_halt`).
* **Diamond** (`diamond_lowered_iff`): `X.runTop` ends normally in a state
  that satisfies the postcondition, *or is `exhausted`*: the modality accepts
  exhaustion.  So a normal end needs that the run is not exhausted
  (`diamond_lowered_normal`), and `diamond_without_normal_end` is a body for
  which the diamond holds with no normal end.
* **Validity** (`box_valid_iff`, `diamond_valid_iff` and their corollaries):
  the same in every state, for a body that starts in the empty context.
-/

namespace Solidity

variable {C : Contract}

namespace XProg

variable {Γ Δ : Ctx} {X : XProg C Γ Δ} {s : Stmt C Γ Γ}

/-- **A modality over the lowered block speaks of the surface run**: it says
of `X.runTop` what it says of any run (`Modality.afterRunTR`).  Conditional
on `LowerLoopsCorrect`. -/
theorem modal_lowered_iff (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    (m : Modality) (σ : State C Γ) (φ : Fml C Γ) :
    holds σ (.modal m (XLower.one s) .nil φ) ↔
      m.afterRunTR (fun o => holds o.st φ) (X.runTop σ) := by
  rw [XLower.one, holds_modal_cons_iff, Stmt.runSt, correct C Γ Δ X s σ hs]
  cases X.runTop σ with
  | ok o => exact ⟨fun h => ⟨h.1.1, nofun⟩, fun h => ⟨⟨h.1, nofun⟩, nofun⟩⟩
  | error e =>
    exact and_congr Iff.rfl (not_congr
      ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩)

/-! ## The box -/

/-- **The box, exactly**: the surface run does not panic, and every normal
end satisfies the postcondition.  Conditional on `LowerLoopsCorrect`. -/
theorem box_lowered_iff (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    (σ : State C Γ) (φ : Fml C Γ) :
    holds σ (.modal .box (XLower.one s) .nil φ) ↔
      X.runTop σ ≠ .error .panic ∧ ∀ o, X.runTop σ = .ok o → holds o.st φ := by
  rw [modal_lowered_iff correct hs]
  cases X.runTop σ with
  | ok o => exact ⟨fun h => ⟨h.2, fun _ ho => by cases ho; exact h.1⟩, fun h => ⟨h.2 o rfl, h.1⟩⟩
  | error e => exact ⟨fun h => ⟨h.2, fun _ ho => nomatch ho⟩, fun h => ⟨trivial, h.1⟩⟩

/-- **What a proved box gives**: every normal end of the surface run
satisfies the postcondition.  Conditional on `LowerLoopsCorrect`. -/
theorem box_lowered_normal (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    {σ : State C Γ} {φ : Fml C Γ} (h : holds σ (.modal .box (XLower.one s) .nil φ))
    {o : Out C σ.H Γ} (run : X.runTop σ = .ok o) : holds o.st φ :=
  ((box_lowered_iff correct hs σ φ).1 h).2 o run

/-- **What a proved box says of each halt**: the surface run may revert, with
or without data, diverge or be exhausted; it does not panic.  Conditional on
`LowerLoopsCorrect`. -/
theorem box_lowered_halt (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    {σ : State C Γ} {φ : Fml C Γ} (h : holds σ (.modal .box (XLower.one s) .nil φ))
    {e : THalt} (run : X.runTop σ = .error e) :
    e = .revert ∨ (∃ d, e = .revertWith d) ∨ e = .diverge ∨ e = .exhausted := by
  have hp := ((box_lowered_iff correct hs σ φ).1 h).1
  cases e with
  | panic => exact absurd run hp
  | revert => exact .inl rfl
  | revertWith d => exact .inr (.inl ⟨d, rfl⟩)
  | diverge => exact .inr (.inr (.inl rfl))
  | exhausted => exact .inr (.inr (.inr rfl))

/-- Conversely, where the surface run halts other than by a panic, the box
holds for every postcondition.  Conditional on `LowerLoopsCorrect`. -/
theorem box_lowered_of_halt (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    {σ : State C Γ} {e : THalt} (run : X.runTop σ = .error e) (he : e ≠ .panic) (φ : Fml C Γ) :
    holds σ (.modal .box (XLower.one s) .nil φ) := by
  rw [modal_lowered_iff correct hs, run]
  exact ⟨trivial, fun h => he (Except.error.inj h)⟩

/-! ## The diamond -/

/-- **The diamond, exactly**: the surface run ends normally in a state that
satisfies the postcondition, or it is exhausted.  Conditional on
`LowerLoopsCorrect`. -/
theorem diamond_lowered_iff (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    (σ : State C Γ) (φ : Fml C Γ) :
    holds σ (.modal .diamond (XLower.one s) .nil φ) ↔
      (∃ o, X.runTop σ = .ok o ∧ holds o.st φ) ∨ X.runTop σ = .error .exhausted := by
  rw [modal_lowered_iff correct hs, diamond_result_iff]

/-- **What a proved diamond gives**: a surface run that is not exhausted ends
normally in a state that satisfies the postcondition.  Conditional on
`LowerLoopsCorrect`. -/
theorem diamond_lowered_normal (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    {σ : State C Γ} {φ : Fml C Γ} (h : holds σ (.modal .diamond (XLower.one s) .nil φ))
    (hx : X.runTop σ ≠ .error .exhausted) : ∃ o, X.runTop σ = .ok o ∧ holds o.st φ :=
  ((diamond_lowered_iff correct hs σ φ).1 h).resolve_right hx

/-- Conversely, a normal end that satisfies the postcondition gives the
diamond.  Conditional on `LowerLoopsCorrect`. -/
theorem diamond_lowered_of_normal (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    {σ : State C Γ} {φ : Fml C Γ} {o : Out C σ.H Γ} (run : X.runTop σ = .ok o)
    (ho : holds o.st φ) : holds σ (.modal .diamond (XLower.one s) .nil φ) :=
  (diamond_lowered_iff correct hs σ φ).2 (.inl ⟨o, run, ho⟩)

/-! ## Validity, from the empty context -/

section Valid

variable {X : XProg C [] Δ} {s : Stmt C [] []} {φ : Fml C []}

/-- **The box is valid** exactly when, from every state, the surface run does
not panic and every normal end satisfies the postcondition.  Conditional on
`LowerLoopsCorrect`. -/
theorem box_valid_iff (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s) :
    Fml.Valid (.modal .box (XLower.one s) .nil φ) ↔
      ∀ σ, X.runTop σ ≠ .error .panic ∧ ∀ o, X.runTop σ = .ok o → holds o.st φ :=
  forall_congr' fun σ => box_lowered_iff correct hs σ φ

/-- **The diamond is valid** exactly when, from every state, the surface run
ends normally in a state that satisfies the postcondition, or is exhausted.
Conditional on `LowerLoopsCorrect`. -/
theorem diamond_valid_iff (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s) :
    Fml.Valid (.modal .diamond (XLower.one s) .nil φ) ↔
      ∀ σ, (∃ o, X.runTop σ = .ok o ∧ holds o.st φ) ∨ X.runTop σ = .error .exhausted :=
  forall_congr' fun σ => diamond_lowered_iff correct hs σ φ

/-- **A valid box verifies the surface body**: from every state, every normal
end satisfies the postcondition.  Conditional on `LowerLoopsCorrect`. -/
theorem box_valid_normal (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    (h : Fml.Valid (.modal .box (XLower.one s) .nil φ)) (σ : State C [])
    {o : Out C σ.H []} (run : X.runTop σ = .ok o) : holds o.st φ :=
  box_lowered_normal correct hs (h σ) run

/-- **A valid diamond verifies the surface body**: from every state where
the run is not exhausted, it ends normally and satisfies the
postcondition.  Conditional on `LowerLoopsCorrect`. -/
theorem diamond_valid_normal (correct : LowerLoopsCorrect) (hs : X.lowerLoops = .ok s)
    (h : Fml.Valid (.modal .diamond (XLower.one s) .nil φ)) (σ : State C [])
    (hx : X.runTop σ ≠ .error .exhausted) : ∃ o, X.runTop σ = .ok o ∧ holds o.st φ :=
  diamond_lowered_normal correct hs (h σ) hx

end Valid

/-- **The exhaustion case of the diamond is real**: the body `assume(false);`
(a statement no Solidity source writes) lowers, the diamond of its lowering
is valid even for the postcondition `false`, and its surface run is exhausted
from every state.  Unconditional. -/
theorem diamond_without_normal_end :
    ∃ (X : XProg C [] []) (s : Stmt C [] []), X.lowerLoops = .ok s ∧
      Fml.Valid (.modal .diamond (XLower.one s) .nil (.not .tt)) ∧
      ∀ σ, X.runTop σ = .error .exhausted :=
  ⟨.cons (.stmt .assumeFalse) .nil, _, rfl, fun _ => ⟨rfl, nofun⟩, fun _ => rfl⟩

end XProg

/-! ## Axioms -/

/-- info: 'Solidity.XProg.box_lowered_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.box_lowered_halt

/-- info: 'Solidity.XProg.box_lowered_of_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.box_lowered_of_halt

/-- info: 'Solidity.XProg.box_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.box_valid_iff

/-- info: 'Solidity.XProg.box_valid_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.box_valid_normal

/-- info: 'Solidity.XProg.diamond_lowered_of_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.diamond_lowered_of_normal

/-- info: 'Solidity.XProg.diamond_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.diamond_valid_iff

/-- info: 'Solidity.XProg.diamond_valid_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.diamond_valid_normal

/-- info: 'Solidity.XProg.diamond_without_normal_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.diamond_without_normal_end

end Solidity
