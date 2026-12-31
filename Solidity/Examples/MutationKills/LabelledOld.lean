import Solidity.Examples.LabelledOld.Programs
import Solidity.Calculus.LabelledOld.Rules

/-!
# Labelled old states: what a small change of the definitions would break

Each theorem states a property of a definition of `Calculus/LabelledOld/` that is
false after the small change its docstring names (`Mutant:`), where the modules
using the definition still checked or only a proof in them had to change.
-/

namespace Solidity.Examples.MutationKills.LabelledOld

open Solidity.LabelledOld Solidity.Examples.LabelledOld

variable {C : Contract}

/-- **A claim without labels is its formula in the current state**, whatever was captured.
Mutant: `Claim.now` claims `true`. -/
theorem holds_now {Γ : Ctx} (φ : Fml C Γ) (s : Config C Γ) : (Claim.now φ).Holds s ↔ holds s.1 φ :=
  ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨_, rfl, h⟩⟩

/-- Labels are refused only for one that is read and not in scope.  Mutant: `Scope.ren`
names the first label read where a later one is missing. -/
theorem ren_refusal {Γ Δ : Ctx} (Λ : Solidity.LabelledOld.Scope Δ) (θ : Thin Γ Δ) {r : Refusal} :
    (Ls : List Label) → Λ.ren θ Ls = .error r → ∃ L ∈ Ls, r = .outOfScope L ∧ Λ.at? L = none
  | [], h => by cases h
  | L :: Ls, h => by
    unfold Scope.ren at h
    split at h
    · next hL => cases h; exact ⟨L, .head _, rfl, hL⟩
    · next hr =>
      cases h
      obtain ⟨M, hM, h⟩ := ren_refusal Λ θ Ls hr
      exact ⟨M, .tail _ hM, h⟩
    · cases h

/-- **A refused claim is refused for its own fault**: the refusal names a label
the claim reads and that is not in scope, or its labels are in scope and its body
is no first-order formula (`Fml.ren?`).
Mutant: `Scope.resolve` refuses the latter as a loop without a frame. -/
theorem resolve_refusal {Γ Δ : Ctx} (Λ : Solidity.LabelledOld.Scope Δ) (θ : Thin Γ Δ)
    (A : Claim C Γ) {r : Refusal} (h : Λ.resolve θ A = .error r) :
    (∃ L ∈ A.labels, r = .outOfScope L ∧ Λ.at? L = none) ∨
      r = .notFirstOrder ∧ ∃ ρ, Λ.ren θ A.labels = .ok ρ ∧ A.body.ren? ρ = none := by
  unfold Scope.resolve at h
  split at h
  · next hr => cases h; exact .inl (ren_refusal Λ θ _ hr)
  · next ρ hρ =>
    split at h
    · next hb => cases h; exact .inr ⟨rfl, ρ, hρ, hb⟩
    · cases h

/-- **A loop whose body has no frame is refused for that**, its invariant resolved.
Mutant: `Labelled.vc` refuses it as no first-order formula. -/
theorem noFrame_refusal {Γ Γ₁ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : Solidity.LabelledOld.Scope Δ}
    {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₁} {Q : Labelled C Γ Γ'}
    {post : PostC C Γ' Δ} {ι : Fml C Δ} (hI : Λ.resolve θ I = .ok ι)
    (hf : (body.erase.wk θ).2.2.frame = none) :
    (Labelled.loop I c body Q).vc θ Λ post = .error .noFrame := by
  unfold Labelled.vc
  simp only [hI, hf]

/-- **Different labels have different snapshots by name**: the updates of two labels
declare a storage local and a ledger local, and neither name is the other label's.
Mutant: `Label.vars` names all of them as the entry's. -/
theorem snapAt_names_ne {Δ : Ctx} {L M : Label} (hLM : L ≠ M) : ∃ x y x' y' : Var,
    (snapAt L : Upd C Δ (Olds ++ Δ)).names [] = [y, x] ∧
      (snapAt M : Upd C Δ (Olds ++ Δ)).names [] = [y', x'] ∧ x ≠ x' ∧ y ≠ y' := by
  refine ⟨_, _, _, _, rfl, rfl, fun h => hLM ?_, fun h => hLM ?_⟩ <;>
    cases L <;> cases M <;> simp [Label.vars, String.ext_iff, toString] at h ⊢ <;> exact h

/-! ## What is captured -/

/-- **Where a function is entered only the entry is captured.**
Mutant: `History.entry` has the entry's state at every label. -/
theorem entry_only {Γ : Ctx} (σ : State C Γ) (L : Name) : History.entry σ (.named L) = none := rfl

/-- **A claim that holds reads captured labels only.**
Mutant: `Claim.Holds` is vacuous where a label was never captured. -/
theorem captured_of_holds {Γ : Ctx} {A : Claim C Γ} {s : Config C Γ} (h : A.Holds s) :
    ∀ L ∈ A.labels, s.2 L ≠ none := by
  have key : ∀ (Ls : List Label) {τ}, recall s.2 s.1 Ls = some τ → ∀ L ∈ Ls, s.2 L ≠ none := by
    intro Ls
    induction Ls with
    | nil => intro _ _ _ hL; cases hL
    | cons M Ls ih =>
      intro _ hr L hL
      obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨_, hr, _⟩ := Option.map_eq_some_iff.1 hr
      cases hL with
      | head => rw [hx]; exact Option.some_ne_none x
      | tail _ hL => exact ih hr L hL
  obtain ⟨_, hr, _⟩ := h
  exact key _ hr

/-! ## Where a run and a path come to a claim -/

section Loop

variable {Γ Γ₁ Γ' : Ctx} {I : Claim C Γ} {c : Val C Γ .bool} {body : Labelled C Γ Γ₁}
  {Q : Labelled C Γ Γ'}

/-- **A loop's invariant is claimed where the loop starts.**
Mutant: `Arrives.head` comes to the claim `true`. -/
theorem invariant_at_start (s : Config C Γ) : Arrives (.loop I c body Q) s I s := .head

/-- **A loop's invariant is claimed after a turn**, where the body ended.
Mutant: `Arrives.turn` goes on from where the turn started. -/
theorem invariant_after_turn {s : Config C Γ} {u : Config C Γ₁} (hc : c.evalT s.1 = .ok true)
    (hr : body.run s = .ok u) : Arrives (.loop I c body Q) s I (Labelled.dropC body.ext u) :=
  .turn hc hr .head

/-- **An invariant that reads a label not captured before the loop misses it.**
Mutant: `Reaches.head` reads no label. -/
theorem misses_invariant {L : Label} (hL : L ∈ I.labels) (h : L ≠ .entry) (ens : Claim C Γ') :
    MissesLabel (.loop I c body Q) ens :=
  .inl ⟨_, _, L, .head, hL, by simpa only [List.mem_singleton] using h⟩

end Loop

/-- **A claim in the `else` branch that reads a label not captured before misses it.**
Mutant: `Reaches.els` follows the other branch. -/
theorem misses_else {Γ Γ₁ Γ₂ Γ' : Ctx} {A : Claim C Γ} {c : Val C Γ .bool} {thn : Labelled C Γ Γ₁}
    {R : Labelled C Γ Γ₂} {Q : Labelled C Γ Γ'} {L : Label} (hL : L ∈ A.labels) (h : L ≠ .entry)
    (ens : Claim C Γ') : MissesLabel (.ite c thn (.assert A R) Q) ens :=
  .inl ⟨_, _, L, .els .here, hL, by simpa only [List.mem_singleton] using h⟩

/-- **A postcondition that reads a label the program does not capture misses it.**
Mutant: `MissesLabel` looks at the claims inside the program only. -/
theorem misses_ensures {Γ : Ctx} {ens : Claim C Γ} {L : Label} (hL : L ∈ ens.labels)
    (h : L ≠ .entry) : MissesLabel .nil ens :=
  .inr ⟨_, L, .nil, hL, by simpa only [List.mem_singleton] using h⟩

/-- **Past an `if` a path has the labels of the branch it took.**
Mutant: `Reaches.join` goes on with the labels before the `if`. -/
theorem reaches_past_if {Γ Γ₂ Γ' : Ctx} {A : Claim C Γ} {c : Val C Γ .bool} {els : Labelled C Γ Γ₂}
    {Q : Labelled C Γ Γ'} (L : Name) (ls : List Label) :
    Reaches (.ite c (.label L .nil) els (.assert A Q)) ls A.labels (.named L :: ls) :=
  .join (.thn (.label .nil) .nil) .here

/-! ## On the standard example -/

local instance : InContract := ⟨StandardExample⟩

/-- A claim reading the entry and `here`, which is never captured: the refusal names
`here`, not the entry. -/
example : (Labelled.assert ⟨[.entry, .named "here"], .tt⟩ .nil : Labelled StandardExample [] []).obligation
    .tt (.now .tt) = .error (.outOfScope (.named "here")) := rfl

/-- `while (total < age) { values.pop(); }`: the body has no frame. -/
example : (Labelled.loop (.now .tt) someTest (.code (sol{ values.pop(); }) .nil) .nil :
    Labelled StandardExample [] []).obligation .tt (.now .tt) = .error .noFrame := rfl

/-- An assertion with a program in it is refused as no first-order formula. -/
example : (Labelled.assert (.now cdl!{ [ total = total + 1; ] true }) .nil :
    Labelled StandardExample [] []).obligation .tt (.now .tt) = .error .notFirstOrder := rfl

/-- info: 'Solidity.Examples.MutationKills.LabelledOld.holds_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holds_now
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.ren_refusal' does not depend on any axioms -/
#guard_msgs in #print axioms ren_refusal
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.resolve_refusal' depends on axioms: [propext] -/
#guard_msgs in #print axioms resolve_refusal
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.noFrame_refusal' depends on axioms: [propext] -/
#guard_msgs in #print axioms noFrame_refusal
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.snapAt_names_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms snapAt_names_ne
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.entry_only' depends on axioms: [propext] -/
#guard_msgs in #print axioms entry_only
/--
info: 'Solidity.Examples.MutationKills.LabelledOld.captured_of_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms captured_of_holds
/--
info: 'Solidity.Examples.MutationKills.LabelledOld.invariant_at_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms invariant_at_start
/--
info: 'Solidity.Examples.MutationKills.LabelledOld.invariant_after_turn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms invariant_after_turn
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.misses_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms misses_invariant
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.misses_else' depends on axioms: [propext] -/
#guard_msgs in #print axioms misses_else
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.misses_ensures' depends on axioms: [propext] -/
#guard_msgs in #print axioms misses_ensures
/-- info: 'Solidity.Examples.MutationKills.LabelledOld.reaches_past_if' depends on axioms: [propext] -/
#guard_msgs in #print axioms reaches_past_if

end Solidity.Examples.MutationKills.LabelledOld
