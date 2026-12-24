import Solidity.Examples.LabelledOld.Programs
import Solidity.Calculus.LabelledOld.Rules

/-!
# Labelled old states: what a small change of the definitions would break

Each theorem states a property of a definition of `Calculus/LabelledOld/` that
no other check of the labelled old layer notices when the definition is changed:
a claim without labels, the reason a program is refused for, and the names of
the snapshots.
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
the claim reads and that is not in scope, or the claim is no first-order formula.
Mutant: `Scope.resolve` refuses the latter as a loop without a frame. -/
theorem resolve_refusal {Γ Δ : Ctx} (Λ : Solidity.LabelledOld.Scope Δ) (θ : Thin Γ Δ)
    (A : Claim C Γ) {r : Refusal} (h : Λ.resolve θ A = .error r) :
    (∃ L ∈ A.labels, r = .outOfScope L ∧ Λ.at? L = none) ∨ r = .notFirstOrder := by
  unfold Scope.resolve at h
  split at h
  · next hr => cases h; exact .inl (ren_refusal Λ θ _ hr)
  · split at h
    · cases h; exact .inr rfl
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

/-- **Different labels have different snapshots by name**: the updates of two
labels declare locals of different names.  Mutant: `Label.vars` names all of them as the entry's. -/
theorem snapAt_names_inj {Δ : Ctx} {L M : Label} (ns : List Var)
    (h : (snapAt L : Upd C Δ (Olds ++ Δ)).names ns = (snapAt M : Upd C Δ (Olds ++ Δ)).names ns) :
    L = M := by
  have h : L.vars.1 = M.vars.1 := (List.cons.inj (List.cons.inj h).2).1
  cases L <;> cases M <;> simp [Label.vars, String.ext_iff, toString] at h ⊢ <;> exact h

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

/-- info: 'Solidity.Examples.MutationKills.LabelledOld.resolve_refusal' depends on axioms: [propext] -/
#guard_msgs in #print axioms resolve_refusal

/-- info: 'Solidity.Examples.MutationKills.LabelledOld.noFrame_refusal' depends on axioms: [propext] -/
#guard_msgs in #print axioms noFrame_refusal

/-- info: 'Solidity.Examples.MutationKills.LabelledOld.snapAt_names_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms snapAt_names_inj

end Solidity.Examples.MutationKills.LabelledOld
