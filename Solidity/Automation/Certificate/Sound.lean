import Solidity.Automation.Certificate.Basic
import Solidity.Calculus.Sound

/-!
# An accepted certificate proves its goal

`walk_sound` reads an accepted walk back as a `Proves` derivation, rule for
rule (`Seq.premise_sound` for the premise of the rule `Stmt.step` fires, the
witness's decider's soundness at a leaf); `Proves.fmlValid`, the calculus's
soundness, turns it into validity over every typed state.
-/

namespace Solidity.Automation.Certificate

open Solidity Decide Seq

variable {C : Contract} {R : RuleSet}

/-- A leaf a witness's decider accepts is proved. -/
theorem Witness.decide_sound {w : Witness} {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ}
    (h : w.decide H φ = true) : Proves C R [] H φ := by
  cases w <;> simp only [Witness.decide, Bool.and_eq_true] at h
  · exact leafCheckS_sound (isTrue_eq h)
  · exact .closeHolds (Seq.checkCore_valid (isTrue_eq h.2)) h.1
  · exact .closeHolds (Leaf.check_valid (isTrue_eq h.2)) h.1
  · exact .closeHolds (Leaf.check_valid (isTrue_eq h.2)) h.1

theorem when_some {st : Step} {r : RuleName} {x : Option (List Unit × Nat)} {y : List Unit × Nat}
    (h : when st r x = some y) : x = some y := by
  unfold when at h
  cases hs : (st == .rule r) <;> simp only [hs, cond_true, cond_false, reduceCtorEq] at h
  exact h

variable {cs : List Step}

/-- **An accepted walk is a derivation**, its index the context's largest. -/
theorem walk_sound : ∀ (n : Nat) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) (b : Nat)
    (ls : List Unit) (b' : Nat), walk R cs n H H.maxIdxH φ b = some (ls, b') →
    Proves C R [] H φ
  | 0, _, _, _, _, _, _, h => by simp only [walk, reduceCtorEq] at h
  | n + 1, _, H, φ, b, ls, b', h => by
    have ih : ∀ {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) b ls b',
        walk R cs n H H.maxIdxH φ b = some (ls, b') → Proves C R [] H φ :=
      fun H φ b ls b' h => walk_sound n H φ b ls b' h
    simp only [walk] at h
    split at h
    · cases h
    unfold anyGoal at h
    split at h
    · rename_i w _
      cases hw : w.decide H φ
      · simp only [hw, cond_false, reduceCtorEq] at h
      · exact Witness.decide_sound hw
    · exact .closeFalse (ih _ _ _ _ _ h)
    cases φ with
    | tt =>
      cases hb : H.boxOnly
      · simp only [hb, Bool.and_false, cond_false, reduceCtorEq] at h
      · exact .closeTrue hb
    | eq | wellFormed | not | havoc | anon | grow => cases h
    | and ψ χ =>
      have := both_sound (P := fun _ => True) (when_some h) (fun _ _ => trivial)
        (fun _ _ _ h _ => ih _ _ _ _ _ h) (fun _ _ _ h _ => ih _ _ _ _ _ h)
      exact .andIntro this.1 this.2
    | imp a ψ =>
      dsimp only at h
      split at h
      · exact .intro (ih _ _ _ _ _ h)
      · exact .hideLeft (ih _ _ _ _ _ h)
      · split at h
        · rename_i X hX
          rw [Fml.negModal?_eq hX]
          exact .notLeft (ih _ _ _ _ _ h)
        · cases h
      · cases h
    | upd m U ψ => exact .updIntro (ih _ _ _ _ _ (when_some h))
    | all x p ψ => exact .allIntro (ih _ _ _ _ _ (when_some h))
    | bind m x t ψ => exact .bindIntro (ih _ _ _ _ _ (when_some h))
    | allocAll x A ψ => exact .allocIntro (ih _ _ _ _ _ (when_some h))
    | modal m P κ ψ =>
      cases P with
      | nil => exact .empty (ih _ _ _ _ _ (when_some h))
      | cons s ω =>
        dsimp only at h
        split at h
        · rename_i p hp
          rw [← Hyps.fresh_eq_freshK] at hp
          exact premise_sound (P := fun _ => True) (fun H φ b ls b' h _ => ih H φ b ls b' h)
            (fun _ _ h => by cases h) H m s ω κ ψ p hp (when_some h) (fun _ _ => trivial)
        · cases h

/-- **Certificate checking is sound**: the goal of a certificate the
checker accepts is valid in every typed state. -/
theorem check_sound (C : Contract) (c : Cert C) (h : c.check = true) : Fml.Valid c.goal := by
  unfold Cert.check at h
  split at h
  · rename_i hw
    exact Proves.fmlValid (walk_sound (R := c.rules) _ .nil c.goal 0 _ _ hw)
  · cases h

/-- info: 'Solidity.Automation.Certificate.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms check_sound

end Solidity.Automation.Certificate
