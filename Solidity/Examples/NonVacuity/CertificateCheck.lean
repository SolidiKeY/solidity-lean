import Solidity.Goals.CertificateCheckSound
import Solidity.Automation.Certificate.Sound
import Solidity.Calculus.Notation
import Solidity.Tools.Counterexample

/-!
# `certificateCheckSound` speaks about certificates that exist and matter

A certificate for a program with a branch and a storage write in each arm,
accepted by the kernel (`branchCert_check`), and its claim from the goal
(`claim_valid`).  With another final value the claim is false in the
contract's initial state (`wrongClaim_fails`).  The checker refuses the
certificate without any one of its steps (`step_removed`) and with the
witness of either bound's leaf changed (`witness_changed`).

The goal's one hypothesis is `c.check = true`: `hypothesis_needed` is a
certificate where it and the conclusion both fail.  It is sufficient, not
necessary: `step_removed`'s certificates are refused although their claim is
valid.  A witness `scoped` may be replaced by either other one
(`scoped_replaceable`), so a changed witness can only be refused at a leaf
that needs the premises dropped.
-/

namespace Solidity.Examples.NonVacuity.CertificateCheck

open Solidity Solidity.Automation.Certificate RuleName

local instance : InContract := ⟨StandardExample⟩

/-! ## An accepted certificate -/

/-- Where `age` counts the set flags among seven,
`if (a > 3) { total = 1; } else { total = 2; }` ends with `total` 1 or 2 by
the branch taken, and within a bound read from an eighth flag. -/
def claim : Fml StandardExample [] :=
  cdl!{ ∀ uint a;
    age = (flags[0] ? 1 : 0) + (flags[1] ? 1 : 0) + (flags[2] ? 1 : 0)
      + (flags[3] ? 1 : 0) + (flags[4] ? 1 : 0) + (flags[5] ? 1 : 0) + (flags[6] ? 1 : 0) →
    ⟨ if (a > 3) { total = 1; } else { total = 2; }; ⟩
      (((a > 3 → total == 1) ∧ (¬(a > 3) → total == 2)) ∧ total <= (flags[7] ? 3 : 2)) }

/-- One arm's steps: its write, then its two leaves, the final value closed
by `v` and the bound by `b`. -/
def arm (v b : Witness) : List Step :=
  [.rule update, .rule updIntro, .rule updIntro, .rule andIntro, .closeHolds v, .closeHolds b]

/-- The walk, the bounds' witnesses `b₁` (then) and `b₂` (else). -/
def steps (b₁ b₂ : Witness) : List Step :=
  [allIntro, intro, unfold, bind, update, split].map .rule ++ arm .scoped b₁ ++ arm .scoped b₂

/-- The final value needs the branch's premise.  The bound does not, but its
conditional must be lifted, and `scoped` lifts none of a leaf with more than six
(`Decide.liftConds`), as the precondition's seven: it is closed with the
premises dropped. -/
def branchCert : Cert StandardExample where
  goal := claim
  steps := steps .reflectAll .reflectAll

theorem branchCert_check : branchCert.check = true := by decide +kernel

/-- **The claim, from its certificate, by the goal.** -/
theorem claim_valid (sound : Goals.certificateCheckSound) : Fml.Valid claim :=
  sound _ branchCert branchCert_check

example : Fml.Valid claim := claim_valid check_sound

/-! ## The claim says something -/

/-- `claim`, the then-branch's final value 7 instead of 1. -/
def wrongClaim : Fml StandardExample [] :=
  cdl!{ ∀ uint a;
    age = (flags[0] ? 1 : 0) + (flags[1] ? 1 : 0) + (flags[2] ? 1 : 0)
      + (flags[3] ? 1 : 0) + (flags[4] ? 1 : 0) + (flags[5] ? 1 : 0) + (flags[6] ? 1 : 0) →
    ⟨ if (a > 3) { total = 1; } else { total = 2; }; ⟩
      (((a > 3 → total == 7) ∧ (¬(a > 3) → total == 2)) ∧ total <= (flags[7] ? 3 : 2)) }

/-- The argument `a = 5`, which takes the then-branch. -/
def five : List (Var × Semantics.CallValue) := [(.user "a", .uint (PrimTy.ofIntD .uint 5))]

/-- **False in the contract's initial state**, at `a = 5`. -/
theorem wrongClaim_fails : ¬ holds (State.init StandardExample) wrongClaim := by
  apply Fml.not_holds_of_peelC five
  rw [← Fml.peel_eq]
  exact Fml.eval3_ff (dom := fun p => [p.dflt]) (by decide +kernel)

/-! ## Refused certificates -/

/-- **No step is idle**: without any one of them the certificate is refused. -/
theorem step_removed : ∀ i < branchCert.steps.length,
    ({ branchCert with steps := branchCert.steps.eraseIdx i }).check = false := by
  have h : ((List.range branchCert.steps.length).all fun i =>
      !({ branchCert with steps := branchCert.steps.eraseIdx i }).check) = true := by decide +kernel
  exact fun i hi => by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.1 h i (List.mem_range.2 hi)

/-- **A changed witness is refused**, at either bound. -/
theorem witness_changed : ∀ w ∈ [Witness.scoped, .reflectTrue],
    ({ branchCert with steps := steps w .reflectAll }).check = false ∧
    ({ branchCert with steps := steps .reflectAll w }).check = false := by decide +kernel

/-- A leaf `scoped` closes, every witness closes. -/
theorem scoped_replaceable {C : Contract} {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ}
    (h : Witness.scoped.decide H φ = true) (w : Witness) : w.decide H φ = true := by
  have hs := isTrue_eq h
  simp only [Seq.leafCheckS, Seq.leafCheckOn] at hs
  cases hm : (H.wrap φ).modalFree <;> simp only [hm, cond_true, cond_false, reduceCtorEq] at hs
  cases w <;> first
    | exact h
    | simp only [Witness.decide, hm, Automation.Leaf.check_accepts hs]; rfl

/-! ## The goal's hypothesis -/

/-- **Without `c.check = true` the goal fails**: `branchCert`'s steps are
refused for the wrong claim, which is not valid. -/
theorem hypothesis_needed :
    ({ branchCert with goal := wrongClaim }).check = false ∧ ¬ Fml.Valid wrongClaim :=
  ⟨by decide +kernel, fun h => wrongClaim_fails (h (State.init StandardExample))⟩

/-- No certificate of the wrong claim is accepted, whatever its steps and rules. -/
theorem wrongClaim_refused (sound : Goals.certificateCheckSound) (cs : List Step) (R : RuleSet) :
    (Cert.mk wrongClaim cs R).check = false :=
  Bool.eq_false_iff.2 fun h => hypothesis_needed.2 (sound _ _ h)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.branchCert_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branchCert_check

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.claim_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claim_valid

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.wrongClaim_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wrongClaim_fails

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.step_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms step_removed

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.witness_changed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms witness_changed

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.scoped_replaceable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms scoped_replaceable

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.hypothesis_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hypothesis_needed

/-- info: 'Solidity.Examples.NonVacuity.CertificateCheck.wrongClaim_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wrongClaim_refused

end Solidity.Examples.NonVacuity.CertificateCheck
