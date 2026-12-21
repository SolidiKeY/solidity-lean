import Solidity.Calculus.Decision
import Solidity.Calculus.DecisionGivenHeapReason

/-! # Admission boundary for the given-heap literal-read source family
Actual coverage/proved results and old negative-state preservation.
This proof layer can depend on Decision; the low-level Answer module cannot.
-/
namespace Solidity.Decide.ResidueReason

/-- Every closed member is admitted under every unchanged waiver setting. -/
theorem GivenHeapLiteralReadReflexive.target {C : Contract} {φ : Fml C []}
    (w : GivenHeapLiteralReadReflexive φ) (waivers : Waivers) : φ.inTarget waivers = true := by
  rcases w with ⟨name, key, heq⟩
  subst φ
  rfl

/-- The actual memory coverage test includes this recognized source class. -/
theorem GivenHeapLiteralReadReflexive.memCovered {C : Contract} {φ : Fml C []}
    (w : GivenHeapLiteralReadReflexive φ) : φ.memCovered = true := by
  simp only [Fml.memCovered, givenHeapLiteralRead_complete w, Bool.or_true, Bool.true_or]

/-- No supplied coverage premise: exact source recognition provides the real route. -/
theorem GivenHeapLiteralReadReflexive.covered {C : Contract} {φ : Fml C []}
    (w : GivenHeapLiteralReadReflexive φ) : φ.Covered = true := by
  simp only [Fml.Covered, w.memCovered, Bool.or_true, Bool.true_or]

/-- The actual global verdict is proved; its positive certificate covers every state. -/
theorem GivenHeapLiteralReadReflexive.proved {C : Contract} {φ : Fml C []}
    (w : GivenHeapLiteralReadReflexive φ) : decideGoal φ = .proved := by
  have hd : decideGoal φ ≠ .unknown := decideGoal_complete w.covered w.hashFree
  cases he : decideGoal φ with
  | proved => rfl
  | refuted σ => exact False.elim ((decideGoal_refutes he) (w.validH σ))
  | unknown => exact False.elim (hd he)


end Solidity.Decide.ResidueReason
