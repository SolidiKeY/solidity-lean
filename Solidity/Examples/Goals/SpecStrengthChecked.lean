import Solidity.Goals.SpecStrengthChecked

/-! Pin and proof for the plan goal `specStrengthChecked`. -/

namespace Solidity.SpecStrength

/-- The recorded fixture verdicts are the ones the spec-strength tool reported. -/
theorem checked : Solidity.Goals.specStrengthChecked := by
  unfold Solidity.Goals.specStrengthChecked; decide

end Solidity.SpecStrength

namespace Solidity.Examples.Goals.SpecStrengthChecked

open Solidity.Goals Solidity.Goals.SpecStrength

/--
info: proved Solidity.Goals.specStrengthChecked ← Solidity.SpecStrength.checked plan ag2-spec-strength
-/
#guard_msgs in
#roadmap_goal specStrengthChecked

-- The check rejects a disagreeing row and a table missing a verdict kind.
#guard !checked [⟨"A.sol", "A.f", .strong⟩] [⟨"A.sol", "A.f", .vacuous⟩]
#guard !checked [⟨"A.sol", "A.f", .strong⟩, ⟨"A.sol", "A.g", .vacuous⟩]
  [⟨"A.sol", "A.f", .strong⟩, ⟨"A.sol", "A.g", .vacuous⟩]
#guard !checked [⟨"A.sol", "A.f", .strong⟩, ⟨"A.sol", "A.g", .weak []⟩, ⟨"A.sol", "A.h", .vacuous⟩]
  [⟨"A.sol", "A.f", .strong⟩, ⟨"A.sol", "A.g", .weak []⟩, ⟨"A.sol", "A.h", .vacuous⟩]

/-- info: 'Solidity.SpecStrength.checked' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.SpecStrength.checked

end Solidity.Examples.Goals.SpecStrengthChecked
