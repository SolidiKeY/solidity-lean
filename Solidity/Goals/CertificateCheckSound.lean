import Solidity.Tools.Goal
import Solidity.Automation.Certificate.Basic

/-! The plan goal `certificateCheckSound` (`vu3-certificates`), one module per goal:
small certificates (`docs/feature-work/trust-usability.md` U04), the walk a
search selected written down as rule applications by their `Proves` names
and leaf witnesses checked by the proved leaf deciders, checked without search. -/

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Automation.Certificate

/-- Every certificate the decidable checker `Cert.check` accepts proves its
goal valid in every typed state (`Fml.Valid`, `Calculus/Logic.lean`). -/
@[goal Solidity.Automation.Certificate.check_sound "vu3-certificates"]
def certificateCheckSound : Prop :=
  ∀ (C : Contract) (c : Cert C), c.check = true → Fml.Valid c.goal

end Solidity.Goals
