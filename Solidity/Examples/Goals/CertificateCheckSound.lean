import Solidity.Goals.CertificateCheckSound
import Solidity.Automation.Certificate.Sound

/-! Pin for the plan goal `certificateCheckSound`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.certificateCheckSound ← Solidity.Automation.Certificate.check_sound plan vu3-certificates
-/
#guard_msgs in
#roadmap_goal certificateCheckSound

example : certificateCheckSound := Solidity.Automation.Certificate.check_sound

/-- info: 'Solidity.Automation.Certificate.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Automation.Certificate.check_sound

end Solidity.Goals
