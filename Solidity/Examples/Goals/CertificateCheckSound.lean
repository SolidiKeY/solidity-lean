import Solidity.Correctness.Automation.CertificateSound

/-! Pin for the plan goal `certificateCheckSound`. -/

namespace Solidity.Goals

/--
info: proved Solidity.Goals.certificateCheckSound ← Solidity.Automation.Certificate.check_sound plan vu3a-certificate-kernel
-/
#guard_msgs in
#roadmap_goal certificateCheckSound

example : Solidity.Goals.certificateCheckSound := Solidity.Automation.Certificate.check_sound

end Solidity.Goals
