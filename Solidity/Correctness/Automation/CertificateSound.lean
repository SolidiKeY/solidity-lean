import Solidity.Goals.CertificateCheckSound

/-! Certificates and reflected leaf checks retain the existing verified proof path. -/

namespace Solidity.Automation.Certificate

/-- Kernel certificates are sound, and reflected checks retain closer acceptance. -/
theorem check_sound : Solidity.Goals.certificateCheckSound :=
  ⟨fun _ _ _ _ _ cert => cert.proves,
    fun _ _ witness => witness.valid,
    fun _ _ _ h => Leaf.check_valid h,
    fun _ _ _ h => Leaf.check_accepts h⟩

end Solidity.Automation.Certificate
