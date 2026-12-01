import Solidity.AuditData.RegenerationSound

namespace Solidity.Examples.AuditData.RegenerationSound

/- A successful finite regeneration check matches every recorded byte list. -/
/-- info: 'Solidity.AuditData.regeneration_check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.AuditData.regeneration_check_sound

/--
info: proved Solidity.Goals.auditDataRegenerable ← Solidity.AuditData.regeneration_check_sound plan r1-regen-out-of-git
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.auditDataRegenerable

open Solidity.Goals.AuditData

private def item : Record := ⟨"item", [1, 2]⟩
private def script : Record := ⟨"script", [3]⟩

example : regenerationCheck [item] [script] ["item"] [item, script] = true := by decide
example : regenerationCheck [item] [script] ["item"] [item] = false := by decide

end Solidity.Examples.AuditData.RegenerationSound
