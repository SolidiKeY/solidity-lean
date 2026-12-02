-- Import the proof directly so this standalone check pins the proved goal.
import Solidity.AuditData.RegenerationSound

namespace Solidity.Goals

/--
info: proved Solidity.Goals.auditDataRegenerable ← Solidity.AuditData.regeneration_check_sound plan r1-regen-out-of-git
-/
#guard_msgs in
#roadmap_goal auditDataRegenerable

open AuditData

private def a : Record := ⟨"a", [1, 2]⟩
private def b : Record := ⟨"b", [3]⟩
private def script : Record := ⟨"script", [4]⟩

-- Share the unchanged fixture lists across the independent acceptance checks.
private def inventory : List Record := [a, b]
private def retained : List Record := [script]
private def manifest : List String := ["a", "b"]

#guard regenerationCheck inventory retained manifest [a, b, script]
#guard !regenerationCheck inventory retained manifest [a, script]
#guard !regenerationCheck inventory retained manifest [⟨"a", [1, 9]⟩, b, script]
#guard !regenerationCheck inventory retained manifest [⟨"wrong", [1, 2]⟩, b, script]
#guard !regenerationCheck inventory retained ["a"] [a, b, script]
#guard !regenerationCheck inventory retained ["a", "a"] [a, b, script]
#guard !regenerationCheck inventory retained manifest [a, b, ⟨"script", [5]⟩]
#guard !regenerationCheck [a] [a] ["a"] [a]

end Solidity.Goals
