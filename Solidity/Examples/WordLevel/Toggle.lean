import Solidity.Goals.WordLevel
import Solidity.WordLevel.Cert
import Solidity.Yul.Layout.View

/-!
# Word-level pilot on a contract

`uint n; Toggle t;` (`Toggle` is `{ bool on; uint n; }`) is in the pilot
fragment, and the repository's layout view (`Yul.Layout.view`) has the
placements the goal assumes, so the pipeline's certificates exist for it.
-/

namespace Solidity.Examples.WordLevel.Toggle

open Solidity.WordLevel

/-- `uint n; Toggle t;` -/
def toggle : Contract := { vars := [("n", .prim .uint), ("t", .ref (.struct "Toggle"))] }

theorem toggle_frag : Frag toggle := ⟨by decide, by decide⟩

/-- `t.on = true;` writes, after Pass A, the full word at slot `1`: `n` is
slot `0`, `t` slots `1` and `2`, and `on` its first member. -/
example : (TPath.member (C := toggle) (.there .here) (.here)).loc
    Yul.Layout.view.geometry ⟨fun _ => 0, false, .viaIR⟩ =
      ⟨.storage, 1, 0⟩ := rfl

/-- The composed certificate at the repository's view. -/
example (P : Goals.Shrink.Params) : ∃ closed, Nonempty (Roadmap.Cert
    ((passA Yul.Layout.view.geometry P toggle).comp (passB Yul.Layout.view.geometry P toggle)
      closed)) :=
  (pipeline_correct _ Yul.Layout.view_geometric P toggle toggle_frag).2.2

-- With the certificate imported, the goal reports proved.
/--
info: proved Solidity.Goals.wordLevelPipeline ← Solidity.WordLevel.pipeline_correct plan ab11-word-level-ir-pilot
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.wordLevelPipeline

example : Goals.wordLevelPipeline := pipeline_correct

end Solidity.Examples.WordLevel.Toggle
