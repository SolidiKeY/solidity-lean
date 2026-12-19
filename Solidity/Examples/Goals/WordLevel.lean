import Solidity.Goals.WordLevel
import Solidity.WordLevel.Cert

namespace Solidity.Goals

/--
info: proved Solidity.Goals.wordLevelPipeline ← Solidity.WordLevel.pipeline_correct plan ab11-word-level-ir-pilot
-/
#guard_msgs in
#roadmap_goal wordLevelPipeline

/-- The pin's proof closes the goal statement. -/
example : wordLevelPipeline := Solidity.WordLevel.pipeline_correct

/--
info: 'Solidity.WordLevel.pipeline_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solidity.WordLevel.pipeline_correct

end Solidity.Goals
