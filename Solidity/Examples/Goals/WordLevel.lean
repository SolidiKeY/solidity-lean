import Solidity.Goals.WordLevel
import Solidity.WordLevel.Cert

namespace Solidity.Goals

/-- info: proved Solidity.Goals.wordLevelPipeline ← Solidity.WordLevel.pipeline_correct plan ab11-word-level-ir-pilot -/
#guard_msgs in
#roadmap_goal Solidity.Goals.wordLevelPipeline

/-- The pin's proof closes the goal statement. -/
example : wordLevelPipeline := Solidity.WordLevel.pipeline_correct

end Solidity.Goals
