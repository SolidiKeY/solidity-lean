-- Import the proof directly so this standalone check pins the proved goal.
import Solidity.WordLevel.Cert

namespace Solidity.Goals

/--
info: proved Solidity.Goals.wordLevelPipeline ← Solidity.WordLevel.pipeline_correct plan ab11-word-level-ir-pilot
-/
#guard_msgs in
#roadmap_goal wordLevelPipeline

end Solidity.Goals
