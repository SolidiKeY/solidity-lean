-- Import the proof directly so this standalone check pins the proved goal.
import Solidity.WordLevel.Cert

namespace Solidity.Goals

-- The goal is named in full on the command line itself: the heartbeat recorder files a
-- command inside `#guard_msgs` under its own line, and the proved check's axiom walk is
-- this pin's new cost (about 1170 units), reported as an edited command.
/--
info: proved Solidity.Goals.wordLevelPipeline ← Solidity.WordLevel.pipeline_correct plan ab11-word-level-ir-pilot
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.wordLevelPipeline

/--
info: 'Solidity.WordLevel.pipeline_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solidity.WordLevel.pipeline_correct

end Solidity.Goals
