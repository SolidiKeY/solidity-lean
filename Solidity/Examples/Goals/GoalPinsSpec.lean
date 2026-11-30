import Solidity.Tools.GoalPins.Laws

namespace Solidity.Goals

/--
info: proved Solidity.Goals.goalPinsCorrect ← Solidity.GoalPins.correct plan gp-goal-pins
-/
#guard_msgs in
#roadmap_goal goalPinsCorrect

example : goalPinsCorrect := Solidity.GoalPins.correct

/--
info: 'Solidity.GoalPins.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solidity.GoalPins.correct

end Solidity.Goals
