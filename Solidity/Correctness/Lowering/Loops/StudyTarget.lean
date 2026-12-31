import Solidity.Semantics.Surface.LowerCorrect

namespace Solidity.Correctness.Lowering

/-- The surface loop theorem `Solidity.XProg.lowerLoops_correct`, under the name the
study goal `Solidity.Goals.loweringStudyTarget` registers. -/
theorem lowerLoops_correct : Solidity.LowerLoopsCorrect :=
  Solidity.XProg.lowerLoops_correct

end Solidity.Correctness.Lowering

/-- info: 'Solidity.Correctness.Lowering.lowerLoops_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Correctness.Lowering.lowerLoops_correct
