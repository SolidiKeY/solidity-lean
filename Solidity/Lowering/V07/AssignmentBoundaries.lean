import Solidity.Lowering.V07.MixedAssignmentControls

namespace Solidity.Lowering.V07.AssignmentBoundaries
open Source.SemanticsExamples

def signedSource : Source.EMState E0 [.int Controls.i8,.int Controls.i8] :=
  (.cons (.int (-2) (by decide)) (.cons (.int 3 (by decide)) .nil),s0)
def signedTarget : State (default : Contract) [.val .int,.val .int] :=
  ((State.init default).push (integerValue Controls.i8 3 (by decide))).push
    (integerValue Controls.i8 (-2) (by decide))








end Solidity.Lowering.V07.AssignmentBoundaries
