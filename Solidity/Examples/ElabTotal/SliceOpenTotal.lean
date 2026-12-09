import Solidity.Syntax.Elab.SliceOpenTotal

/-!
# Checks: the slice-opening obstruction

The partial `sliceNode` meets every `Leaves` hypothesis of
`SliceOpenTotal.sliceNode_cycle` at `cycleSt`, for each pair of flags, by
evaluation: outputs, flags and final state. Its ternary arm is the equation
the theorem assumes. So a total `sliceNodeT` with the partial bodies would, at
`cycleExpr`, first call itself at the same expression, flags and state;
evaluating the partial `sliceNode` at `cycleExpr` overflows the stack, so no
run of it is here.
-/

namespace Solidity.Examples.ElabTotal.SliceOpenTotal

open Solidity Solidity.SliceOpenTotal

/-- An observation of a run: output, flags and the whole final state. -/
def obs (r : (RawExpr × (Bool × Bool)) × SliceSt) : String :=
  let ((e, u), (vs, origins, k, pre)) := r
  reprStr (e, u, vs.map (fun (x, v) => (x, v.base, v.off, v.fin)), origins, k, pre.size)

/-- The four flag pairs. -/
def flags : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

#guard flags.all fun u => obs (sliceNode (.name "x") u cycleSt) == obs ((cycleCopy, u), cycleSt)
#guard flags.all fun u =>
  obs (sliceNode (.call "#sliceDesc" [.name "b", cycleExpr, .num 0]) u cycleSt) ==
    obs ((.call "#sliceDesc" [.name "b", cycleExpr, .num 0], u), cycleSt)
#guard flags.all fun u => obs (sliceNode (.name "b") u cycleSt) == obs ((.name "b", u), cycleSt)

/-- The cycle, read at an arbitrary node meeting the hypotheses: mapping
`.name "x"` reaches `cycleExpr` with the depth `cycleFuel` left. -/
example (node : RawExpr → SliceM RawExpr) (h : Leaves node) :
    RawExpr.mapM node (.name "x") (false, false) cycleSt =
      (do
        let r ← RawExpr.mapMFuel node cycleFuel cycleExpr
        let z ← RawExpr.mapMFuel node cycleFuel (.num 0)
        pure (.call "#sliceCopy" [.call "#sliceDesc" [.name "b", r, z]]) :
        SliceM RawExpr) (false, false) cycleSt :=
  mapM_name_runs_cycle node h _

end Solidity.Examples.ElabTotal.SliceOpenTotal
