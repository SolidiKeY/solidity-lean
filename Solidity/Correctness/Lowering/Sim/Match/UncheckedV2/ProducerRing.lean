import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Coverage.LoweringReceipt

/-! Producer boundary lemmas for the primitive local ring fragment.
The public elaborator-to-assignment bridge and simulation composition remain
separate obligations; these lemmas do not assume or assert them. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.G16.Arithmetic

/-- The already-unchecked raw operator selected by the ring fragment. -/
def rawOp : RingOp → BinOp
  | .add => .addW
  | .sub => .subW
  | .mul => .mulW

/-- One primitive local assignment, with aliases permitted among all names. -/
def rawAssignment (op : RingOp) (dest left right : String) : RawStmt :=
  .assign (.name dest) (.binop (rawOp op) (.name left) (.name right))

/-- Actual unchecked respelling selects exactly the three wrapping operators.
This includes arbitrary local names and all destination/operand aliases. -/
theorem uncheck_assignment (op : RingOp) (dest left right : String) :
    uncheckStmts [.assign (.name dest) (.binop
      (match op with | .add => .add | .sub => .sub | .mul => .mul)
      (.name left) (.name right))] = .ok [rawAssignment op dest left right] := by
  have fuel (e : RawExpr) : RawExpr.mapMSlack + e.fuel =
      (4294967294 + e.fuel) + 2 := by
    simp only [RawExpr.mapMSlack]
    omega
  cases op <;> simp only [uncheckStmts, RawStmt.mapExprsM, RawExpr.uncheck,
    RawExpr.mapM, fuel] <;> rfl

/-- Actual standalone lowering leaves this loop-free assignment and both
producer state layers unchanged. No desired lowering result is assumed. -/
theorem lower_assignment [FreshNames] (op : RingOp) (dest left right : String)
    (scope : ElabScope) (before : Checker.Snapshot) :
    (((lowerAt none [rawAssignment op dest left right]).run scope).run
      before.locals).run before.memo =
      .ok (([rawAssignment op dest left right], before.locals), before.memo) := by
  apply Coverage.lowerAt_of_lowersTo
  exact ⟨3, rfl⟩

/-- Placement of a same-context assignment is derived from the actual chain
operation, including the resulting context; it is not a program certificate. -/
theorem chain_assignment [FreshNames] {C : Contract} (names : NCtx) {p : PrimTy}
    (dest : Idx names.ctx (.val p)) (value : Val C names.ctx p) :
    SProg.chain names.names names.ctx [SStmt.of names (.assignLocal dest value)] =
      .ok ⟨names.ctx, .cons (.assignLocal dest value) .nil⟩ := by
  simp only [SProg.chain, SStmt.place, SStmt.of]
  rfl

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing
