import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases
import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs

/-! `RankPotential.weight` of expressions that the measured knot hoists: the
returned expression, its weight, and the weight of the input. The rows are
evaluated, not kernel-checked; the bound they show is `outputsWithin_knotWith`.
The rank below only makes these runs succeed. No potential is proposed and
`Solidity.Goals.elabKernelTotal` is not proved. -/
namespace Solidity.Examples.ElabTotal.HoistOutputs
open Semantics ElabKnotLaws.RankPotential ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistStructuralDecreases

private def f : FunDecl :=
  { params := [("n", .prim .uint)], rets := [("r", .prim .uint)], body := [.ret (some (.name "n"))] }
private def C : Contract := { vars := [], funs := [("f", f), ("g", f)] }

private def rank : ElabV2.Call → ElabScope → (Nat × Nat × Nat) × Nat :=
  ElabV3.weightedRank C fun i _ => match i with
    | .hoist e => 100 * e.nodes
    | .stmt s => 100 * ((s.flatMapDeep RawStmt.exprs).map RawExpr.nodes).foldl max 0 +
        CalleeKernel.stmtWeight s
    | .callRet _ args .. => 100 * RawExpr.nodesList args

/-- The hoisted value of `e` in `uint x; bool b;`, its weight, and that of `e`. -/
private def hoisted (e : RawExpr) : Option (String × Nat × Nat) :=
  match (knotWith rank C (.hoist e)).runFrom { funs := C.funs }
      ([("x", .val .uint), ("b", .val .bool)], 1) with
  | .ok ((_, out), _) => some (out.toStr, weight C out, weight C e)
  | .error _ => none

private def x : RawExpr := .name "x"
private def b : RawExpr := .name "b"

-- An operator is rebuilt around a captured increment.
#guard hoisted (.binop .add x (.incDec .postInc x)) = some ("x + se1", 5, 6)
-- `&&` keeps a pure right operand, and becomes a name where that operand calls.
#guard hoisted (.binop .and b b) = some ("b && b", 29, 29)
#guard hoisted (.binop .and b (.binop .lt (.call "f" [x]) x)) = some ("se1", 1, 53)
-- A conditional likewise.
#guard hoisted (.ternary b x x) = some ("b ? x : x", 29, 29)
#guard hoisted (.ternary b (.call "f" [x]) x) = some ("se1", 1, 49)
-- A nested call, alone and under an operator.
#guard hoisted (.call "f" [.call "g" [x]]) = some ("se4", 1, 41)
#guard hoisted (.binop .mul (.call "f" [.call "g" [x]]) x) = some ("se5 * se1", 5, 45)
-- A built-in replaced by an expression: the length of the slice `x[x : x + x]`.
#guard hoisted (.call "#sliceLength" [.call "#sliceDesc" [x, x, .binop .add x x]]) =
  some ("(x + x) - x", 9, 65)

/-- The non-call branch of `HoistEntryBelow` at the measured knot: bounds on the
potential at `R := Lighter C` are all it still needs. -/
example [FreshNames] (D : Contract) (p : ElabV2.Call → ElabScope → Nat) (sc : ElabScope)
    (B : StructuralBounds D (Lighter D) p sc) (e : RawExpr) (noncall : ∀ f args, e ≠ .call f args)
    (st : ECtx × Nat) (memo : CallMemo) :
    ElabAgree.HoistConditional.HoistEntryBelow (ElabV3.weightedRank D p)
      (ElabV3.weightedRank D p (.hoist e) sc) (knotWith (ElabV3.weightedRank D p) D) e sc st memo :=
  hoistEntryBelow_structural B Nat.lt_trans (outputsWithin_knotWith _ D) e noncall st memo

/-- info: 'Solidity.ElabKnotLaws.RankPotential.structural_weighs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structural_weighs
/-- info: 'Solidity.ElabKnotLaws.RankPotential.outputsWithin_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_layer
/-- info: 'Solidity.ElabKnotLaws.RankPotential.knotWith_hoist_lighter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms knotWith_hoist_lighter
/-- info: 'Solidity.ElabKnotLaws.RankPotential.outputsWithin_knotWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin_knotWith

end Solidity.Examples.ElabTotal.HoistOutputs
