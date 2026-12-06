import Solidity.Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

/-! Executed syntax controls; no successful lowering or Source association is asserted. -/
namespace Solidity.Examples.Lowering.Total.FullDomainExpressionRoots
open Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

private def numeral : RawExpr → Option Nat
  | .num n => some n
  | _ => none

private theorem paths_num (n : Nat) : paths (.num n) = [[]] := by
  rw [paths]; rfl

private theorem paths_newArr (t : RawTy) (n : RawExpr) :
    paths (.newArr t n) = [] :: (paths n).map (0 :: ·) := by
  rw [paths]; simp [RawExpr.parts]

private theorem paths_binop (op : BinOp) (a b : RawExpr) :
    paths (.binop op a b) = [] :: ((paths a).map (0 :: ·) ++ (paths b).map (1 :: ·)) := by
  rw [paths]; simp [RawExpr.parts]

private theorem paths_index (a b : RawExpr) :
    paths (.index a b) = [] :: ((paths a).map (0 :: ·) ++ (paths b).map (1 :: ·)) := by
  rw [paths]; simp [RawExpr.parts]

private def destination : RawExpr :=
  .index (.newArr (.named "uint") (.binop .add (.num 2) (.num 3))) (.num 0)

private def typedSend : RawStmt :=
  .send (some (.named "bool")) destination (.num 7) (.num 8) false

#guard roots typedSend = [.legacy 0, .legacy 1, .typedSendDestination]
theorem control1 : roots typedSend = [.legacy 0, .legacy 1, .typedSendDestination] := by decide
#guard (rootAt typedSend (.legacy 0) >>= numeral) = some 7
theorem control2 : (rootAt typedSend (.legacy 0) >>= numeral) = some 7 := by decide
#guard (rootAt typedSend (.legacy 1) >>= numeral) = some 8
theorem control3 : (rootAt typedSend (.legacy 1) >>= numeral) = some 8 := by decide
#guard (rootAt typedSend (.legacy 2)).isNone
theorem control4 : (rootAt typedSend (.legacy 2)).isNone := by decide
#guard (rootAt typedSend .typedSendDestination >>= fun e => lookup e [0, 0, 1]
  >>= numeral) = some 3
theorem control5 : (rootAt typedSend .typedSendDestination >>= fun e => lookup e [0, 0, 1]
  >>= numeral) = some 3 := by decide
#guard paths destination = [[], [0], [0, 0], [0, 0, 0], [0, 0, 1], [1]]
theorem control6 : paths destination = [[], [0], [0, 0], [0, 0, 0], [0, 0, 1], [1]] := by
  simp only [destination, paths_index, paths_newArr, paths_binop, paths_num]; rfl
#guard (lookup destination [0, 1]).isNone
theorem control7 : (lookup destination [0, 1]).isNone := by decide

/-- `bool x = receiver.send(amount)`: even a malformed destination's syntax
is covered, including `new uint[](2 + 3)` under its index base. -/
example : rootAt typedSend .typedSendDestination = some destination ∧
    lookup destination [0] = some (.newArr (.named "uint")
      (.binop .add (.num 2) (.num 3))) := ⟨rfl, rfl⟩

private def tupleHoles : RawStmt :=
  .tupleAssign [none, some (.num 11), none, some (.num 12)] (.num 13)

#guard roots tupleHoles = [.legacy 0, .legacy 1, .legacy 2]
theorem control8 : roots tupleHoles = [.legacy 0, .legacy 1, .legacy 2] := by decide
#guard (direct tupleHoles).map numeral = [some 11, some 12, some 13]
theorem control9 : (direct tupleHoles).map numeral = [some 11, some 12, some 13] := by decide
#guard (rootAt tupleHoles (.legacy 3)).isNone
theorem control10 : (rootAt tupleHoles (.legacy 3)).isNone := by decide

/-- `(, a, , b) = rhs`: holes consume no legacy expression-root index. -/
example : direct tupleHoles = [.num 11, .num 12, .num 13] := rfl

private def annotation : RawLoopSpec :=
  { inv := [.num 1], qinv := [.imp (.num 2) (.num 3), .expr (.num 4)],
    dec := some (.num 5) }

private def ordered : List (Option Nat) :=
  [some 1, some 2, some 3, some 4, some 5, some 6]

#guard (direct (.whileLoop annotation (.num 6) [])).map numeral = ordered
theorem control11 : (direct (.whileLoop annotation (.num 6) [])).map numeral = ordered := by decide
#guard (direct (.doWhile annotation [] (.num 6))).map numeral = ordered
theorem control12 : (direct (.doWhile annotation [] (.num 6))).map numeral = ordered := by decide
#guard (direct (.loop annotation (.num 6) [])).map numeral = ordered
theorem control13 : (direct (.loop annotation (.num 6) [])).map numeral = ordered := by decide
#guard (direct (.forLoop annotation [] (some (.num 6)) [] [])).map numeral = ordered
theorem control14 : (direct (.forLoop annotation [] (some (.num 6)) [] [])).map numeral = ordered := by decide
#guard (direct (.forLoop annotation [] none [] [])).map numeral = ordered.take 5
theorem control15 : (direct (.forLoop annotation [] none [] [])).map numeral = ordered.take 5 := by decide
#guard (rootAt (.whileLoop annotation (.num 6) []) (.legacy 4) >>= numeral) = some 5
theorem control16 : (rootAt (.whileLoop annotation (.num 6) []) (.legacy 4) >>= numeral) = some 5 := by decide
#guard (rootAt (.whileLoop annotation (.num 6) []) (.legacy 5) >>= numeral) = some 6
theorem control17 : (rootAt (.whileLoop annotation (.num 6) []) (.legacy 5) >>= numeral) = some 6 := by decide

/-- Loop annotation order is invariant clauses, quantified clause expressions,
decreases expression, then the condition. -/
example : direct (.whileLoop annotation (.num 6) []) =
    [.num 1, .num 2, .num 3, .num 4, .num 5, .num 6] := rfl

end Solidity.Examples.Lowering.Total.FullDomainExpressionRoots
