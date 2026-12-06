import Solidity.Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

/-! Executed syntax controls; no successful lowering or Source association is asserted. -/
namespace Solidity.Examples.Lowering.Total.FullDomainExpressionRoots
open Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

private def numeral : RawExpr → Option Nat
  | .num n => some n
  | _ => none

/-- A numeric literal has only its root path. -/
private theorem paths_num (n : Nat) : paths (.num n) = [[]] := by
  rw [paths]; rfl

/-- Allocation paths descend through the length expression at index zero. -/
private theorem paths_newArr (t : RawTy) (n : RawExpr) :
    paths (.newArr t n) = [] :: (paths n).map (0 :: ·) := by
  rw [paths]; simp [RawExpr.parts]

/-- Binary operand paths retain left and right indices. -/
private theorem paths_binop (op : BinOp) (a b : RawExpr) :
    paths (.binop op a b) = [] :: ((paths a).map (0 :: ·) ++ (paths b).map (1 :: ·)) := by
  rw [paths]; simp [RawExpr.parts]

/-- Index-expression paths retain base and key indices. -/
private theorem paths_index (a b : RawExpr) :
    paths (.index a b) = [] :: ((paths a).map (0 :: ·) ++ (paths b).map (1 :: ·)) := by
  rw [paths]; simp [RawExpr.parts]

private def destination : RawExpr :=
  .index (.newArr (.named "uint") (.binop .add (.num 2) (.num 3))) (.num 0)

private def typedSend : RawStmt :=
  .send (some (.named "bool")) destination (.num 7) (.num 8) false

#guard roots typedSend = [.legacy 0, .legacy 1, .typedSendDestination]
/-- Typed send keeps two legacy roots and the separate destination. -/
theorem typedSend_roots : roots typedSend = [.legacy 0, .legacy 1, .typedSendDestination] :=
  (typedSend_legacy (.named "bool") destination (.num 7) (.num 8) false).2
#guard (rootAt typedSend (.legacy 0) >>= numeral) = some 7
/-- Typed send receiver remains legacy root zero. -/
theorem typedSend_receiver : (rootAt typedSend (.legacy 0) >>= numeral) = some 7 := by decide
#guard (rootAt typedSend (.legacy 1) >>= numeral) = some 8
/-- Typed send amount remains legacy root one. -/
theorem typedSend_amount : (rootAt typedSend (.legacy 1) >>= numeral) = some 8 := by decide
#guard (rootAt typedSend (.legacy 2)).isNone
/-- Typed send has no third legacy root. -/
theorem typedSend_legacy_refusal : (rootAt typedSend (.legacy 2)).isNone := by decide
#guard (rootAt typedSend .typedSendDestination >>= fun e => lookup e [0, 0, 1]
  >>= numeral) = some 3
/-- The nested `new uint[](2 + 3)` length operand is reachable from the destination. -/
theorem typedSend_nested_length : (rootAt typedSend .typedSendDestination >>= fun e => lookup e [0, 0, 1]
  >>= numeral) = some 3 := by decide
#guard paths destination = [[], [0], [0, 0], [0, 0, 0], [0, 0, 1], [1]]
/-- The finite path list covers the indexed allocation and both length operands. -/
theorem destination_paths : paths destination = [[], [0], [0, 0], [0, 0, 0], [0, 0, 1], [1]] := by
  simp only [destination, paths_index, paths_newArr, paths_binop, paths_num]; rfl
#guard (lookup destination [0, 1]).isNone
/-- An allocation has no second child. -/
theorem destination_refusal : (lookup destination [0, 1]).isNone := by decide

/-- `bool x = receiver.send(amount)`: even a malformed destination's syntax
is covered, including `new uint[](2 + 3)` under its index base. -/
example : rootAt typedSend .typedSendDestination = some destination ∧
    lookup destination [0] = some (.newArr (.named "uint")
      (.binop .add (.num 2) (.num 3))) := ⟨rfl, rfl⟩

private def tupleHoles : RawStmt :=
  .tupleAssign [none, some (.num 11), none, some (.num 12)] (.num 13)

#guard roots tupleHoles = [.legacy 0, .legacy 1, .legacy 2]
/-- Tuple assignment holes consume no legacy root index. -/
theorem tuple_roots : roots tupleHoles = [.legacy 0, .legacy 1, .legacy 2] := by decide
#guard (direct tupleHoles).map numeral = [some 11, some 12, some 13]
/-- Tuple assignment retains both present targets before its right-hand side. -/
theorem tuple_fields : (direct tupleHoles).map numeral = [some 11, some 12, some 13] := by decide
#guard (rootAt tupleHoles (.legacy 3)).isNone
/-- Tuple assignment refuses a root beyond its present fields. -/
theorem tuple_refusal : (rootAt tupleHoles (.legacy 3)).isNone := by decide

/-- `(, a, , b) = rhs`: holes consume no legacy expression-root index. -/
example : direct tupleHoles = [.num 11, .num 12, .num 13] := rfl

private def annotation : RawLoopSpec :=
  { inv := [.num 1], qinv := [.imp (.num 2) (.num 3), .expr (.num 4)],
    dec := some (.num 5) }

private def ordered : List (Option Nat) :=
  [some 1, some 2, some 3, some 4, some 5, some 6]

#guard (direct (.whileLoop annotation (.num 6) [])).map numeral = ordered
/-- While annotations precede the condition in legacy order. -/
theorem while_order : (direct (.whileLoop annotation (.num 6) [])).map numeral = ordered := by decide
#guard (direct (.doWhile annotation [] (.num 6))).map numeral = ordered
/-- Do-while annotations precede the condition in legacy order. -/
theorem doWhile_order : (direct (.doWhile annotation [] (.num 6))).map numeral = ordered := by decide
#guard (direct (.loop annotation (.num 6) [])).map numeral = ordered
/-- Lowered-loop annotations precede the condition in legacy order. -/
theorem loop_order : (direct (.loop annotation (.num 6) [])).map numeral = ordered := by decide
#guard (direct (.forLoop annotation [] (some (.num 6)) [] [])).map numeral = ordered
/-- For-loop annotations precede its present condition in legacy order. -/
theorem for_order : (direct (.forLoop annotation [] (some (.num 6)) [] [])).map numeral = ordered := by decide
#guard (direct (.forLoop annotation [] none [] [])).map numeral = ordered.take 5
/-- A for-loop with no condition adds no condition root. -/
theorem for_absent_condition : (direct (.forLoop annotation [] none [] [])).map numeral = ordered.take 5 := by decide
#guard (rootAt (.whileLoop annotation (.num 6) []) (.legacy 4) >>= numeral) = some 5
/-- The decreases expression follows all invariant clause expressions. -/
theorem decreases_index : (rootAt (.whileLoop annotation (.num 6) []) (.legacy 4) >>= numeral) = some 5 := by decide
#guard (rootAt (.whileLoop annotation (.num 6) []) (.legacy 5) >>= numeral) = some 6
/-- The loop condition follows the decreases expression. -/
theorem condition_index : (rootAt (.whileLoop annotation (.num 6) []) (.legacy 5) >>= numeral) = some 6 := by decide

/-- Loop annotation order is invariant clauses, quantified clause expressions,
decreases expression, then the condition. -/
example : direct (.whileLoop annotation (.num 6) []) =
    [.num 1, .num 2, .num 3, .num 4, .num 5, .num 6] := rfl

/-- The general coverage API enumerates the concrete allocation-length operand
under the otherwise omitted typed-send destination. -/
example : ∃ root ∈ roots typedSend, ∃ e, rootAt typedSend root = some e ∧
    ∃ p ∈ paths e, lookup e p = some (.num 3) := by
  apply (direct_occurrence_coverage typedSend (.num 3)).mp
  refine ⟨destination, ?_, ?_⟩
  · simp [direct, typedSend]
  · exact (occurs_iff_lookup (.num 3) destination).mpr ⟨[0, 0, 1], rfl⟩

/-- The supplementary classifier recovers the actual typed-send constructor. -/
example : ∃ t r a full, typedSend = .send (some t) destination r a full :=
  (supplementary_eq_some_iff typedSend destination).mp rfl

/-- Legacy compatibility transfers refusal at a missing typed-send root. -/
example (e : RawExpr) : rootAt typedSend (.legacy 2) ≠ some e := by
  intro h
  have h := (legacy_lookup_iff typedSend 2 e).mp h
  cases h

/-- A retained allocation prefix composes with any suffix inside its length. -/
example (p : List Nat) :
    lookup destination ([0, 0] ++ p) =
      lookup (.binop .add (.num 2) (.num 3)) p := by
  rw [lookup_append]
  rfl

end Solidity.Examples.Lowering.Total.FullDomainExpressionRoots
