import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-! Kernel-checked controls for retained type positions, not semantic decoding. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.TypeCarriers
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.TypeCarriers
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

/-- A numeral such as `0` contributes only its root path. -/
private theorem paths_num (n : Nat) : paths (.num n) = [[]] := by
  rw [paths]; rfl

/-- A name such as `x` contributes only its root path. -/
private theorem paths_name (s : String) : paths (.name s) = [[]] := by
  rw [paths]; rfl

/-- In `new T[](n)`, length-operand paths retain index zero. -/
private theorem paths_newArr (t : RawTy) (n : RawExpr) :
    paths (.newArr t n) = [] :: (paths n).map (0 :: ·) := by
  rw [paths]
  simp only [RawExpr.parts, List.zipIdx_cons, Nat.reduceAdd, List.zipIdx_nil,
    List.attach_cons, List.attach_nil, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- In `f(a, b)`, operand paths retain their separate indices. -/
private theorem paths_pair (a b : RawExpr) :
    paths (.call "f" [a, b]) =
      [] :: ((paths a).map (0 :: ·) ++ (paths b).map (1 :: ·)) := by
  rw [paths]
  simp only [RawExpr.parts, List.zipIdx_cons, Nat.reduceAdd, List.zipIdx_nil,
    List.attach_cons, List.attach_nil, List.map_nil, List.map_cons,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The five unconditional declaration families retain their exact types. -/
example (t : RawTy) :
    entries (.decl t "x" none) = [(.value, t)] ∧
    entries (.declStorage t "x" none) = [(.storage, t)] ∧
    entries (.declMemory t "x" none) = [(.memory, t)] ∧
    entries (.declStoragePush t "x" (.name "a")) = [(.storagePush, t)] ∧
    entries (.declPush t "x" (.name "a")) = [(.valuePush, t)] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_name]
  repeat' constructor

/-- Optional send types succeed only when present. -/
example (t : RawTy) :
    entries (.send (some t) (.name "x") (.name "r") (.num 1) false) = [(.send, t)] ∧
    entries (.send none (.name "x") (.name "r") (.num 1) false) = [] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_num, paths_name]
  repeat' constructor

/-- Equal tuple types remain at separate slots across a hole. -/
example (t : RawTy) :
    entries (.tupleDecl [some (t, "x"), none, some (t, "y")] (.name "rhs")) =
      [(.tuple 0, t), (.tuple 2, t)] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_name]
  repeat' constructor

/-- Repeated try-return types remain distinct positional entries. -/
example (t : RawTy) :
    entries (.tryCall (.name "r") "f" [] [(t, "x"), (t, "y")] [] [] none [] []) =
      [(.tryReturn 0, t), (.tryReturn 1, t)] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_name]
  repeat' constructor

/-- Empty tuple and try-return lists contribute no declarations. -/
example : entries (.tupleDecl [] (.num 0)) = [] ∧
    entries (.tryCall (.name "r") "f" [] [] [] [] none [] []) = [] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_num, paths_name]
  repeat' constructor

/-- Nested allocations include the root and its allocation-valued length. -/
example (t u : RawTy) :
    entries (.eval [.newArr t (.newArr u (.num 2))]) =
      [(.newArray 0 [], t), (.newArray 0 [0], u)] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_num, paths_newArr]
  repeat' constructor

/-- Equal roots and equal operands keep different occurrence coordinates. -/
example (t : RawTy) :
    entries (.eval [.call "f" [.newArr t (.num 2), .newArr t (.num 2)],
      .call "f" [.newArr t (.num 2), .newArr t (.num 2)]]) =
      [(.newArray 0 [0], t), (.newArray 0 [1], t),
       (.newArray 1 [0], t), (.newArray 1 [1], t)] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_num, paths_newArr, paths_pair]
  repeat' constructor

/-- Typed-send destinations stay outside the legacy allocation domain. -/
example (t u : RawTy) :
    entries (.send (some t) (.newArr u (.num 2)) (.num 0) (.num 1) false) =
      [(.send, t)] ∧
    entries (.send none (.newArr u (.num 2)) (.num 0) (.num 1) false) =
      [(.newArray 0 [], u)] := by
  simp only [entries, candidates, tupleSlots, returnSlots, RawStmt.exprs,
    List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, paths_num, paths_newArr]
  repeat' constructor

/-- Holes, out-of-bounds slots, roots and operands, and nonallocations fail. -/
example (t : RawTy) :
    declaredType (.tuple 1) (.tupleDecl [some (t, "x"), none] (.num 0)) = none ∧
    declaredType (.tuple 2) (.tupleDecl [some (t, "x"), none] (.num 0)) = none ∧
    declaredType (.tryReturn 1) (.tryCall (.num 0) "f" [] [(t, "x")] [] [] none [] []) = none ∧
    declaredType (.newArray 1 []) (.eval [.newArr t (.num 2)]) = none ∧
    declaredType (.newArray 0 [1]) (.eval [.newArr t (.num 2)]) = none ∧
    declaredType (.newArray 0 [0]) (.eval [.newArr t (.num 2)]) = none ∧
    declaredType .value .hole = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The theorem also rules out entries for every failed lookup. -/
example (s : RawStmt) (c : TypeCarrier) (t : RawTy)
    (h : declaredType c s = none) : (c, t) ∉ entries s := by
  intro hm
  have hs := (mem_entries_iff s c t).mp hm
  rw [h] at hs
  cases hs

end Solidity.Examples.Lowering.Total.FullDomain.TypeCarriers
