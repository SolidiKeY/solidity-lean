import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-! Kernel-checked retained-owner controls. These are accessor facts, not
execution agreement, Source association, or full decoder coverage. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.MetadataOwners

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.Metadata

private def m : ModApp :=
  { name := "m", params := [], args := [.num 7, .num 7], body := [.hole], widths := [("x", 8)] }

private def d : FunDecl :=
  { params := [], body := [], mods := [m, m], widths := [("x", 8)] }

private def c : Contract :=
  { vars := [], funs := [("same", d), ("same", d)], ctor := some d,
    errors := [("same", d)], widths := [("x", 8)], structs := [("S", "S")],
    inits := [("x", .num 7), ("x", .num 7)] }

private def r : Request :=
  ⟨c, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
    { funs := [("same", d)], selfValue := .num 7,
      recs := [⟨"same", [], [], 0, ⟨c, [], default⟩⟩,
               ⟨"same", [], [], 0, ⟨c, [], default⟩⟩] }, ⟨([], 0), {}⟩⟩,
    some ⟨d, [], false, false, [], [("same", d)], 0⟩⟩

-- Root and both recorded positions retain the same contract with distinct owners.
example : (.root, c) ∈ contracts r ∧ (.recorded 0, c) ∈ contracts r ∧
    (.recorded 1, c) ∈ contracts r := by
  simp only [mem_contracts_iff]; exact ⟨rfl, rfl, rfl⟩

-- All declaration families, including repeated function entries.
example : (.function .root 0, d) ∈ declarations r ∧
    (.function .root 1, d) ∈ declarations r ∧
    (.ctor (.recorded 0), d) ∈ declarations r ∧
    (.error (.recorded 1) 0, d) ∈ declarations r ∧
    (.callerScope 0, d) ∈ declarations r ∧
    (.entered, d) ∈ declarations r ∧ (.calleeScope 0, d) ∈ declarations r := by
  simp only [mem_declarations_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Contract, declaration, modifier and struct-table width containers.
example : (.contract .root, [("x", 8)]) ∈ widthTables r ∧
    (.declaration .entered, [("x", 8)]) ∈ widthTables r ∧
    (.modifier (.callerScope 0) 1, [("x", 8)]) ∈ widthTables r ∧
    (.structFields (.recorded 1) 0, Semantics.structWidths "S") ∈ widthTables r := by
  simp only [mem_widthTables_iff]; exact ⟨rfl, rfl, rfl, rfl⟩

-- Empty declaration bodies and repeated modifier bodies are retained.
example : (.declaration .entered, []) ∈ bodies r ∧
    (.modifier .entered 0, [.hole]) ∈ bodies r ∧
    (.modifier .entered 1, [.hole]) ∈ bodies r := by
  simp only [mem_bodies_iff]; exact ⟨rfl, rfl, rfl⟩

-- Equal expressions in distinct containers and argument positions are not merged.
example : (.selfValue, .num 7) ∈ expressions r ∧
    (.initializer .root 0, .num 7) ∈ expressions r ∧
    (.initializer .root 1, .num 7) ∈ expressions r ∧
    (.modifierArgument .entered 0 0, .num 7) ∈ expressions r ∧
    (.modifierArgument .entered 0 1, .num 7) ∈ expressions r := by
  simp only [mem_expressions_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Missing parents and invalid indices cannot create enumerated values.
example (v : Contract) : (.recorded 2, v) ∉ contracts r := by
  simp [contract, r]

example (v : FunDecl) : (.function .root 2, v) ∉ declarations r ∧
    (.error .root 1, v) ∉ declarations r ∧ (.callerScope 1, v) ∉ declarations r ∧
    (.calleeScope 1, v) ∉ declarations r := by
  simp [declaration, contract, r, c]

example (v : FunDecl) : (.entered, v) ∉ declarations { r with callee := none } ∧
    (.calleeScope 0, v) ∉ declarations { r with callee := none } ∧
    (.ctor .root, v) ∉ declarations { r with contract.ctor := none } := by
  simp [declaration, contract]

example (v : List (String × Nat)) : (.structFields .root 1, v) ∉ widthTables r ∧
    (.modifier .entered 2, v) ∉ widthTables r := by
  simp [widths, modifier, declaration, contract, r, c, d]

example (v : List RawStmt) : (.modifier .entered 2, v) ∉ bodies r := by
  simp [body, modifier, declaration, r, d]

example (v : RawExpr) : (.initializer .root 2, v) ∉ expressions r ∧
    (.modifierArgument .entered 0 2, v) ∉ expressions r ∧
    (.modifierArgument .entered 2 0, v) ∉ expressions r := by
  simp [expression, modifier, declaration, contract, r, c, d, m]

end Solidity.Examples.Lowering.Total.FullDomain.MetadataOwners
