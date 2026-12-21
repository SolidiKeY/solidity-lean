import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand

/-! Kernel controls for positional selection. These do not assert Source
identity, successful-production completeness or execution correspondence. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.MetadataOwnerLaws

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.Metadata

private def m : ModApp :=
  { name := "same", params := [], args := [.num 7, .num 7], body := [], widths := [] }
private def d : FunDecl :=
  { params := [], body := [], mods := [m, m], widths := [] }
private def c : Contract :=
  { vars := [], funs := [("same", d), ("same", d)], ctor := some d,
    errors := [("same", d)], widths := [], structs := [("same", "S"), ("same", "S")],
    inits := [("same", .num 7), ("same", .num 7)] }
private def r : Request :=
  ⟨c, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
    { funs := [("same", d), ("same", d)], selfValue := .num 7,
      recs := [⟨"same", [], [], 0, ⟨c, [], default⟩⟩] }, ⟨([], 0), {}⟩⟩,
    some ⟨d, [], false, false, [], [("same", d), ("same", d)], 0⟩⟩

-- Identical payloads occupy different enumeration positions with distinct keys.
example : (contracts r)[0]? = some (.root, c) ∧
    (contracts r)[1]? = some (.recorded 0, c) := ⟨rfl, rfl⟩
example : (declarations r)[0]? = some (.function .root 0, d) ∧
    (declarations r)[1]? = some (.function .root 1, d) ∧
    (declarations r)[2]? = some (.ctor .root, d) ∧
    (declarations r)[3]? = some (.error .root 0, d) := ⟨rfl, rfl, rfl, rfl⟩
example : (declarations r)[8]? = some (.callerScope 0, d) ∧
    (declarations r)[10]? = some (.entered, d) ∧
    (declarations r)[11]? = some (.calleeScope 0, d) := ⟨rfl, rfl, rfl⟩
example : (modifiers r)[0]? = some ((.function .root 0, 0), m) ∧
    (modifiers r)[1]? = some ((.function .root 0, 1), m) := ⟨rfl, rfl⟩
example : (expressions r)[0]? = some (.selfValue, .num 7) ∧
    (expressions r)[1]? = some (.initializer .root 0, .num 7) ∧
    (expressions r)[2]? = some (.initializer .root 1, .num 7) ∧
    (expressions r)[5]? = some (.modifierArgument (.function .root 0) 0 0, .num 7) ∧
    (expressions r)[6]? = some (.modifierArgument (.function .root 0) 0 1, .num 7) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Repeated struct aliases and empty values preserve their separate containers.
example : (widthTables r)[1]? = some (.structFields .root 0, Semantics.structWidths "S") ∧
    (widthTables r)[2]? = some (.structFields .root 1, Semantics.structWidths "S") := ⟨rfl, rfl⟩
example : (widthTables r)[0]? = some (.contract .root, []) ∧
    (widthTables r)[3]? = some (.contract (.recorded 0), []) ∧
    (widthTables r)[6]? = some (.declaration (.function .root 0), []) ∧
    (widthTables r)[19]? = some (.modifier (.function .root 0) 0, []) := ⟨rfl, rfl, rfl, rfl⟩
example : (bodies r)[0]? = some (.declaration (.function .root 0), []) ∧
    (bodies r)[13]? = some (.modifier (.function .root 0) 0, []) := ⟨rfl, rfl⟩

-- Selection laws, including exact values and uniqueness among all payloads.
example : ∃ i : Nat, (contracts r)[i]? = some (.recorded 0, c) ∧
    ∀ (j : Nat) w, (contracts r)[j]? = some (.recorded 0, w) → j = i ∧ w = c :=
  (contracts_selection_iff r _ _).mp rfl
example : ∃ i : Nat, (declarations r)[i]? = some (.ctor .root, d) ∧
    ∀ (j : Nat) w, (declarations r)[j]? = some (.ctor .root, w) → j = i ∧ w = d :=
  (declarations_selection_iff r _ _).mp rfl
example : ∃ i : Nat, (modifiers r)[i]? = some ((.entered, 1), m) ∧
    ∀ (j : Nat) w, (modifiers r)[j]? = some ((.entered, 1), w) → j = i ∧ w = m :=
  (modifiers_selection_iff r _ _).mp rfl
example : ∃ i : Nat, (widthTables r)[i]? = some (.contract .root, []) ∧
    ∀ (j : Nat) w, (widthTables r)[j]? = some (.contract .root, w) → j = i ∧ w = [] :=
  (widthTables_selection_iff r _ _).mp rfl
example : ∃ i : Nat, (bodies r)[i]? = some (.modifier .entered 1, []) ∧
    ∀ (j : Nat) w, (bodies r)[j]? = some (.modifier .entered 1, w) → j = i ∧ w = [] :=
  (bodies_selection_iff r _ _).mp rfl
example : ∃ i : Nat, (expressions r)[i]? = some (.modifierArgument .entered 1 1, .num 7) ∧
    ∀ (j : Nat) w, (expressions r)[j]? = some (.modifierArgument .entered 1 1, w) →
      j = i ∧ w = .num 7 := (expressions_selection_iff r _ _).mp rfl

-- Absent optional parents and out-of-range positions have no selection at all.
example (i : Nat) (v : FunDecl) :
    (declarations { r with contract.ctor := none })[i]? ≠ some (.ctor .root, v) := by
  intro h
  have := mem_declarations_iff _ _ _ |>.mp (List.mem_iff_getElem?.mpr ⟨i, h⟩)
  simp [declaration, contract] at this
example (i : Nat) (v : FunDecl) :
    (declarations { r with callee := none })[i]? ≠ some (.entered, v) := by
  intro h
  have := mem_declarations_iff _ _ _ |>.mp (List.mem_iff_getElem?.mpr ⟨i, h⟩)
  simp [declaration] at this
example (i : Nat) (v : RawExpr) :
    (expressions r)[i]? ≠ some (.modifierArgument .entered 1 2, v) := by
  intro h
  have := mem_expressions_iff _ _ _ |>.mp (List.mem_iff_getElem?.mpr ⟨i, h⟩)
  simp [expression, modifier, declaration, r, d, m] at this
example (i : Nat) (v : Contract) : (contracts r)[i]? ≠ some (.recorded 1, v) := by
  intro h
  have := mem_contracts_iff _ _ _ |>.mp (List.mem_iff_getElem?.mpr ⟨i, h⟩)
  simp [contract, r] at this

end Solidity.Examples.Lowering.Total.FullDomain.MetadataOwnerLaws
