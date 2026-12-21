import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! `uint8[2][]` in storage and memory: actual `a[0]` runs whose element is a fixed array,
composed with the accepted Source declaration, and the row and root-width boundaries. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ReferenceElement
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[][]", 8), ("[][]", 16), ("unused", 7)]
private def es : ECtx := [("a", .alias (.array (.fixed .uint 2)) rows)]
private def em : ECtx := [("a", .mem (.array (.fixed .uint 2)) rows)]
private def e : RawExpr := .index (.name "a") (.num 0)
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def pair : Syn .typeName :=
  .array (.elem (.int false 8 (by decide))) (.some (.lit (.num (.dec 2 0 0))))
private theorem leaf (loc : DataLoc) : ErasedWitness C S loc (.fixed (.named "uint8") 2)
    (.fixed .uint 2) [("[]", 8)] pair (.array loc u8 (some 2)) :=
  .fixed 2 rfl (.existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl)))
/-- `uint8[2] storage sp1 = a[0]` over `uint8[2][] storage a`: the actual run allocates `sp1`. -/
theorem storage_run : ∃ prog, captureExpr C e { funs := [] } (es, 1) {} =
    .ok (((prog, .name "sp1"),
      (("sp1", .alias (.fixed .uint 2) (shapeUnder rows "[]")) :: es, 2)), {}) := by
  unfold e es
  rw [capture_alias_index_zero_eq C "a" (.fixed .uint 2)]
  exact ⟨_, rfl⟩
/-- `uint8[2] memory mv1 = a[0]` over `uint8[2][] memory a`. -/
theorem memory_run : ∃ prog, captureExpr C e { funs := [] } (em, 1) {} =
    .ok (((prog, .name "mv1"),
      (("mv1", .mem (.fixed .uint 2) (shapeUnder rows "[]")) :: em, 2)), {}) := by
  unfold e em
  rw [capture_mem_index_zero_eq C "a" (.fixed .uint 2) rows [] _ 1 {} rfl]
  exact ⟨_, rfl⟩
/-- Source accepts `uint8[2] storage sp1 = a[0]`; the slot keeps the duplicate retained row. -/
theorem fixed_storage : Accepted S
    (("sp1", .alias (.fixed .uint 2) (shapeUnder rows "[]")) :: es)
    [("a", .array .storage (.array .storage u8 (some 2)) none)] "sp1" pair (some .storage)
    (headZero "a") (.array .storage u8 (some 2)) := by
  obtain ⟨prog, run⟩ := storage_run
  exact capture_reference_element_accepted C S [] "a" (leaf .storage) rfl rows [] (by decide)
    .nil run
/-- The same for `uint8[2][] a` in memory and in calldata. -/
theorem fixed_memory (loc : DataLoc) (hl : loc = .memory ∨ loc = .calldata) : Accepted S
    (("mv1", .mem (.fixed .uint 2) (shapeUnder rows "[]")) :: em)
    [("a", .array loc (.array loc u8 (some 2)) none)] "mv1" pair (some loc)
    (headZero "a") (.array loc u8 (some 2)) := by
  obtain ⟨prog, run⟩ := memory_run
  exact capture_mem_reference_element_accepted C S [] "a" loc hl (leaf loc) rfl rows []
    (by decide) .nil run
/-- The canonical rows of the fixed-array element have no width row at their own root. -/
theorem root_absent : Semantics.lookupBy "" [("[]", 8)] = none :=
  (leaf .storage).reference_root_absent C
/-- Input rows whose first element width differs are not aligned: the row premise is real. -/
theorem width_required : ¬ RetainedRows (.array (.fixed .uint 2))
    ([("[]", 8)].map fun (k, n) => ("[]" ++ k, n)) [("[][]", 16), ("[][]", 8)] := by decide
/-- `uint8[3] memory y = a[0]` is not a self-declaration: another length does not convert. -/
theorem length_target_refused : (STy.array .memory u8 (some 2)).implicit S.isBase S.mapFree
    (.array .memory u8 (some 3)) = false := rfl
open Lean Elab Command in
run_elab do
  for target in [``ErasedWitness.reference_root_absent, ``capture_reference_element_accepted,
      ``capture_mem_reference_element_accepted] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"
-- `a[1]` and `a[i]` (a `uint` local `i`) in storage: a fresh `sp1` alias slot with the rebased
-- rows (`capture_reference_index_context` at an index other than `0`).
#guard match ((captureExpr C (.index (.name "a") (.num 1))).runFrom { funs := [] } (es, 1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias _ rs) :: _, 2) => rs == [("[]", 8), ("[]", 16)]
  | _ => false
#guard match ((captureExpr C (.index (.name "a") (.name "i"))).runFrom { funs := [] }
    (("i", .val .uint 256 []) :: es, 1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias _ _) :: _, 2) => true
  | _ => false
-- `a[1]` in memory: a fresh `mv1` slot with the rebased rows
-- (`capture_mem_reference_index_context`).
#guard match ((captureExpr C (.index (.name "a") (.num 1))).runFrom { funs := [] } (em, 1)) with
  | .ok ((_, .name "mv1"), ("mv1", .mem _ rs) :: _, 2) => rs == [("[]", 8), ("[]", 16)]
  | _ => false
-- `mapping(uint => uint8[]) storage m`, `m[7]`: a fresh `sp1` alias slot holding the value rows
-- (`capture_mapping_index_context`); the key row under `{}` is dropped.
#guard match ((captureExpr C (.index (.name "m") (.num 7))).runFrom { funs := [] }
    ([("m", .alias (.mapping .uint (.ref (.array (.prim .uint)))) [("{}", 64), ("[][]", 8)])], 1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias _ rs) :: _, 2) => rs == [("[]", 8)]
  | _ => false
-- `Account storage a`, `a.token`: a fresh `sp1` slot of struct type `Token`
-- (`capture_struct_member_context`); in memory a fresh `mv1` (`capture_mem_struct_member_context`).
#guard match ((captureExpr C (.field (.name "a") "token")).runFrom { funs := [] }
    ([("a", .alias (.struct "Account") [])], 1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias (.struct "Token") _) :: _, 2) => true
  | _ => false
#guard match ((captureExpr C (.field (.name "a") "token")).runFrom { funs := [] }
    ([("a", .mem (.struct "Account") [])], 1)) with
  | .ok ((_, .name "mv1"), ("mv1", .mem (.struct "Token") _) :: _, 2) => true
  | _ => false
-- `uint8[][3] a`, `a[2]`: a fresh slot with the element rows (`capture_fixed_index_context`,
-- `capture_mem_fixed_index_context`); `a[3]` is past the end, and the run fails.
#guard match ((captureExpr C (.index (.name "a") (.num 2))).runFrom { funs := [] }
    ([("a", .alias (.fixed (.ref (.array (.prim .uint))) 3) [("[][]", 8)])], 1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias _ rs) :: _, 2) => rs == [("[]", 8)]
  | _ => false
#guard match ((captureExpr C (.index (.name "a") (.num 2))).runFrom { funs := [] }
    ([("a", .mem (.fixed (.ref (.array (.prim .uint))) 3) [("[][]", 8)])], 1)) with
  | .ok ((_, .name "mv1"), ("mv1", .mem _ rs) :: _, 2) => rs == [("[]", 8)]
  | _ => false
#guard match ((captureExpr C (.index (.name "a") (.num 3))).runFrom { funs := [] }
    ([("a", .alias (.fixed (.ref (.array (.prim .uint))) 3) [("[][]", 8)])], 1)) with
  | .error _ => true
  | _ => false
-- `mapping(bytes => uint8[]) storage m`, `m[7]`: the hash key row is dropped
-- (`capture_hashed_mapping_index_context`).
#guard match ((captureExpr C (.index (.name "m") (.num 7))).runFrom { funs := [] }
    ([("m", .alias (.mapping .uint (.ref (.array (.prim .uint)))) [("{}#hash", 1), ("[][]", 8)])],
      1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias _ rs) :: _, 2) => rs == [("[]", 8)]
  | _ => false
/-- A contract with a state `mapping(uint => uint8[]) m`. -/
private def CM : Contract :=
  { vars := [("m", .ref (.mapping .uint (.ref (.array (.prim .uint)))))], widths := [("m[][]", 8)] }
-- `m[7]` on the state mapping: a fresh `sp1` whose rows come from the contract's widths
-- (`capture_state_index_context`).
#guard match ((captureExpr CM (.index (.name "m") (.num 7))).runFrom { funs := [] } ([], 1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias _ rs) :: _, 2) => rs == [("[]", 8)]
  | _ => false
/-- A contract with a state `Account acct`. -/
private def CA : Contract := { vars := [("acct", .ref (.struct "Account"))] }
-- `acct.token` on the state struct: a fresh `sp1` of struct type `Token`
-- (`capture_state_member_context`).
#guard match ((captureExpr CA (.field (.name "acct") "token")).runFrom { funs := [] } ([], 1)) with
  | .ok ((_, .name "sp1"), ("sp1", .alias (.struct "Token") _) :: _, 2) => true
  | _ => false
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ReferenceElement
