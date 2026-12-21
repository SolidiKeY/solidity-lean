import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Actual scalar array reads retain first-match widths and exact capture metadata. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarIndex
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[]", 8), ("[]", 16), ("unused", 7)]
private def ec : ECtx := [("se7", .mem (.array .uint) rows)]
private def es : ECtx := [("se7", .alias (.array .uint) rows)]
private def e : RawExpr := .index (.name "se7") (.num 0)
private def u8 : STy := .int ⟨false, 8, by decide⟩
/-- `uint8 se1 = se7[0]` reads `uint8[] storage se7`, preserving the first width over a later conflict. -/
theorem storage_capture : captureExpr C e { funs := [] } (es, 1) {} =
    .ok ((([.of es.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.read (.index (.arr .dyn) (.alias .here) (.simple (.lit 0 (by decide)))))))], .name "se1"),
      ([("se1", .val .uint 8 (scalarShape C es e)),
        ("se7", .alias (.array .uint) rows)], 2)), {}) := by
  unfold e es
  rw [capture_alias_scalar_index_zero_eq]
  rfl
/-- `uint8 se1 = se7[0]` reads `uint8[] memory se7` and allocates an eight-bit local. -/
theorem memory_capture : captureExpr C e { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.readMem (.index .dyn (.var .here rfl) (.simple (.lit 0 (by decide)))))))], .name "se1"),
      ([("se1", .val .uint 8 (scalarShape C ec e)),
        ("se7", .mem (.array .uint) rows)], 2)), {}) := by
  unfold e ec
  rw [capture_mem_scalar_index_zero_eq]
  rfl
#guard scalarShape C es e == []
#guard scalarShape C ec e == []
/-- The `uint8` element of `uint8[] se7` has its actual eight-bit elaboration. -/
private theorem leaf (loc : DataLoc) : ErasedWitness C S loc (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))
/-- `uint8 se1 = se7[0]` retains the separately supplied memory or calldata array interpretation. -/
theorem memory_context (loc : DataLoc) (hl : loc = .memory ∨ loc = .calldata) :
    RetainedContext [("se1", .val .uint 8 (scalarShape C ec e)),
      ("se7", .mem (.array .uint) rows)]
      [("se1", u8), ("se7", .array loc u8 none)] :=
  capture_scalar_array_context C S [] true "se7" loc hl (leaf loc) rows []
    (by decide) .nil memory_capture
/-- `uint8 se1 = se7[0]` composes actual storage capture with unchanged Source declaration inference. -/
theorem declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("se7", .array .storage u8 none)]
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
    some ⟨[("se1", u8), ("se7", .array .storage u8 none)], d⟩ := by
  have h := (capture_scalar_array_declaration C S [] false "se7" .storage rfl
    (leaf .storage) rows [] (by decide) .nil storage_capture).2.2
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
  · cases bad
  · cases bad
  · exact ⟨d, inferred⟩
/-- `uint8 se1 = se7[0]` composes actual memory capture with Source initializer inference. -/
theorem memory_declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("se7", .array .memory u8 none)]
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
    some ⟨[("se1", u8), ("se7", .array .memory u8 none)], d⟩ := by
  have h := (capture_scalar_array_declaration C S [] true "se7" .memory (.inl rfl)
    (leaf .memory) rows [] (by decide) .nil memory_capture).2.2
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
  · cases bad
  · cases bad
  · exact ⟨d, inferred⟩
/-- `uint8 se1 = se7[0]` refuses an existing state variable named `se1`. -/
theorem collision : captureExpr ({ vars := [("se1", .prim .uint)] } : Contract) e
    { funs := [] } (es, 1) {} = .error "se1 is already declared, or names a state variable" := by
  unfold e es
  rw [capture_alias_scalar_index_zero_eq]
  rfl
private def oddRows : List (String × Nat) :=
  [("[]", 8), ("[]", 16), ("[]#address", 7), ("[]#address", 20), ("[]#function(", 0), ("unused", 9)]
private def oddCtx : ECtx := [("se7", .alias (.array .uint) oddRows)]
/-- `se7[0]` still captures conflicting address and malformed function metadata, without asserting Source agreement. -/
theorem conflicting_capture : ∃ out, captureExpr C e { funs := [] } (oddCtx, 1) {} =
    .ok ((out, ([("se1", .val .uint 8 (scalarShape C oddCtx e)),
      ("se7", .alias (.array .uint) oddRows)], 2)), {}) := by
  unfold e oddCtx
  rw [capture_alias_scalar_index_zero_eq]
  exact ⟨_, rfl⟩
#guard Semantics.lookupBy "#address" (scalarShape C oddCtx e) == some 7
#guard fnRow? (scalarShape C oddCtx e) "" == some "function("
#guard fnParts? "function(" == none
/-- `bool se1 = se7[0]` uses the full-width default when its `bool[]` table has no width row. -/
theorem boolean_width : widthIn C [("se7", .mem (.array .bool) [])] e = 256 :=
  mem_scalar_index_zero_width C "se7" .bool [] []
private def bytesCtx : ECtx := [("se7", .mem (.array .uint) [("[]", 32), ("[]#bytes", 4)])]
/-- `bytes4 se1 = se7[0]` retains its byte marker in the actual capture computation. -/
theorem bytes_capture : ∃ out, captureExpr C e { funs := [] } (bytesCtx, 1) {} =
    .ok ((out, ([("se1", .val .uint 32 (scalarShape C bytesCtx e)),
      ("se7", .mem (.array .uint) [("[]", 32), ("[]#bytes", 4)])], 2)), {}) := by
  unfold e bytesCtx
  rw [capture_mem_scalar_index_zero_eq]
  exact ⟨_, rfl⟩
#guard Semantics.lookupBy "#bytes" (scalarShape C bytesCtx e) == some 4
-- `se7[i]` at a non-literal index, in storage and memory: a fresh `se1` with the first element
-- width 8 (`capture_scalar_index_context`).
#guard match ((captureExpr C (.index (.name "se7") (.name "i"))).runFrom { funs := [] }
    (es ++ [("i", .val .uint 256 [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
#guard match ((captureExpr C (.index (.name "se7") (.name "i"))).runFrom { funs := [] }
    (ec ++ [("i", .val .uint 256 [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
-- `se7[i]` on `uint8[3] se7`, in storage and memory: a fresh `se1` with width 8
-- (`capture_fixed_scalar_index_context`); `se7[3]` is past the length and fails.
#guard match ((captureExpr C (.index (.name "se7") (.name "i"))).runFrom { funs := [] }
    ([("se7", .alias (.fixed .uint 3) rows), ("i", .val .uint 256 [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
#guard match ((captureExpr C (.index (.name "se7") (.name "i"))).runFrom { funs := [] }
    ([("se7", .mem (.fixed .uint 3) rows), ("i", .val .uint 256 [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
#guard match ((captureExpr C (.index (.name "se7") (.num 3))).runFrom { funs := [] }
    ([("se7", .alias (.fixed .uint 3) rows)], 1)) with
  | .error _ => true
  | _ => false
-- `Packed storage p`, `p.a` (a `uint8` member), in storage and memory: a fresh `se1` at the
-- member's `structWidths` width 8 (`capture_struct_scalar_member_context`).
#guard match ((captureExpr C (.field (.name "p") "a")).runFrom { funs := [] }
    ([("p", .alias (.struct "Packed") [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
#guard match ((captureExpr C (.field (.name "p") "a")).runFrom { funs := [] }
    ([("p", .mem (.struct "Packed") [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
-- `p.b` (an `int16` member) has width 16 (`struct_scalar_member_width`).
#guard widthIn C [("p", .alias (.struct "Packed") [])] (.field (.name "p") "b") == 16
-- The pair `(se7[i], true)` prepared with the identity callback: `[se1, true]`, with `se1` at
-- width 8 (`hoist_scalar_index_pair_context`).
#guard match ((hoistArgsWith C (fun e => pure ([], e))
    [.index (.name "se7") (.name "i"), .bool true]).runFrom { funs := [] }
    (es ++ [("i", .val .uint 256 [])], 1)) with
  | .ok ((_, [.name "se1", .bool true]), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
-- The pair `(i, true)`: a name first and no effect or checked narrow operation after it passes
-- through unchanged
-- (`hoist_name_pair_eq`).
#guard match ((hoistArgsWith C (fun e => pure ([], e))
    [.name "i", .bool true]).runFrom { funs := [] } ([("i", .val .uint 256 [])], 1)) with
  | .ok (([], [.name "i", .bool true]), [("i", .val .uint 256 [])], 1) => true
  | _ => false
-- The pair `(se7[i], true)` over `uint8[3] se7`: `[se1, true]`, with `se1` at width 8
-- (`hoist_fixed_scalar_index_pair_context`).
#guard match ((hoistArgsWith C (fun e => pure ([], e))
    [.index (.name "se7") (.name "i"), .bool true]).runFrom { funs := [] }
    ([("se7", .alias (.fixed .uint 3) rows), ("i", .val .uint 256 [])], 1)) with
  | .ok ((_, [.name "se1", .bool true]), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
/-- A contract with a state `uint16[] v`. -/
private def CV : Contract := { vars := [("v", .ref (.array (.prim .uint)))], widths := [("v[]", 16)] }
-- `v[i]` on the state array: a fresh `se1` at the contract's width 16
-- (`capture_state_scalar_index_context`).
#guard match ((captureExpr CV (.index (.name "v") (.name "i"))).runFrom { funs := [] }
    ([("i", .val .uint 256 [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 16 _) :: _, 2) => true
  | _ => false
/-- A contract with a state `Packed pk`. -/
private def CP : Contract := { vars := [("pk", .ref (.struct "Packed"))] }
-- `pk.a` on the state struct: a fresh `se1` at the member's `structWidths` width 8
-- (`capture_state_scalar_member_context`).
#guard match ((captureExpr CP (.field (.name "pk") "a")).runFrom { funs := [] } ([], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
-- `m[i]` on a local `mapping(uint => uint8) storage m`: a fresh `se1` at width 8
-- (`capture_mapping_scalar_index_context`).
#guard match ((captureExpr C (.index (.name "m") (.name "i"))).runFrom { funs := [] }
    ([("m", .alias (.mapping .uint (.prim .uint)) [("[]", 8)]), ("i", .val .uint 256 [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
-- `m[i]` on a local `mapping(string => uint8) storage m` (key erased to its hash): a fresh
-- `se1` at width 8 (`capture_hashed_mapping_scalar_index_context`).
#guard match ((captureExpr C (.index (.name "m") (.name "i"))).runFrom { funs := [] }
    ([("m", .alias (.mapping .uint (.prim .uint)) [("{}#hash", 1), ("[]", 8)]),
      ("i", .val .uint 256 [])], 1)) with
  | .ok ((_, .name "se1"), ("se1", .val .uint 8 _) :: _, 2) => true
  | _ => false
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ScalarIndex
