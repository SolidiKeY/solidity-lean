import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Kernel-checked elaboration and Source typing controls. These are not runtime bounds-safety or external EVM equivalence claims. -/
namespace Solidity.Examples.Lowering.Total.CaptureFixedArray
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[]", 8), ("[]", 16), ("unused", 7)]
private def ec : ECtx := [("se7", .mem (.fixed .uint 2) rows)]
private def es : ECtx := [("se7", .alias (.fixed .uint 2) rows)]
private def e : RawExpr := .index (.name "se7") (.num 0)
private def u8 : STy := .int ⟨false, 8, by decide⟩
/-- `uint8 se1 = se7[0]` reads `uint8[2] storage se7`, preserving the first width over a later conflict. -/
theorem storage_capture : captureExpr C e { funs := [] } (es, 1) {} =
    .ok ((([.of es.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.read (.index (.arr .fixed) (.alias .here) (.simple (.lit 0 (by decide)))))))], .name "se1"),
      ([("se1", .val .uint 8 (scalarShape C es e)),
        ("se7", .alias (.fixed .uint 2) rows)], 2)), {}) := by
  unfold e es
  rw [capture_alias_fixed_scalar_index_zero_eq _ "se7" .uint 2 (by decide)]
  rfl
/-- `uint8 se1 = se7[0]` reads `uint8[2] memory se7` and allocates an eight-bit local. -/
theorem memory_capture : captureExpr C e { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declLocal .uint (.fresh "se" 1)
      (some (.readMem (.index .fixed (.var .here rfl) (.simple (.lit 0 (by decide)))))))], .name "se1"),
      ([("se1", .val .uint 8 (scalarShape C ec e)),
        ("se7", .mem (.fixed .uint 2) rows)], 2)), {}) := by
  unfold e ec
  rw [capture_mem_fixed_scalar_index_zero_eq _ "se7" .uint 2 (by decide)]
  rfl
private theorem empty_shape (memory : Bool) :
    scalarShape C [("se7", if memory then .mem (.fixed .uint 2) rows else
      .alias (.fixed .uint 2) rows)] e = [] := by
  unfold e
  rw [scalarShape_fixed_index C memory "se7" .uint 2 rows []]
  rw [scalarShape_array_index C memory "se7" .uint rows [] 8]
  have prefix_eq (s t : String) : s.startsWith t = decide (s.data.take t.length = t.data) := by
    cases s
    exact Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit _ _
  have selected : shapeUnder rows "[]" = [] := by
    simp only [rows, shapeUnder, List.filterMap_cons, List.filterMap_nil, prefix_eq]
    decide +kernel
  rw [selected]
  simp only [scalarShape, widthPath?, localShape, rawFnTyOfExpr?_name,
    fnTyOfExpr_name, fnTyOf?, localFn?, bytesOf?_name, localBytes?, markOf?,
    localMark?, Semantics.lookupBy, ↓reduceIte, LocalTy.shape]
  rfl

theorem storage_shape : scalarShape C es e = [] := empty_shape false
theorem memory_shape : scalarShape C ec e = [] := empty_shape true
/-- The `uint8` element of `uint8[2] se7` has its actual eight-bit elaboration. -/
private theorem leaf (loc : DataLoc) : ErasedWitness C S loc (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))
/-- `uint8 se1 = se7[0]` retains the separately supplied memory or calldata array interpretation. -/
theorem memory_context (loc : DataLoc) (hl : loc = .memory ∨ loc = .calldata) :
    RetainedContext [("se1", .val .uint 8 (scalarShape C ec e)),
      ("se7", .mem (.fixed .uint 2) rows)]
      [("se1", u8), ("se7", .array loc u8 (some 2))] :=
  capture_fixed_scalar_context C S [] true "se7" 2 (by decide) loc hl (leaf loc) rows []
    (by decide) .nil memory_capture
/-- `uint8 se1 = se7[0]` composes actual storage capture with unchanged Source declaration inference. -/
theorem declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("se7", .array .storage u8 (some 2))]
    (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
    some ⟨[("se1", u8), ("se7", .array .storage u8 (some 2))], d⟩ := by
  have h := (capture_fixed_scalar_declaration C S [] false "se7" 2 (by decide) .storage rfl
    (leaf .storage) rows [] (by decide) .nil storage_capture).2.2.2
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
  · cases bad
  · cases bad
  · exact ⟨d, inferred⟩
/-- The primitive success theorem types the actual memory capture under memory or calldata Source input. -/
theorem memory_declaration (loc : DataLoc) (hl : loc = .memory ∨ loc = .calldata) :
    ∃ d, StmtD.inferSimple S (k := .body)
      [("se7", .array loc u8 (some 2))]
      (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
        (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
      some ⟨[("se1", u8), ("se7", .array loc u8 (some 2))], d⟩ :=
  (capture_fixed_primitive_declaration C S [] true "se7" 2 (by decide) loc hl
    (.integer ⟨false, 8, by decide⟩) (leaf loc) rows [] (by decide) .nil memory_capture).2
/-- `uint8 se1 = se7[0]` refuses an existing state variable named `se1`. -/
theorem collision : captureExpr ({ vars := [("se1", .prim .uint)] } : Contract) e
    { funs := [] } (es, 1) {} = .error "se1 is already declared, or names a state variable" := by
  unfold e es
  rw [capture_alias_fixed_scalar_index_zero_eq _ "se7" .uint 2 (by decide)]
  rfl

/-- A real occupied generated name is rejected on the memory route too. -/
theorem memory_collision : captureExpr C e { funs := [] }
    (("se7", .mem (.fixed .uint 2) rows) :: [("se1", .val .bool 256 [])], 1) {} =
    .error "se1 is already declared, or names a state variable" := by
  unfold e
  rw [capture_mem_fixed_scalar_index_zero_eq C "se7" .uint 2 (by decide)]
  rfl

/-- The integrated indexed-reference export rejects this actual storage base before capture. -/
theorem storage_zero_synthesis :
    synth C (ECtx.toNCtx (("se7", .alias (.fixed .uint 0) rows) ::
      [("se1", .val .bool 256 [])])) e =
      .error "index 0 out of bounds of a length-0 array" :=
  Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceIndex.storage_bounds
    C _ (.name "se7") .uint 0 0 (.alias .here)
    (synth_alias_cons C "se7" (.fixed .uint 0) rows _) (Nat.le_refl 0)

/-- The same integrated bounds export applies to a Boolean memory base with an occupied fresh name. -/
theorem memory_zero_synthesis :
    synth C (ECtx.toNCtx (("se7", .mem (.fixed .bool 0) []) ::
      [("se1", .val .bool 256 [])])) e =
      .error "index 0 out of bounds of a length-0 array" :=
  Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceIndex.memory_bounds
    C _ (.name "se7") .bool 0 0 (.var .here rfl)
    (synth_mem_cons C "se7" (.fixed .bool 0) [] _ rfl) (Nat.le_refl 0)

/-- Bounds refusal precedes the genuine fresh-name collision on a zero-length storage input. -/
theorem storage_zero_before_collision : captureExpr C e { funs := [] }
    (("se7", .alias (.fixed .uint 0) rows) :: [("se1", .val .bool 256 [])], 1) {} =
    .error "index 0 out of bounds of a length-0 array" :=
  capture_alias_fixed_zero_refused C "se7" .uint rows _ _ 1 {}

/-- The memory route preserves the same bounds-before-allocation order. -/
theorem memory_zero_before_collision : captureExpr C e { funs := [] }
    (("se7", .mem (.fixed .bool 0) []) :: [("se1", .val .bool 256 [])], 1) {} =
    .error "index 0 out of bounds of a length-0 array" :=
  capture_mem_fixed_zero_refused C "se7" .bool [] _ _ 1 {} rfl

/-- Source independently refuses literal zero for a zero-length fixed array. -/
theorem source_zero : Typed.infer (S.at [("se7", .array .calldata u8 (some 0))])
    (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))) = none :=
  infer_fixed_head_zero_refused S [] "se7" .calldata u8

private def boolCtx : ECtx := [("se7", .mem (.fixed .bool 3) [])]
/-- Boolean indexing produces the exact scalar read and declaration, not a reference capture. -/
theorem boolean_capture : captureExpr C e { funs := [] } (boolCtx, 1) {} =
    .ok ((([.of boolCtx.toNCtx (.declLocal .bool (.fresh "se" 1)
      (some (.readMem (.index .fixed (.var .here rfl) (.simple (.lit 0 (by decide)))))))], .name "se1"),
      ([("se1", .val .bool 256 []), ("se7", .mem (.fixed .bool 3) [])], 2)), {}) := by
  unfold e boolCtx
  rw [capture_mem_fixed_scalar_index_zero_eq C "se7" .bool 3 (by decide)]
  rfl

/-- Boolean fixed-array access also types as the initialized scalar declaration in Source. -/
theorem boolean_declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("se7", .array .memory .bool (some 3))]
    (.declVar (.varDecl (.elem .bool) none "se1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
    some ⟨[("se1", .bool), ("se7", .array .memory .bool (some 3))], d⟩ := ⟨_, rfl⟩

end Solidity.Examples.Lowering.Total.CaptureFixedArray
