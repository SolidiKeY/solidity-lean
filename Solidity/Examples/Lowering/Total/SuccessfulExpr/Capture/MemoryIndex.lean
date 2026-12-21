import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Actual nested memory-array capture, duplicate rows and Source location controls. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.MemoryIndex
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[][]", 8), ("[][]", 8), ("unused", 7)]
private def ec : ECtx := [("se7", .mem (.array (.array .uint)) rows)]
private def e : RawExpr := .index (.name "se7") (.num 0)
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def arrayTy : Syn .typeName := .array (.elem (.int false 8 (by decide))) .none
private def mp : MPath C ec.toNCtx.ctx (.array .uint) :=
  .loc (.index .dyn (.var .here rfl) (.simple (.lit 0 (by decide))))

/-- `uint8[] memory mv1 = se7[0]` captures from `uint8[][] memory se7`, keeping duplicate rows. -/
theorem actual_capture : captureExpr C e { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declMem (.array .uint) (.fresh "mv" 1)
      (some (.alias mp)) rfl mp.mapFree)], .name "mv1"),
      ([("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
        ("se7", .mem (.array (.array .uint)) rows)], 2)), {}) := by
  unfold e ec
  rw [capture_mem_index_zero_eq C "se7" (.array .uint) rows [] _ 1 {} rfl]
  rfl

#guard shapeUnder rows "[]" == [("[]", 8), ("[]", 8)]

/-- `uint8[] memory mv1 = se7[0]` refuses allocation when a state variable already names `mv1`. -/
theorem fresh_collision :
    captureExpr ({ vars := [("mv1", .prim .uint)] } : Contract) e
      { funs := [] } (ec, 1) {} =
      .error "mv1 is already declared, or names a state variable" := by
  unfold e ec
  rw [capture_mem_index_zero_eq _ "se7" (.array .uint) rows [] _ 1 {} rfl]
  rfl

/-- `se7[0]` refuses a `mapping(uint => uint)[] memory se7`, despite canonical fresh spelling. -/
theorem mapping_refused :
    captureExpr C e { funs := [] }
      ([("se7", .mem (.array (.mapping .uint .uint)) [])], 1) {} =
      .error "se7 is a memory local of a type that holds a mapping" :=
  capture_mem_index_zero_refused C "se7" (.mapping .uint .uint) [] [] _ 1 {} rfl

/-- The `uint8` element of `uint8[][] memory se7` has its actual eight-bit elaboration. -/
private theorem leaf (loc : DataLoc) : ErasedWitness C S loc (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))

/-- `uint8[] memory mv1 = se7[0]` and its calldata interpretation retain both local types. -/
theorem actual_context (loc : DataLoc) (hl : loc = .memory ∨ loc = .calldata) :
    RetainedContext [("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
      ("se7", .mem (.array (.array .uint)) rows)]
      [("mv1", .array loc u8 none), ("se7", .array loc (.array loc u8 none) none)] :=
  capture_mem_nested_array_context C S [] "se7" loc hl (leaf loc) rows []
    (by decide) .nil actual_capture

example : RetainedContext [("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
    ("se7", .mem (.array (.array .uint)) rows)]
    [("mv1", .array .memory u8 none),
      ("se7", .array .memory (.array .memory u8 none) none)] :=
  actual_context .memory (.inl rfl)
example : RetainedContext [("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
    ("se7", .mem (.array (.array .uint)) rows)]
    [("mv1", .array .calldata u8 none),
      ("se7", .array .calldata (.array .calldata u8 none) none)] :=
  actual_context .calldata (.inr rfl)

/-- Source accepts `uint8[] memory mv1 = se7[0]`, composed with the actual capture run. -/
theorem memory_declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("se7", .array .memory (.array .memory u8 none) none)]
    (.declVar (.varDecl arrayTy (some .memory) "mv1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
    some ⟨[("mv1", .array .memory u8 none),
      ("se7", .array .memory (.array .memory u8 none) none)], d⟩ := by
  have h := (capture_mem_nested_array_declaration C S [] "se7" .memory (.inl rfl)
    (leaf .memory) rows [] (by decide) .nil actual_capture).2.2
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
  · cases bad
  · cases bad
  · exact ⟨d, inferred⟩

/-- Source refuses `uint8[] calldata mv1 = se7[0]` when `se7` is `uint8[][] memory`. -/
theorem calldata_target_refused : StmtD.inferSimple S (k := .body)
    [("se7", .array .memory (.array .memory u8 none) none)]
    (.declVar (.varDecl arrayTy (some .calldata) "mv1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) = none := by
  have h := array_head_zero_decl_outcome S [] "se7" "mv1" .memory
    (.array .memory u8 none) (.array .calldata u8 none) arrayTy (some .calldata) rfl
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨_, refused⟩ | ⟨bad, _⟩⟩
  · cases bad
  · exact refused
  · cases bad
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.MemoryIndex
