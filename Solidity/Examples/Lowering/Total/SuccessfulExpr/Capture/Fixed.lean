import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Actual fixed-array captures, retained duplicate rows and distinct zero-length refusals. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Fixed
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[][]", 8), ("[][]", 8), ("unused", 7)]
private def ec : ECtx := [("se7", .mem (.fixed (.array .uint) 2) rows)]
private def es : ECtx := [("se7", .alias (.fixed (.array .uint) 2) rows)]
private def e : RawExpr := .index (.name "se7") (.num 0)
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def arrayTy : Syn .typeName := .array (.elem (.int false 8 (by decide))) .none
private def mp : MPath C ec.toNCtx.ctx (.array .uint) :=
  .loc (.index .fixed (.var .here rfl) (.simple (.lit 0 (by decide))))
/-- `uint8[] memory mv1 = se7[0]` captures from `uint8[][2] memory se7`. -/
theorem memory_capture : captureExpr C e { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declMem (.array .uint) (.fresh "mv" 1)
      (some (.alias mp)) rfl mp.mapFree)], .name "mv1"),
      ([("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
        ("se7", .mem (.fixed (.array .uint) 2) rows)], 2)), {}) := by
  unfold e ec
  rw [capture_mem_fixed_index_zero_eq C "se7" (.array .uint) 2 (by decide) rows [] _ 1 {} rfl]
  rfl
/-- `uint8[] storage sp1 = se7[0]` captures from `uint8[][2] storage se7`. -/
theorem storage_capture : captureExpr C e { funs := [] } (es, 1) {} =
    .ok ((([.of es.toNCtx (.declStorage (.array .uint) (.fresh "sp" 1)
      (some (.path (.loc (.index (.arr .fixed) (.alias .here)
        (.simple (.lit 0 (by decide))))))))], .name "sp1"),
      ([("sp1", .alias (.array .uint) (shapeUnder rows "[]")),
        ("se7", .alias (.fixed (.array .uint) 2) rows)], 2)), {}) := by
  unfold e es
  rw [capture_alias_fixed_index_zero_eq C "se7" (.array .uint) 2 (by decide)]
  rfl
#guard shapeUnder rows "[]" == [("[]", 8), ("[]", 8)]
/-- The `uint8` leaf of `uint8[][2] se7` retains its actual eight-bit elaboration. -/
private theorem leaf (loc : DataLoc) : ErasedWitness C S loc (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))
/-- `uint8[] storage sp1 = se7[0]` retains both bindings of the actual fixed-array capture. -/
theorem storage_context : RetainedContext
    [("sp1", .alias (.array .uint) (shapeUnder rows "[]")),
      ("se7", .alias (.fixed (.array .uint) 2) rows)]
    [("sp1", .array .storage u8 none),
      ("se7", .array .storage (.array .storage u8 none) (some 2))] :=
  capture_fixed_nested_context C S [] "se7" 2 (leaf .storage) rows [] (by decide) .nil storage_capture
/-- `uint8[] mv1 = se7[0]` retains either separately supplied memory or calldata interpretation. -/
theorem memory_context (loc : DataLoc) (hl : loc = .memory ∨ loc = .calldata) :
    RetainedContext [("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
      ("se7", .mem (.fixed (.array .uint) 2) rows)]
      [("mv1", .array loc u8 none), ("se7", .array loc (.array loc u8 none) (some 2))] :=
  capture_mem_fixed_nested_context C S [] "se7" 2 loc hl (leaf loc) rows []
    (by decide) .nil memory_capture
/-- Source accepts `uint8[] storage sp1 = se7[0]`, composed with the actual fixed capture. -/
theorem declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("se7", .array .storage (.array .storage u8 none) (some 2))]
    (.declVar (.varDecl arrayTy (some .storage) "sp1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
    some ⟨[("sp1", .array .storage u8 none),
      ("se7", .array .storage (.array .storage u8 none) (some 2))], d⟩ := by
  have h := (capture_fixed_nested_declaration C S [] "se7" 2 (leaf .storage)
    rows [] (by decide) .nil storage_capture).2.2
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
  · cases bad
  · cases bad
  · exact ⟨d, inferred⟩
/-- Source accepts `uint8[] memory mv1 = se7[0]` for `uint8[][2] memory se7`. -/
theorem memory_declaration : ∃ d, StmtD.inferSimple S (k := .body)
    [("se7", .array .memory (.array .memory u8 none) (some 2))]
    (.declVar (.varDecl arrayTy (some .memory) "mv1")
      (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
    some ⟨[("mv1", .array .memory u8 none),
      ("se7", .array .memory (.array .memory u8 none) (some 2))], d⟩ := by
  have h := fixed_head_zero_decl_resolution S [] "se7" "mv1" .memory
    (.array .memory u8 none) 2 (by decide) arrayTy (some .memory)
  rcases h with ⟨bad, _⟩ | ⟨τ, target, guards⟩
  · cases bad
  · have eq : τ = .array .memory u8 none := Option.some.inj target.symm
    subst τ
    rcases guards with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
    · cases bad
    · cases bad
    · exact ⟨d, inferred⟩
/-- `se7[0]` is refused even when an artificial Source context supplies `uint8[0] se7`. -/
theorem source_zero_index : Typed.infer (S.at [("se7", .array .storage u8 (some 0))])
    (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))) = none :=
  infer_fixed_head_zero_refused S [] "se7" .storage u8
/-- The written type `uint8[0]` itself fails Source resolution before indexing. -/
theorem written_zero_type :
    (Syn.array (.elem (.int false 8 (by decide))) (.some (.lit (.num (.dec 0 0 0))))).ty
      S.env S.scope .storage = none := rfl
/-- `se7[0]` on an intrinsic zero-length storage array reports the bounds error. -/
theorem storage_zero : captureExpr C e { funs := [] }
    ([("se7", .alias (.fixed (.array .uint) 0) rows)], 1) {} =
    .error "index 0 out of bounds of a length-0 array" :=
  capture_alias_fixed_zero_refused C "se7" (.array .uint) rows [] _ 1 {}
/-- `se7[0]` on a map-free zero-length memory array reports the same bounds error. -/
theorem memory_zero : captureExpr C e { funs := [] }
    ([("se7", .mem (.fixed (.array .uint) 0) rows)], 1) {} =
    .error "index 0 out of bounds of a length-0 array" :=
  capture_mem_fixed_zero_refused C "se7" (.array .uint) rows [] _ 1 {} rfl
/-- `se7[0]` for a mapping-bearing zero-length memory array refuses its head before bounds. -/
theorem mapping_first : captureExpr C e { funs := [] }
    ([("se7", .mem (.fixed (.mapping .uint .uint) 0) [])], 1) {} =
    .error "se7 is a memory local of a type that holds a mapping" :=
  capture_mem_fixed_mapping_refused C "se7" (.mapping .uint .uint) 0 [] [] _ 1 {} rfl
/-- `uint8[] storage sp1 = se7[0]` refuses an existing state variable named `sp1`. -/
theorem collision : captureExpr ({ vars := [("sp1", .prim .uint)] } : Contract) e
    { funs := [] } (es, 1) {} = .error "sp1 is already declared, or names a state variable" := by
  unfold e es
  rw [capture_alias_fixed_index_zero_eq _ "se7" (.array .uint) 2 (by decide)]
  rfl
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Fixed
