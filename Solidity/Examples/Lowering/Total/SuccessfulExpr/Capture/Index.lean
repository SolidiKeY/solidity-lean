import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture

/-! Actual nested-array capture and declaration refusal controls. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Index
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[][]", 8), ("[][]", 8), ("unused", 7)]
private def ec : ECtx := [("se7", .alias (.array (.array .uint)) rows)]
private def e : RawExpr := .index (.name "se7") (.num 0)
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def arrayTy : Syn .typeName := .array (.elem (.int false 8 (by decide))) .none

/-- Capturing `se7[0]` from `uint8[][] storage se7` allocates `sp1`. -/
theorem actual_capture : captureExpr C e { funs := [] } (ec, 1) {} =
    .ok ((([.of ec.toNCtx (.declStorage (.array .uint) (.fresh "sp" 1)
      (some (.path (.loc (.index (.arr .dyn) (.alias .here)
        (.simple (.lit 0 (by decide))))))))], .name "sp1"),
      ([("sp1", .alias (.array .uint) (shapeUnder rows "[]")),
        ("se7", .alias (.array (.array .uint)) rows)], 2)), {}) := by
  unfold e ec
  rw [capture_alias_index_zero_eq]
  rfl

#guard shapeUnder rows "[]" == [("[]", 8), ("[]", 8)]

/-- A state variable `sp1` prevents capturing `se7[0]` into that fresh name. -/
theorem fresh_collision :
    captureExpr ({ vars := [("sp1", .prim .uint)] } : Contract) e
      { funs := [] } (ec, 1) {} =
      .error "sp1 is already declared, or names a state variable" := by
  unfold e ec
  rw [capture_alias_index_zero_eq]
  rfl

/-- Source accepts `uint8[] storage sp1 = se7[0]` from a nested storage array. -/
theorem actual_declaration :
    ∃ d, StmtD.inferSimple S (k := .body)
      [("se7", .array .storage (.array .storage u8 none) none)]
      (.declVar (.varDecl arrayTy (some .storage) "sp1")
        (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) =
      some ⟨[("sp1", .array .storage u8 none),
        ("se7", .array .storage (.array .storage u8 none) none)], d⟩ := by
  have h := array_head_zero_decl_outcome S [] "se7" "sp1" .storage
    (.array .storage u8 none) (.array .storage u8 none) arrayTy (some .storage) rfl
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨bad, _⟩ | ⟨_, d, inferred⟩⟩
  · cases bad
  · cases bad
  · exact ⟨d, inferred⟩

/-- Source refuses `uint8 se1 = se7[0]` when `se7` contains Boolean elements. -/
theorem conversion_refused :
    StmtD.inferSimple S (k := .body) [("se7", .array .storage .bool none)]
      (.declVar (.varDecl (.elem (.int false 8 (by decide))) none "se1")
        (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) = none := by
  have h := array_head_zero_decl_outcome S [] "se7" "se1" .storage .bool u8
    (.elem (.int false 8 (by decide))) none rfl
  rcases h with ⟨bad, _⟩ | ⟨_, ⟨_, refused⟩ | ⟨bad, _⟩⟩
  · cases bad
  · exact refused
  · cases bad
/-- Source refuses the value-type location in `bool storage sp1 = se7[0]`. -/
theorem location_refused :
    StmtD.inferSimple S (k := .body) [("se7", .array .storage .bool none)]
      (.declVar (.varDecl (.elem .bool) (some .storage) "sp1")
        (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))) = none := by
  have h := array_head_zero_decl_outcome S [] "se7" "sp1" .storage .bool .bool
    (.elem .bool) (some .storage) rfl
  rcases h with ⟨_, refused⟩ | ⟨bad, _⟩
  · exact refused
  · cases bad
/-- The written `uint8` type elaborates with its actual eight-bit metadata. -/
private theorem leaf : ErasedWitness C S .storage (.named "uint8") .uint [("", 8)]
    (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))

/-- The capture in `uint8[] storage sp1 = se7[0]` preserves both local interpretations. -/
theorem actual_context :
    RetainedContext [("sp1", .alias (.array .uint) (shapeUnder rows "[]")),
      ("se7", .alias (.array (.array .uint)) rows)]
      [("sp1", .array .storage u8 none),
        ("se7", .array .storage (.array .storage u8 none) none)] :=
  capture_nested_array_context C S [] "se7" leaf rows [] (by decide) .nil actual_capture
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Index
