import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Arbitrary-depth reference names preserve actual rows, parsed aliases and mapping-refusal guards. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ReferenceName
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def rows : List (String × Nat) := [("[]", 8), ("[]", 16), ("unused", 7)]
private def locals (memory : Bool) : ECtx :=
  [("pad", .val .bool 256 []), ("sp01", if memory then .mem (.array .uint) rows else .alias (.array .uint) rows)]
private def source (loc : DataLoc) : List (String × STy) := [("pad", .bool), ("sp01", .array loc u8 none)]
/-- The `uint8` element of `uint8[] sp01` has its actual eight-bit elaboration. -/
private theorem leaf (loc : DataLoc) : ErasedWitness C S loc (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))
/-- `bool pad; uint8[] sp01;` retains conflicting later widths under the selected Source location. -/
private theorem context (memory : Bool) (loc : DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage) :
    RetainedContext (locals memory) (source loc) := by
  refine .cons _ (.existing (.scalar (.ofKind .boolean [] rfl))) (.cons _ ?_ .nil)
  cases memory with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hl; cases hl
             exact .storage C S (.array (leaf .storage)) (by decide)
  | true => exact .memory C S loc hl (.array (leaf loc)) (by decide)
/-- Guarded `sp01` selects the deep `uint8[]` storage or memory slot and retains every original row. -/
theorem deep_capture (memory : Bool) : captureExpr C (.name "sp01")
    { funs := [], mutableFreshNames := ["sp01"] } (locals memory, 9) {} =
      .ok ((([], .name "sp01"), (locals memory, 9)), {}) := by
  cases memory
  · exact capture_alias_selected C _ "sp01" (.array .uint) _ 9 {} rfl
  · exact capture_mem_selected C _ "sp01" (.array .uint) _ 9 {} rfl rfl
/-- Actual `sp01` capture preserves its context and derives Source `uint8[]` identifier inference. -/
theorem deep_source (memory : Bool) (loc : DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage) :
    RetainedContext (locals memory) (source loc) ∧
    ∃ d, Typed.infer (S.at (source loc)) (.ident "sp01") = some ⟨.array loc u8 none, d⟩ := by
  have found : (locals memory).toNCtx.lookupTy (Var.ofName "sp01") = some (.alias (.array .uint)) ∨
      (locals memory).toNCtx.lookupTy (Var.ofName "sp01") = some (.mem (.array .uint)) := by
    cases memory <;> first | exact .inl rfl | exact .inr rfl
  have h := capture_reference_selected_context C S _ _ (context memory loc hl)
    "sp01" (.array .uint) found (deep_capture memory)
  refine ⟨h.2.2.2.2.1, ?_⟩
  rcases h.2.2.2.2.2 with ⟨binding, τ, _, _, raw, d, typed⟩ | ⟨_, absent⟩
  · have eq : STy.array loc u8 none = τ := Option.some.inj raw
    cases eq
    exact ⟨d, typed⟩
  · cases absent
/-- `uint8[] storage sp01` at depth one retains its Source storage interpretation. -/
example : RetainedContext (locals false) (source .storage) ∧
    ∃ d, Typed.infer (S.at (source .storage)) (.ident "sp01") = some ⟨.array .storage u8 none, d⟩ :=
  deep_source false .storage rfl
/-- `uint8[] memory sp01` at depth one retains its Source memory interpretation. -/
example : RetainedContext (locals true) (source .memory) ∧
    ∃ d, Typed.infer (S.at (source .memory)) (.ident "sp01") = some ⟨.array .memory u8 none, d⟩ :=
  deep_source true .memory (.inl rfl)
/-- The separately supplied `uint8[] calldata sp01` interpretation also survives capture. -/
example : RetainedContext (locals true) (source .calldata) ∧
    ∃ d, Typed.infer (S.at (source .calldata)) (.ident "sp01") = some ⟨.array .calldata u8 none, d⟩ :=
  deep_source true .calldata (.inr rfl)
private def aliases : ECtx := [("pad", .val .bool 256 []),
  ("sp01", .alias (.array .uint) rows), ("sp1", .val .bool 256 [])]
/-- `sp1` selects parsed alias `sp01` intrinsically even though its distinct Source declaration is bool. -/
theorem alias_capture : captureExpr C (.name "sp1")
    { funs := [], mutableFreshNames := ["sp1"] } (aliases, 9) {} =
    .ok ((([], .name "sp1"), (aliases, 9)), {}) :=
  capture_alias_selected C aliases "sp1" (.array .uint) _ 9 {} rfl
/-- Source infers `bool sp1`, independently of the preceding intrinsic alias `uint8[] sp01`. -/
theorem alias_source : ∃ d, Typed.infer
    (S.at [("pad", .bool), ("sp01", .array .storage u8 none), ("sp1", .bool)])
    (.ident "sp1") = some ⟨.bool, d⟩ := ⟨_, rfl⟩
/-- Guarded `sp1` captures successfully from parsed alias `sp01` even when raw `sp1` is absent. -/
theorem missing_raw_capture : captureExpr C (.name "sp1")
    { funs := [], mutableFreshNames := ["sp1"] } (locals false, 9) {} =
    .ok ((([], .name "sp1"), (locals false, 9)), {}) :=
  capture_alias_selected C _ "sp1" (.array .uint) _ 9 {} rfl
/-- Source refuses missing raw `sp1`; the distinct declaration `sp01` does not supply its identifier. -/
theorem missing_raw_source : Typed.infer (S.at (source .storage)) (.ident "sp1") = none := rfl
/-- Actual guarded `sp1` capture through `sp01` selects the composed missing-raw-local branch. -/
theorem missing_raw_outcome : Semantics.lookupBy "sp1" (locals false) = none ∧
    Semantics.lookupBy "sp1" (source .storage) = none := by
  have h := capture_reference_selected_context C S _ _ (context false .storage rfl)
    "sp1" (.array .uint) (.inl rfl) missing_raw_capture
  rcases h.2.2.2.2.2 with ⟨binding, τ, raw, _⟩ | absent
  · cases raw
  · exact absent
private def maps (x : String) : ECtx := [("pad", .val .bool 256 []), (x, .mem (.mapping .uint .uint) [])]
/-- Unguarded `mv01` passes through although its memory mapping cannot synthesize. -/
theorem mapping_kept : captureExpr C (.name "mv01") { funs := [] } (maps "mv01", 9) {} =
    .ok ((([], .name "mv01"), (maps "mv01", 9)), {}) := by
  rw [capture_mem_selected_mapping_eq C _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- Marking mapping-bearing `mv01` mutable forces its actual memory-type refusal. -/
theorem mapping_mutable : captureExpr C (.name "mv01")
    { funs := [], mutableFreshNames := ["mv01"] } (maps "mv01", 9) {} =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- An inlined range containing index1 forces the same refusal for mapping-bearing `mv01`. -/
theorem mapping_inlined : captureExpr C (.name "mv01")
    { funs := [], inlined := [(1, 2)] } (maps "mv01", 9) {} =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- A state variable named `mv01` disables early passthrough of the mapping-bearing local. -/
theorem mapping_root : captureExpr ({ vars := [("mv01", .prim .uint)] } : Contract) (.name "mv01")
    { funs := [] } (maps "mv01", 9) {} =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq _ _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- Ordinary user name `mappingLocal` cannot bypass the memory mapping refusal. -/
theorem mapping_user : captureExpr C (.name "mappingLocal") { funs := [] } (maps "mappingLocal", 9) {} =
    .error "mappingLocal is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mappingLocal" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ReferenceName
