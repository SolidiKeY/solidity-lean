import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.NameSelection
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ReferenceContext
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.UDVT
/-! Arbitrary-depth reference names preserve actual rows, distinct-name lookup and mapping-refusal guards. -/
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
/-- Ordinary `sp01` selects the deep `uint8[]` storage or memory slot and retains every original row. -/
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
private def distinctNames : ECtx := [("pad", .val .bool 256 []),
  ("sp01", .alias (.array .uint) rows), ("sp1", .val .bool 256 [])]
/-- The guarded canonical Boolean captures its own slot past the ordinary storage reference. -/
theorem distinct_capture : captureExpr C (.name "sp1")
    { funs := [], mutableFreshNames := ["sp1"] } (distinctNames, 9) {} =
    .ok ((([.of distinctNames.toNCtx (.declLocal .bool (.fresh "se" 9)
      (some (.simple (.local (.there (.there .here))))))], .name "se9"),
      (("se9", .val .bool 256 []) :: distinctNames, 10)), {}) := by
  rw [capture_guarded_scalar_eq C "sp1" "sp" 1 _ distinctNames 9 {} .bool
    (.simple (.local (.there (.there .here)))) rfl rfl (by rw [synth]; rfl)]
  rfl
/-- Source independently infers the Boolean declared with canonical spelling. -/
theorem alias_source : ∃ d, Typed.infer
    (S.at [("pad", .bool), ("sp01", .array .storage u8 none), ("sp1", .bool)])
    (.ident "sp1") = some ⟨.bool, d⟩ := ⟨_, rfl⟩
/-- The ordinary storage reference does not supply the missing guarded canonical name. -/
theorem missing_raw_capture : captureExpr C (.name "sp1")
    { funs := [], mutableFreshNames := ["sp1"] } (locals false, 9) {} =
    .error "unknown name sp1" :=
  capture_guarded_error_eq C "sp1" "sp" 1 _ (locals false) 9 {} _ rfl rfl
    (by rw [synth]; rfl)
/-- Source refuses missing raw `sp1`; the distinct declaration `sp01` does not supply its identifier. -/
theorem missing_raw_source : Typed.infer (S.at (source .storage)) (.ident "sp1") = none := rfl
/-- The raw lookups also find no declaration with the canonical spelling. -/
theorem missing_raw_outcome : Semantics.lookupBy "sp1" (locals false) = none ∧
    Semantics.lookupBy "sp1" (source .storage) = none := ⟨rfl, rfl⟩
private def maps (x : String) : ECtx := [("pad", .val .bool 256 []), (x, .mem (.mapping .uint .uint) [])]
/-- Unguarded `mv1` passes through although its memory mapping cannot synthesize. -/
theorem mapping_kept : captureExpr C (.name "mv1") { funs := [] } (maps "mv1", 9) {} =
    .ok ((([], .name "mv1"), (maps "mv1", 9)), {}) := by
  rw [capture_mem_selected_mapping_eq C _ "mv1" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- Marking mapping-bearing `mv1` mutable forces its actual memory-type refusal. -/
example : captureExpr C (.name "mv1")
    { funs := [], mutableFreshNames := ["mv1"] } (maps "mv1", 9) {} =
      .error "mv1 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mv1" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- An inlined range containing index1 forces the same refusal for mapping-bearing `mv1`. -/
example : captureExpr C (.name "mv1")
    { funs := [], inlined := [(1, 2)] } (maps "mv1", 9) {} =
      .error "mv1 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mv1" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- A state variable named `mv1` disables early passthrough of the mapping-bearing local. -/
example : captureExpr ({ vars := [("mv1", .prim .uint)] } : Contract) (.name "mv1")
    { funs := [] } (maps "mv1", 9) {} =
      .error "mv1 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq _ _ "mv1" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- The ordinary padded mapping name is refused in a mutable-name scope. -/
theorem mapping_mutable : captureExpr C (.name "mv01")
    { funs := [], mutableFreshNames := ["mv01"] } (maps "mv01", 9) {} =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- The ordinary padded mapping name is refused in an inlined scope. -/
theorem mapping_inlined : captureExpr C (.name "mv01")
    { funs := [], inlined := [(1, 2)] } (maps "mv01", 9) {} =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- The ordinary padded mapping name is refused with a state variable of the same name. -/
theorem mapping_root : captureExpr ({ vars := [("mv01", .prim .uint)] } : Contract) (.name "mv01")
    { funs := [] } (maps "mv01", 9) {} =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq _ _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- The padded mapping name is ordinary and therefore reaches the refusal without a guard. -/
example : Var.ofName "mv01" = .user "mv01" ∧
    captureExpr C (.name "mv01") { funs := [] } (maps "mv01", 9) {} =
      .error "mv01 is a memory local of a type that holds a mapping" := by
  refine ⟨rfl, ?_⟩
  rw [capture_mem_selected_mapping_eq C _ "mv01" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
/-- Ordinary user name `mappingLocal` cannot bypass the memory mapping refusal. -/
theorem mapping_user : captureExpr C (.name "mappingLocal") { funs := [] } (maps "mappingLocal", 9) {} =
    .error "mappingLocal is a memory local of a type that holds a mapping" := by
  rw [capture_mem_selected_mapping_eq C _ "mappingLocal" (.mapping .uint .uint) _ 9 {} rfl rfl]
  rfl
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.ReferenceName
