import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.SelfConversion
import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Fixed
import Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.MemoryIndex
/-! Accepted declarations composed with actual array captures, nominal self-conversion, and
the refusals that bound it: another location, a mapping target, a value at a written location. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.SelfConversion
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def K : Decl := ⟨.contract, "K", none, true, .contract false "K" .none .nil .nil⟩
private def W : Decl := ⟨.udvt, "W", none, true, .udvt "W" .address⟩
private def B : Decl := ⟨.udvt, "B", none, true, .udvt "B" .bytes⟩
private def S0 : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def S : Source.Ctx := { env := ⟨[K, W, B]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[][]", 8), ("[][]", 8), ("unused", 7)]
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def arrayTy : Syn .typeName := .array (.elem (.int false 8 (by decide))) .none
private theorem leaf (loc : DataLoc) : ErasedWitness C S0 loc (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))

/-- `uint8[] storage sp1 = se7[0]` over `uint8[][2] storage se7`: the actual capture, its
retained context, the slot read and the accepted Source declaration, with no guard left. -/
theorem fixed_storage : Accepted S0
    [("sp1", .alias (.array .uint) (shapeUnder rows "[]")),
      ("se7", .alias (.fixed (.array .uint) 2) rows)]
    [("se7", .array .storage (.array .storage u8 none) (some 2))] "sp1" arrayTy
    (some .storage) (headZero "se7") (.array .storage u8 none) :=
  capture_fixed_nested_accepted C S0 [] "se7" 2 (leaf .storage) rows [] (by decide) .nil
    Fixed.storage_capture

/-- `uint8[] memory mv1 = se7[0]` over `uint8[][2] se7`, in memory and in calldata. -/
theorem fixed_memory (loc : DataLoc) (hl : loc = .memory ∨ loc = .calldata) : Accepted S0
    [("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
      ("se7", .mem (.fixed (.array .uint) 2) rows)]
    [("se7", .array loc (.array loc u8 none) (some 2))] "mv1" arrayTy
    (some loc) (headZero "se7") (.array loc u8 none) :=
  capture_mem_fixed_nested_accepted C S0 [] "se7" 2 loc hl (leaf loc) rows [] (by decide) .nil
    Fixed.memory_capture

/-- `uint8[] memory mv1 = se7[0]` over the dynamic `uint8[][] memory se7`. -/
theorem dynamic_memory : Accepted S0
    [("mv1", .mem (.array .uint) (shapeUnder rows "[]")),
      ("se7", .mem (.array (.array .uint)) rows)]
    [("se7", .array .memory (.array .memory u8 none) none)] "mv1" arrayTy
    (some .memory) (headZero "se7") (.array .memory u8 none) :=
  capture_mem_nested_array_accepted C S0 [] "se7" .memory (.inl rfl) (leaf .memory) rows []
    (by decide) .nil MemoryIndex.actual_capture

/-! Nominal types: `K` is its own base, `W` equals itself, at any nesting depth. -/
private theorem wK (loc : DataLoc) : ErasedWitness C S loc (.named "address") .uint addressRows
    (.userType ⟨"K", []⟩) (.contract ⟨none, "K"⟩) :=
  .contract ⟨"K", []⟩ K rfl (Or.inl rfl) rfl
private theorem wW (loc : DataLoc) : ErasedWitness C S loc (.named "address") .uint addressRows
    (.userType ⟨"W", []⟩) (.udvt ⟨none, "W"⟩) :=
  .udvt ⟨"W", []⟩ "W" none true rfl .address .address rfl

/-- `K[][3] storage` converts to itself and may be written at storage. -/
theorem contract_array :
    (STy.array .storage (.array .storage (.contract ⟨none, "K"⟩) none) (some 3)).implicit
      S.isBase S.mapFree (.array .storage (.array .storage (.contract ⟨none, "K"⟩) none) (some 3))
      = true :=
  (ErasedWitness.self_conversion C (.fixed 3 rfl (.array (wK .storage)))).2

/-- `W se1 = a[0]` for `W[] calldata a` is accepted from the witness alone. -/
theorem udvt_element : ∃ sd, StmtD.inferSimple S (k := .body)
    [("a", .array .calldata (.udvt ⟨none, "W"⟩) none)]
    (.declVar (.varDecl (.userType ⟨"W", []⟩) none "se1") (.some (headZero "a"))) =
    some ⟨[("se1", .udvt ⟨none, "W"⟩), ("a", .array .calldata (.udvt ⟨none, "W"⟩) none)], sd⟩ := by
  obtain ⟨d, child⟩ := infer_array_head_zero S [] "a" .calldata (.udvt ⟨none, "W"⟩)
  exact (wW .calldata).infer_scalar_decl C _ "se1" child

/-! Boundaries of self-conversion. -/

/-- `mapping(address => W)` may be written at storage only. -/
theorem mapping_storage :
    locOK (.mapping (.address false) (.udvt ⟨none, "W"⟩)) (some .storage) true = true ∧
    locOK (.mapping (.address false) (.udvt ⟨none, "W"⟩)) (some .memory) true = false :=
  ⟨rfl, rfl⟩

/-- A UDVT over `bytes` is carried by an array model yet is a Source value: the written
location of `B storage sp1 = a` is refused, so a reference model does not imply acceptance. -/
theorem udvt_bytes_refused (a : Syn .expr) : StmtD.inferSimple S (k := .body) []
    (.declVar (.varDecl (.userType ⟨"B", []⟩) (some .storage) "sp1") (.some a)) = none :=
  ErasedWitness.infer_value_location_refused C
    (.udvt (loc := .storage) ⟨"B", []⟩ "B" none true rfl .bytes .bytes rfl) rfl [] "sp1" a

/-- Self-conversion is a fact about witnessed types: a rational literal type has none. -/
theorem rational_refused (q : Q) :
    (STy.rational q).implicit S.isBase S.mapFree (.rational q) = false := rfl

/-- `uint8[] calldata y = se7[0]` from a memory array is refused: only the initializer's own
location is covered, and Source keeps the cross-location verdict. -/
theorem calldata_target_refused :
    (STy.array .memory u8 none).implicit S0.isBase S0.mapFree (.array .calldata u8 none) = false :=
  rfl

/-- `W` and `K` share the address carrier but neither converts to the other. -/
theorem shared_carrier_refused :
    (STy.udvt ⟨none, "W"⟩).implicit S.isBase S.mapFree (.contract ⟨none, "K"⟩) = false ∧
    (STy.contract ⟨none, "K"⟩).implicit S.isBase S.mapFree (.udvt ⟨none, "W"⟩) = false :=
  ⟨rfl, rfl⟩

open Lean Elab Command in
run_elab do
  for target in [``ErasedWitness.self_conversion, ``ErasedWitness.written_location,
      ``ErasedWitness.infer_reference_decl, ``ErasedWitness.infer_scalar_decl,
      ``capture_nested_array_accepted, ``capture_mem_nested_array_accepted,
      ``capture_fixed_nested_accepted, ``capture_mem_fixed_nested_accepted,
      ``capture_scalar_array_accepted, ``storage_self_context_outcome,
      ``memory_self_context_outcome, ``ErasedWitness.infer_value_location_refused] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.SelfConversion
