import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Metadata
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ArrayRows

/-! Primitive array-index capture restores root width and preserves selected observations of arbitrary input rows. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

private theorem array_marker (rows : List (String × Nat)) (s : String) :
    Semantics.lookupBy ("#" ++ s) (shapeUnder rows "[]") =
      Semantics.lookupBy ("[]#" ++ s) rows :=
  lookup_array_under _ ⟨'#', s.data, rfl, Or.inr (Or.inr rfl)⟩ rows

/-- Restoring the selected width transports every root observation, without root omission. -/
theorem rowObservation_array_scalar (rows : List (String × Nat)) :
    rowObservation (("", (Semantics.lookupBy "[]" rows).getD 256) :: shapeUnder rows "[]") "" =
      rowObservation rows "[]" := by
  have fn := fnRow_array_under "" (.inl rfl) rows
  have skip := FunctionTypeRoundTrip.fnRow?_skip "" (k' := "")
    ((Semantics.lookupBy "[]" rows).getD 256) (shapeUnder rows "[]") rfl
  have marker := array_marker rows
  unfold rowObservation
  simp only [String.empty_append, Semantics.lookupBy, ↓reduceIte, Option.getD_some,
    List.map_cons, List.map_nil, skip]
  simp only [String.append_empty] at fn
  rw [fn]
  have ma : Semantics.lookupBy "#address" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#address" rows := array_marker rows "address"
  have mb : Semantics.lookupBy "#bytes" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#bytes" rows := array_marker rows "bytes"
  have me : Semantics.lookupBy "#enum" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#enum" rows := array_marker rows "enum"
  have ms : Semantics.lookupBy "#string" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#string" rows := array_marker rows "string"
  have mh : Semantics.lookupBy "#hash" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#hash" rows := array_marker rows "hash"
  simp [ma, mb, me, ms, mh]

/-- The actual index producer repeats the same selected markers as a scalar head capture. -/
theorem scalarShape_array_index (C : Contract) [FreshNames] (memory : Bool)
    (x : String) (p : PrimTy) (rows : List (String × Nat)) (locals : ECtx) (bits : Nat) :
    scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) :: locals) (.index (.name x) (.num 0)) =
    scalarShape C ((x, .val p bits (shapeUnder rows "[]")) :: locals) (.name x) := by
  have raw (Γ : ECtx) := rawFnTyOfExpr?_other C Γ (.index (.name x) (.num 0))
    (by simp) (by simp) (by simp)
  have canon (Γ : ECtx) := fnTyOfExpr_other C Γ (.index (.name x) (.num 0))
    (by simp) (by simp) (by simp)
  have fn := fnRow_array_under "" (.inl rfl) rows
  simp only [String.append_empty] at fn
  have ma : Semantics.lookupBy "#address" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#address" rows := array_marker rows "address"
  have mb : Semantics.lookupBy "#bytes" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#bytes" rows := array_marker rows "bytes"
  have me : Semantics.lookupBy "#enum" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#enum" rows := array_marker rows "enum"
  cases memory <;>
    simp only [Bool.false_eq_true, ↓reduceIte, scalarShape,
      widthPath?, Semantics.lookupBy, ↓reduceIte, bind, Option.bind, pure,
      raw, canon, extMember?, rawFnTyOfExpr?_name, fnTyOfExpr_name,
      fnTyOf?, localFn?, localShape, LocalTy.shape, bytesOf?_index, bytesOf?_name,
      localBytes?, markOf?, localMark?, Option.isSome_none, Bool.false_eq_true,
      String.empty_append, fn, ma, mb, me]
  all_goals
    cases hf : fnRow? rows "[]" <;>
      cases hb : Semantics.lookupBy "[]#bytes" rows <;>
      cases ha : Semantics.lookupBy "[]#address" rows <;>
      cases he : Semantics.lookupBy "[]#enum" rows <;>
      simp [ma, mb, me, hf, hb, ha, he, Id.run, pure, Bind.bind, LocalTy.shape]

/-- Storage and memory scalar-index capture preserve all selected metadata observations. -/
theorem scalar_index_observation (C : Contract) [FreshNames] (memory : Bool)
    (x : String) (p : PrimTy) (rows : List (String × Nat)) (locals : ECtx) :
    rowObservation (("", (Semantics.lookupBy "[]" rows).getD 256) ::
      scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals) (.index (.name x) (.num 0))) "" =
      rowObservation rows "[]" := by
  rw [scalarShape_array_index C memory x p rows locals ((Semantics.lookupBy "[]" rows).getD 256)]
  rw [scalar_head_observation]
  exact rowObservation_array_scalar rows

/-- Input array observations imply actual scalar capture observations, including narrow roots. -/
theorem retainedRows_scalar_index (C : Contract) [FreshNames] (memory : Bool)
    (x : String) (p : PrimTy) (rows canonical : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p))
      (canonical.map fun (k,n) => ("[]" ++ k,n)) rows) :
    RetainedRows (.prim p) canonical
      (("", (Semantics.lookupBy "[]" rows).getD 256) ::
        scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
          .alias (.array (.prim p)) rows) :: locals) (.index (.name x) (.num 0))) := by
  intro key member
  have eq : key = "" := by simpa [metadataPositions] using member
  subst key
  rw [scalar_index_observation]
  have input := aligned "[]" (by simp [metadataPositions])
  have rebase := rowObservation_array_rebase_eq "" canonical
  simp only [String.append_empty] at rebase
  exact rebase.symm.trans input
/-- `scalarShape_array_index` at any index `k`: the producer's markers ignore the index. -/
theorem scalarShape_array_index_at (C : Contract) [FreshNames] (memory : Bool)
    (x : String) (k : RawExpr) (p : PrimTy) (rows : List (String × Nat)) (locals : ECtx)
    (bits : Nat) :
    scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) :: locals) (.index (.name x) k) =
    scalarShape C ((x, .val p bits (shapeUnder rows "[]")) :: locals) (.name x) := by
  have raw (Γ : ECtx) := rawFnTyOfExpr?_other C Γ (.index (.name x) k)
    (by simp) (by simp) (by simp)
  have canon (Γ : ECtx) := fnTyOfExpr_other C Γ (.index (.name x) k)
    (by simp) (by simp) (by simp)
  have fn := fnRow_array_under "" (.inl rfl) rows
  simp only [String.append_empty] at fn
  have ma : Semantics.lookupBy "#address" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#address" rows := array_marker rows "address"
  have mb : Semantics.lookupBy "#bytes" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#bytes" rows := array_marker rows "bytes"
  have me : Semantics.lookupBy "#enum" (shapeUnder rows "[]") =
      Semantics.lookupBy "[]#enum" rows := array_marker rows "enum"
  cases memory <;>
    simp only [Bool.false_eq_true, ↓reduceIte, scalarShape,
      widthPath?, Semantics.lookupBy, ↓reduceIte, bind, Option.bind, pure,
      raw, canon, extMember?, rawFnTyOfExpr?_name, fnTyOfExpr_name,
      fnTyOf?, localFn?, localShape, LocalTy.shape, bytesOf?_index, bytesOf?_name,
      localBytes?, markOf?, localMark?, Option.isSome_none, Bool.false_eq_true,
      String.empty_append, fn, mb]
  all_goals
    cases hf : fnRow? rows "[]" <;>
      cases hb : Semantics.lookupBy "[]#bytes" rows <;>
      cases ha : Semantics.lookupBy "[]#address" rows <;>
      cases he : Semantics.lookupBy "[]#enum" rows <;>
      simp [ma, me, hb, ha, he, Id.run, pure, Bind.bind, LocalTy.shape]

/-- `retainedRows_scalar_index` at any index `k`. -/
theorem retainedRows_scalar_index_at (C : Contract) [FreshNames] (memory : Bool)
    (x : String) (k : RawExpr) (p : PrimTy) (rows canonical : List (String × Nat))
    (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p))
      (canonical.map fun (k,n) => ("[]" ++ k,n)) rows) :
    RetainedRows (.prim p) canonical
      (("", (Semantics.lookupBy "[]" rows).getD 256) ::
        scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
          .alias (.array (.prim p)) rows) :: locals) (.index (.name x) k)) := by
  rw [scalarShape_array_index_at C memory x k p rows locals ((Semantics.lookupBy "[]" rows).getD 256)]
  have same := retainedRows_scalar_index C memory x p rows canonical locals aligned
  rwa [scalarShape_array_index C memory x p rows locals
    ((Semantics.lookupBy "[]" rows).getD 256)] at same
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
