import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.Metadata
/-! Arbitrary-depth raw scalar lookup determines actual capture metadata without parsed-name injectivity. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
variable (C : Contract) [FreshNames]

/-- The selected raw scalar binding supplies the actual capture width. -/
theorem scalar_lookup_width (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val p bits rows)) :
    widthIn C locals (.name x) = bits := by
  have selected : intTyOf C locals (.name x) = some (p, bits) := by
    change (match Semantics.lookupBy x locals with
      | some (.val q n _) => some (q, n)
      | some _ => some (.uint, 256)
      | none => match C.rootType x with
        | some (.prim q) => some (q, (Semantics.lookupBy x C.widths).getD 256)
        | _ => some (.uint, 256)) = _
    rw [found]
  unfold widthIn
  rw [selected]
  rfl

/-- Raw lookup at any depth computes exactly the same shape as its selected scalar head. -/
theorem scalar_lookup_shape (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val p bits rows)) :
    scalarShape C locals (.name x) =
      scalarShape C ((x, .val p bits rows) :: locals) (.name x) := by
  simp only [scalarShape, widthPath?, localShape, rawFnTyOfExpr?_name,
    fnTyOfExpr_name, fnTyOf?, localFn?, bytesOf?_name, localBytes?, markOf?,
    localMark?, Semantics.lookupBy, ↓reduceIte, found, LocalTy.shape]

/-- Arbitrary retained rows keep their selected observations after actual name capture. -/
theorem scalar_lookup_observation (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat))
    (found : Semantics.lookupBy x locals = some (.val p bits rows)) :
    rowObservation (("", bits) :: scalarShape C locals (.name x)) "" =
      rowObservation (("", bits) :: rows) "" := by
  rw [scalar_lookup_shape C locals x p bits rows found]
  exact scalar_head_observation C x p bits rows locals

/-- The input raw scalar interpretation transports to its computed metadata at any depth.
No claim identifies this raw primitive with an intrinsically selected parsed-name alias. -/
theorem retainedBinding_scalar_lookup (locals : ECtx) (x : String) (p : PrimTy) (bits : Nat)
    (rows : List (String × Nat)) {τ : Source.STy}
    (found : Semantics.lookupBy x locals = some (.val p bits rows))
    (input : RetainedBinding (.val p bits rows) τ) :
    RetainedBinding (.val p bits (scalarShape C locals (.name x))) τ := by
  rw [scalar_lookup_shape C locals x p bits rows found]
  exact retainedBinding_scalar_head C x p bits rows locals input
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
