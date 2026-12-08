import Solidity.Source.Value

/-!
Additive model-width carrier proposal for H8462/H8489.

Model widths are metadata, not a proof that a caller value fits that width.
The model admits every natural-number width, while numeric runtime values
remain 256-bit. In particular, a seven-bit caller is representable without
changing `IntTy`, and without excluding existing caller values.

This module supplies only the carrier and positional context representation.
It is not the typing/evaluation bridge, a producer, or accepted-input coverage.
The representation is pending substantive Source-owner and consumer review.
-/
namespace Solidity.Source.ModelWidthV2

/-- Model width metadata has no spelling or byte-alignment restriction. -/
structure Integer where
  signed : Bool
  bits : Nat
  deriving DecidableEq, Repr

/-- Runtime carrier; width metadata is retained separately by `Integer`. -/
def Integer.carrier (t : Integer) : IntTy :=
  ⟨t.signed, 256, by decide⟩

/-- Existing Source integer declarations embed without losing their width. -/
def Integer.ofSource (t : IntTy) : Integer := ⟨t.signed, t.bits⟩

theorem Integer.ofSource_signed (t : IntTy) :
    (Integer.ofSource t).signed = t.signed := rfl

theorem Integer.ofSource_bits (t : IntTy) :
    (Integer.ofSource t).bits = t.bits := rfl

/-- Legacy types remain available unchanged beside model-width integers. -/
inductive Ty where
  | source (ty : STy)
  | integer (ty : Integer)

/-- Erasure selects an existing intrinsic Source runtime carrier. -/
def Ty.erase : Ty → STy
  | .source t => t
  | .integer t => .int t.carrier

abbrev Value (D : Layout) (t : Ty) := Source.Val D t.erase

/-- Names, positions, and duplicate bindings survive carrier erasure. -/
def eraseLocals (L : List (String × Ty)) : List (String × STy) :=
  L.map fun (name, ty) => (name, ty.erase)

theorem eraseLocals_names (L : List (String × Ty)) :
    (eraseLocals L).map Prod.fst = L.map Prod.fst := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simpa only [eraseLocals, List.map_cons] using congrArg (List.cons x.1) ih

theorem eraseLocals_length (L : List (String × Ty)) :
    (eraseLocals L).length = L.length := by
  simp only [eraseLocals, List.length_map]

/-- Width seven needs neither a frozen `IntTy` of width seven nor a premise. -/
def uint7 : Ty := .integer ⟨false, 7⟩

theorem uint7_carrier : uint7.erase = .int IntTy.u256 := rfl

end Solidity.Source.ModelWidthV2
