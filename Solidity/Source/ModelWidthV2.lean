import Solidity.Source.Value
import Solidity.Source.Agreement.Primitive

/-!
Additive model-width carrier proposal for H8462/H8489.

Model widths are metadata, not a proof that a caller value fits that width.
The model admits every natural-number width, while numeric runtime values
remain 256-bit. In particular, a seven-bit caller is representable without
changing `IntTy`, and without excluding existing caller values.

This module supplies the carrier, positional context representation and total
transport to and from existing model primitive values.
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

/-- Actual model primitive type; metadata width does not restrict its values. -/
def Integer.prim (t : Integer) : Solidity.PrimTy :=
  if t.signed then .int else .uint

theorem carrier_eq_sourceTy (t : Integer) :
    .int t.carrier = Source.Agreement.sourceTy t.prim := by
  cases t with | mk signed bits => cases signed <;> rfl

theorem carrier_range_iff (t : Integer) (n : Int) :
    t.prim.inRange n = true ↔ t.carrier.lo ≤ n ∧ n ≤ t.carrier.hi := by
  cases t with
  | mk signed bits =>
    cases signed
    · exact Source.Agreement.uint_range n
    · exact Source.Agreement.int_range n

/-- Total carrier-to-model transport, independent of the metadata width. -/
def toModel {D : Source.Layout} (t : Integer)
    (v : Value D (.integer t)) : t.prim.Denote := by
  cases v with
  | int n h =>
    have range := (carrier_range_iff t n).mpr h
    cases t with
    | mk signed bits => cases signed <;> exact ⟨n, range⟩
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Total model-to-carrier transport reuses the existing primitive embedding. -/
def ofModel {D : Source.Layout} (t : Integer) (v : t.prim.Denote) :
    Value D (.integer t) := by
  cases t with
  | mk signed bits =>
    cases signed
    · exact Source.Agreement.ofModel D .uint v
    · exact Source.Agreement.ofModel D .int v

theorem ofModel_toModel {D : Source.Layout} (t : Integer)
    (v : Value D (.integer t)) : ofModel t (toModel t v) = v := by
  cases v with
  | int n h => cases t with
    | mk signed bits => cases signed <;> rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

theorem toModel_ofModel {D : Source.Layout} (t : Integer) (v : t.prim.Denote) :
    toModel (D := D) t (ofModel (D := D) t v) = v := by
  cases t with
  | mk signed bits => cases signed <;> cases v <;> rfl

theorem toModel_observe {D : Source.Layout} (t : Integer)
    (v : Value D (.integer t)) : Solidity.PrimTy.num? (toModel t v) = v.key := by
  cases v with
  | int n h => cases t with
    | mk signed bits => cases signed <;> rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

end Solidity.Source.ModelWidthV2
