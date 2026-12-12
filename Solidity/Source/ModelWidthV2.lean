import Solidity.Source.Value
import Solidity.Source.Agreement.Primitive

/-!
Additive model-width carrier proposal for H8462/H8489.

Model widths are metadata, not a proof that a caller value fits that width.
The model admits every natural-number width, while numeric runtime values
remain 256-bit. In particular, a seven-bit caller is representable without
changing `IntTy`, and without excluding existing caller values.

This module supplies the carrier, positional context representation and total
transport to and from existing model primitive values, typed operator families,
and pure carrier arithmetic/cast correspondence.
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

/-- Integer-result operations, separate from comparisons and amount operations. -/
inductive IntegerOp where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor

def IntegerOp.toSource : IntegerOp → Source.BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
  | .bitAnd => .bitAnd | .bitOr => .bitOr | .bitXor => .bitXor

inductive Comparison where
  | lt | gt | le | ge | eq | ne

def Comparison.toSource : Comparison → Source.BinOp
  | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge | .eq => .eq | .ne => .ne

inductive Shift where
  | shl | sar | shr

def Shift.toSource : Shift → Source.BinOp
  | .shl => .shl | .sar => .sar | .shr => .shr

inductive Logical where
  | and | or
  deriving DecidableEq

/-- The actual model Boolean operator family. -/
def Logical.toModel : Logical → Solidity.BinOp
  | .and => .and | .or => .or

/-- Whether the left Boolean determines the result without the right child. -/
def Logical.short : Logical → Bool → Bool
  | .and, b => !b | .or, b => b

/-- Resolved native operations; this is not a new Source front-end typing rule. -/
inductive IntegerUnary where
  | neg | bitNot

def IntegerUnary.toSource : IntegerUnary → Source.PrefixOp
  | .neg => .neg | .bitNot => .bitNot

/-- Actual model range conversion and checked Source carrier conversion agree,
including the exact arithmetic panic. Metadata never restricts the operands. -/
theorem intRes_model {D : Source.Layout} (t : Integer) (n : Int) :
    Source.intRes (D := D) t.carrier true n =
      match t.prim.ofInt? n with
      | some v => .ok (ofModel t v)
      | none => .error (.revert (Source.panicData .arithmetic)) := by
  by_cases h : t.carrier.lo ≤ n ∧ n ≤ t.carrier.hi
  · have hm := (carrier_range_iff t n).mpr h
    have conversion : t.prim.ofInt? n = some (toModel (D := D) t (.int n h)) := by
      cases t with
      | mk signed bits => cases signed <;> exact dif_pos hm
    rw [conversion]
    simp only [Source.intRes, dif_pos h]
    exact congrArg Except.ok (ofModel_toModel t (.int n h)).symm
  · have hm : ¬ t.prim.inRange n = true := fun hr => h ((carrier_range_iff t n).mp hr)
    have conversion : t.prim.ofInt? n = none := by
      cases t with
      | mk signed bits => cases signed <;> exact dif_neg hm
    rw [conversion]
    simp only [Source.intRes, dif_neg h, if_true]
    rfl

/-- Checked native arithmetic family; this does not select ambient raw mode. -/
inductive CheckedArithmetic where
  | add | sub | mul | div | mod
  deriving DecidableEq

def CheckedArithmetic.toInteger : CheckedArithmetic → IntegerOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod

def CheckedArithmetic.toModel : CheckedArithmetic → Solidity.BinOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod

theorem CheckedArithmetic.model_accepts (op : CheckedArithmetic) (t : Integer) :
    op.toModel.accepts t.prim = true := by
  cases t with | mk signed bits => cases signed <;> cases op <;> rfl

theorem CheckedArithmetic.model_result (op : CheckedArithmetic) (t : Integer) :
    op.toModel.ret t.prim = t.prim := by cases op <;> rfl

def CheckedArithmetic.evalModel (op : CheckedArithmetic) (t : Integer)
    (a b : t.prim.Denote) : Option t.prim.Denote :=
  cast (congrArg (fun p : Solidity.PrimTy => Option p.Denote) (op.model_result t))
    (op.toModel.evalT (op.model_accepts t) a b)

/-- Expose the actual model arithmetic before its range conversion. -/
theorem CheckedArithmetic.evalModel_int {D : Source.Layout} (op : CheckedArithmetic)
    (t : Integer) (x y : Int)
    (hx : t.carrier.lo ≤ x ∧ x ≤ t.carrier.hi)
    (hy : t.carrier.lo ≤ y ∧ y ≤ t.carrier.hi) :
    op.evalModel t (ModelWidthV2.toModel (D := D) t (.int x hx)) (ModelWidthV2.toModel (D := D) t (.int y hy)) =
      (op.toModel.arithInt x y).bind t.prim.ofInt? := by
  cases t with | mk signed bits => cases signed <;> cases op <;> rfl

/-- The extra observation needed because the core operator's Option erases
which panic occurred. Only failed checked operations use this classifier. -/
def CheckedArithmetic.failure {D : Source.Layout} {t : Integer}
    (op : CheckedArithmetic) (b : Value D (.integer t)) : Source.Halt :=
  match op with
  | .div | .mod => .revert (Source.panicData (if b.key = some 0 then .divZero else .arithmetic))
  | .add | .sub | .mul => .revert (Source.panicData .arithmetic)

/-- Exact checked operation correspondence: every success and both failure
kinds, for every full carrier value and arbitrary metadata width. -/
theorem checkedArithmetic_agrees {D : Source.Layout} (op : CheckedArithmetic) (t : Integer)
    (a b : Value D (.integer t)) :
    Source.binVal true op.toInteger.toSource a b =
      match op.evalModel t (toModel t a) (toModel t b) with
      | some v => .ok (ofModel t v)
      | none => .error (op.failure b) := by
  cases a with
  | int x hx =>
    cases b with
    | int y hy =>
      change Source.intBin t.carrier true op.toInteger.toSource x y = _
      rw [CheckedArithmetic.evalModel_int]
      cases op
      all_goals
        first
        | exact intRes_model _ _
        | by_cases zero : y = 0
          · subst y; rfl
          · dsimp only [Source.intBin, CheckedArithmetic.toInteger, IntegerOp.toSource,
              CheckedArithmetic.toModel, Solidity.BinOp.arithInt,
              CheckedArithmetic.failure, Source.Val.key]
            simp only [zero, if_false, Option.some.injEq, Option.bind_some]
            exact intRes_model _ _
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Unchecked unsigned carrier conversion always succeeds and agrees with
actual model range conversion after modulo 2^256, for every integer input. -/
theorem intRes_unsigned_wrapping {D : Source.Layout} (bits : Nat) (n : Int) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      Solidity.PrimTy.uint.ofInt? (n % Solidity.Semantics.uintBound) = some v ∧
      Source.intRes (D := D) (Integer.carrier ⟨false, bits⟩) false n =
        .ok (ofModel ⟨false, bits⟩ v) := by
  let t : Integer := ⟨false, bits⟩
  let w : Value D (.integer t) := .int (t.carrier.wrap n) (t.carrier.wrap_mem n)
  have wrapEq : t.carrier.wrap n = n % Solidity.Semantics.uintBound := rfl
  have range := (carrier_range_iff t (t.carrier.wrap n)).mpr (t.carrier.wrap_mem n)
  have conversion : Solidity.PrimTy.uint.ofInt? (n % Solidity.Semantics.uintBound) =
      some (toModel t w) := by
    rw [← wrapEq]
    exact dif_pos range
  have run : Source.intRes (D := D) t.carrier false n = .ok w := by
    unfold Source.intRes
    split
    · rename_i h
      have hm := (carrier_range_iff t n).mpr h
      have bounds : 0 ≤ n ∧ n < Solidity.Semantics.uintBound := of_decide_eq_true hm
      have eq := Int.emod_eq_of_lt bounds.1 bounds.2
      have fixed : t.carrier.wrap n = n := wrapEq.trans eq
      simp only [w, fixed]
      rfl
    · rfl
  refine ⟨toModel t w, conversion, ?_⟩
  rw [run, ofModel_toModel]

/-- The unsigned wrapping family, not a selection of raw unchecked scope. -/
inductive WrappingArithmetic where
  | add | sub | mul

def WrappingArithmetic.toInteger : WrappingArithmetic → IntegerOp
  | .add => .add | .sub => .sub | .mul => .mul

def WrappingArithmetic.toModel : WrappingArithmetic → Solidity.BinOp
  | .add => .addW | .sub => .subW | .mul => .mulW

theorem WrappingArithmetic.model_accepts (op : WrappingArithmetic) :
    op.toModel.accepts .uint = true := by cases op <;> rfl

theorem WrappingArithmetic.model_result (op : WrappingArithmetic) :
    op.toModel.ret .uint = .uint := by cases op <;> rfl

def WrappingArithmetic.evalModel (op : WrappingArithmetic)
    (a b : Solidity.PrimTy.uint.Denote) : Option Solidity.PrimTy.uint.Denote :=
  cast (congrArg (fun p : Solidity.PrimTy => Option p.Denote) op.model_result)
    (op.toModel.evalT op.model_accepts a b)

/-- Actual model wrapping operations and Source unchecked unsigned operations
both succeed with the same full carrier. No metadata range restriction. -/
theorem unsignedWrapping_agrees {D : Source.Layout} (op : WrappingArithmetic) (bits : Nat)
    (a b : Value D (.integer ⟨false, bits⟩)) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      op.evalModel (toModel ⟨false, bits⟩ a) (toModel ⟨false, bits⟩ b) = some v ∧
      Source.binVal false op.toInteger.toSource a b = .ok (ofModel ⟨false, bits⟩ v) := by
  cases a with
  | int x hx =>
    cases b with
    | int y hy =>
      cases op <;> exact intRes_unsigned_wrapping bits _
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual explicit Source integer cast at a full carrier, retaining metadata. -/
def carrierSignValue {D : Source.Layout} {t : Integer} (signed : Bool)
    (v : Value D (.integer t)) : Value D (.integer ⟨signed, t.bits⟩) := by
  cases v with
  | int n _ =>
    exact .int ((Integer.carrier ⟨signed, t.bits⟩).wrap n)
      ((Integer.carrier ⟨signed, t.bits⟩).wrap_mem n)
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Numeric observation of the actual sign cast, independent of proof fields. -/
theorem carrierSignValue_key {D : Source.Layout} {t : Integer} (signed : Bool)
    (v : Value D (.integer t)) :
    (carrierSignValue signed v).key = v.key.map (Integer.carrier ⟨signed, t.bits⟩).wrap := by
  cases v with
  | int n h => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

theorem carrierSignValue_explicit {D : Source.Layout} {t : Integer} (signed : Bool)
    (v : Value D (.integer t)) :
    Source.convExplicitVal (.int (Integer.carrier ⟨signed, t.bits⟩)) v =
      .ok (carrierSignValue signed v) := by
  cases v with
  | int n h => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- The signed interpretation of an unsigned carrier is exactly two's complement. -/
theorem signedCarrier_wrap (bits : Nat) (x : Int)
    (hx : 0 ≤ x ∧ x < Solidity.Semantics.uintBound) :
    (Integer.carrier ⟨true, bits⟩).wrap x =
      (if x < Solidity.Semantics.intBound then x else x - Solidity.Semantics.uintBound) := by
  unfold Solidity.Semantics.uintBound at hx
  simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits, Source.bitsHi,
    true_and, if_true]
  rw [Int.emod_eq_of_lt hx.1 hx.2]
  unfold Solidity.Semantics.intBound Solidity.Semantics.uintBound
  split <;> split <;> omega

/-- Actual model toInt and Source full-carrier explicit cast agree totally. -/
theorem carrierSign_toInt {D : Source.Layout} (bits : Nat)
    (v : Value D (.integer ⟨false, bits⟩)) :
    Solidity.UnOp.evalT .toInt rfl (toModel ⟨false, bits⟩ v) =
      some (toModel ⟨true, bits⟩ (carrierSignValue true v)) := by
  cases v with
  | int n h =>
    have hr := (carrier_range_iff ⟨false, bits⟩ n).mpr h
    have bounds : 0 ≤ n ∧ n < Solidity.Semantics.uintBound := of_decide_eq_true hr
    have outRange := (carrier_range_iff ⟨true, bits⟩ _).mpr
      ((Integer.carrier ⟨true, bits⟩).wrap_mem n)
    change Solidity.PrimTy.int.ofInt?
        (if n < Solidity.Semantics.intBound then n else n - Solidity.Semantics.uintBound) =
      some ⟨(Integer.carrier ⟨true, bits⟩).wrap n, outRange⟩
    rw [← signedCarrier_wrap bits n bounds]
    exact dif_pos outRange
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual model toUint and Source full-carrier explicit cast agree totally. -/
theorem carrierSign_toUint {D : Source.Layout} (bits : Nat)
    (v : Value D (.integer ⟨true, bits⟩)) :
    Solidity.UnOp.evalT .toUint rfl (toModel ⟨true, bits⟩ v) =
      some (toModel ⟨false, bits⟩ (carrierSignValue false v)) := by
  cases v with
  | int n h =>
    have outRange := (carrier_range_iff ⟨false, bits⟩ _).mpr
      ((Integer.carrier ⟨false, bits⟩).wrap_mem n)
    change Solidity.PrimTy.uint.ofInt? (n % Solidity.Semantics.uintBound) =
      some ⟨n % Solidity.Semantics.uintBound, outRange⟩
    exact dif_pos outRange
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual model signed wrapping path through unsigned arithmetic. This specifies
only the cast/operation/cast composition, not raw-mode selection or narrowing. -/
def WrappingArithmetic.evalSigned (op : WrappingArithmetic)
    (a b : Solidity.PrimTy.int.Denote) : Option Solidity.PrimTy.int.Denote := do
  let x ← Solidity.UnOp.evalT .toUint rfl a
  let y ← Solidity.UnOp.evalT .toUint rfl b
  let z ← op.evalModel x y
  Solidity.UnOp.evalT .toInt rfl z

/-- Source counterpart using actual explicit casts and the unchecked unsigned
operation. The native signed value equivalence is proved separately below. -/
def WrappingArithmetic.sourceSigned {D : Source.Layout} (op : WrappingArithmetic)
    (bits : Nat) (a b : Value D (.integer ⟨true, bits⟩)) :
    Except Source.Halt (Value D (.integer ⟨true, bits⟩)) := do
  let x ← Source.convExplicitVal (.int (Integer.carrier ⟨false, bits⟩)) a
  let y ← Source.convExplicitVal (.int (Integer.carrier ⟨false, bits⟩)) b
  let z ← Source.binVal false op.toInteger.toSource x y
  Source.convExplicitVal (.int (Integer.carrier ⟨true, bits⟩)) z

/-- Both actual cast/unsigned-operation/cast paths succeed and return the same
signed carrier, for every signed caller value and every metadata width. -/
theorem signedWrappingComposition_agrees {D : Source.Layout}
    (op : WrappingArithmetic) (bits : Nat)
    (a b : Value D (.integer ⟨true, bits⟩)) :
    ∃ v : Solidity.PrimTy.int.Denote,
      op.evalSigned (toModel ⟨true, bits⟩ a) (toModel ⟨true, bits⟩ b) = some v ∧
      op.sourceSigned bits a b = .ok (ofModel ⟨true, bits⟩ v) := by
  obtain ⟨w, hw, hs⟩ := unsignedWrapping_agrees op bits
    (carrierSignValue false a) (carrierSignValue false b)
  refine ⟨toModel ⟨true, bits⟩ (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ w)), ?_, ?_⟩
  · unfold WrappingArithmetic.evalSigned
    rw [carrierSign_toUint bits a, carrierSign_toUint bits b]
    change (op.evalModel _ _).bind _ = _
    rw [hw]
    change Solidity.UnOp.evalT .toInt rfl w = _
    have h := carrierSign_toInt (D := D) bits (ofModel ⟨false, bits⟩ w)
    rw [toModel_ofModel] at h
    exact h
  · unfold WrappingArithmetic.sourceSigned
    rw [carrierSignValue_explicit false a, carrierSignValue_explicit false b]
    change (Source.binVal false _ _ _).bind _ = _
    rw [hs]
    change Source.convExplicitVal (.int (Integer.carrier ⟨true, bits⟩))
      (ofModel (D := D) ⟨false, bits⟩ w) = _
    rw [carrierSignValue_explicit true (ofModel (D := D) ⟨false, bits⟩ w),
      ofModel_toModel]

/-- Carrier wrapping fixes every intrinsically representable value. -/
theorem carrier_wrap_of_range (t : Integer) (n : Int)
    (hn : t.carrier.lo ≤ n ∧ n ≤ t.carrier.hi) : t.carrier.wrap n = n := by
  cases t with
  | mk signed bits =>
    cases signed <;>
      simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits, Source.IntTy.lo,
        Source.IntTy.hi, Source.bitsHi, Bool.false_eq_true, false_and, if_false,
        true_and, if_true] at *
    · omega
    · split <;> omega

/-- An unchecked carrier result always returns the wrapped value. -/
theorem intRes_unchecked {D : Source.Layout} (t : Integer) (n : Int) :
    Source.intRes t.carrier false n = .ok (Source.intWrap (D := D) t.carrier n) := by
  unfold Source.intRes
  split
  · rename_i h
    simp only [Source.intWrap, carrier_wrap_of_range t n h]
    rfl
  · rfl

/-- The arithmetic expression before carrier reduction. -/
def WrappingArithmetic.raw : WrappingArithmetic → Int → Int → Int
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)

theorem WrappingArithmetic.raw_mod (op : WrappingArithmetic) (x y : Int) :
    op.raw (x % Solidity.Semantics.uintBound) (y % Solidity.Semantics.uintBound) %
        Solidity.Semantics.uintBound = op.raw x y % Solidity.Semantics.uintBound := by
  cases op
  · exact (Int.add_emod x y Solidity.Semantics.uintBound).symm
  · exact (Int.sub_emod x y Solidity.Semantics.uintBound).symm
  · exact (Int.mul_emod x y Solidity.Semantics.uintBound).symm

/-- Exact unchecked Source arithmetic at either signedness. -/
theorem wrappingSource_run {D : Source.Layout} (op : WrappingArithmetic) (t : Integer)
    (x y : Int) (hx : t.carrier.lo ≤ x ∧ x ≤ t.carrier.hi)
    (hy : t.carrier.lo ≤ y ∧ y ≤ t.carrier.hi) :
    Source.binVal false op.toInteger.toSource (.int x hx : Value D (.integer t)) (.int y hy) =
      .ok (Source.intWrap t.carrier (op.raw x y)) := by
  cases op <;> exact intRes_unchecked t _

/-- Reducing operands and the unsigned result preserves the signed word. -/
theorem signedWrapping_word (op : WrappingArithmetic) (bits : Nat) (x y : Int) :
    (Integer.carrier ⟨true, bits⟩).wrap
      ((Integer.carrier ⟨false, bits⟩).wrap
        (op.raw ((Integer.carrier ⟨false, bits⟩).wrap x)
          ((Integer.carrier ⟨false, bits⟩).wrap y))) =
      (Integer.carrier ⟨true, bits⟩).wrap (op.raw x y) := by
  simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits, Source.bitsHi,
    Bool.false_eq_true, false_and, if_false, true_and, if_true, Int.emod_emod]
  have h := op.raw_mod x y
  unfold Solidity.Semantics.uintBound at h
  rw [h]

/-- The actual Source cast/unsigned-operation/cast path equals native unchecked
signed arithmetic. This does not select a raw unchecked region or narrow width. -/
theorem signedWrapping_source {D : Source.Layout} (op : WrappingArithmetic) (bits : Nat)
    (a b : Value D (.integer ⟨true, bits⟩)) :
    op.sourceSigned bits a b = Source.binVal false op.toInteger.toSource a b := by
  cases a with
  | int x hx =>
    cases b with
    | int y hy =>
      rw [wrappingSource_run]
      unfold WrappingArithmetic.sourceSigned
      rw [carrierSignValue_explicit false (.int x hx : Value D (.integer ⟨true, bits⟩)),
        carrierSignValue_explicit false (.int y hy : Value D (.integer ⟨true, bits⟩))]
      change (Source.binVal false op.toInteger.toSource
        (Source.intWrap (Integer.carrier ⟨false, bits⟩) x)
        (Source.intWrap (Integer.carrier ⟨false, bits⟩) y)).bind _ = _
      simp only [Source.intWrap]
      rw [wrappingSource_run (D := D) op ⟨false, bits⟩ _ _
        ((Integer.carrier ⟨false, bits⟩).wrap_mem x)
        ((Integer.carrier ⟨false, bits⟩).wrap_mem y)]
      change Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩)
        ((Integer.carrier ⟨false, bits⟩).wrap
          (op.raw ((Integer.carrier ⟨false, bits⟩).wrap x)
            ((Integer.carrier ⟨false, bits⟩).wrap y)))) = _
      simp only [Source.intWrap, signedWrapping_word]
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Total actual model signed wrapping and native unchecked Source arithmetic
correspondence. No metadata or operand-range premise is added. -/
theorem signedWrapping_agrees {D : Source.Layout} (op : WrappingArithmetic) (bits : Nat)
    (a b : Value D (.integer ⟨true, bits⟩)) :
    ∃ v : Solidity.PrimTy.int.Denote,
      op.evalSigned (toModel ⟨true, bits⟩ a) (toModel ⟨true, bits⟩ b) = some v ∧
      Source.binVal false op.toInteger.toSource a b = .ok (ofModel ⟨true, bits⟩ v) := by
  rw [← signedWrapping_source]
  exact signedWrappingComposition_agrees op bits a b

/-- Actual model signed negation corresponds to checked Source negation,
including the arithmetic panic at the signed minimum. Metadata is unrestricted. -/
theorem checkedSignedNegation_agrees {D : Source.Layout} (bits : Nat)
    (v : Value D (.integer ⟨true, bits⟩)) :
    Source.unaryVal true .neg v =
      match Solidity.UnOp.evalT .neg rfl (toModel ⟨true, bits⟩ v) with
      | some w => .ok (ofModel ⟨true, bits⟩ w)
      | none => .error (.revert (Source.panicData .arithmetic)) := by
  cases v with
  | int x hx =>
    have key := toModel_observe ⟨true, bits⟩ (.int x hx : Value D (.integer ⟨true, bits⟩))
    have num : (toModel ⟨true, bits⟩ (.int x hx : Value D (.integer ⟨true, bits⟩))).val = x :=
      Option.some.inj key
    change Source.intRes (Integer.carrier ⟨true, bits⟩) true (-x) = _
    have model : Solidity.UnOp.evalT .neg rfl
        (toModel ⟨true, bits⟩ (.int x hx : Value D (.integer ⟨true, bits⟩))) =
        Solidity.PrimTy.int.ofInt? (-x) := by
      change Solidity.PrimTy.int.ofInt?
        (-(toModel ⟨true, bits⟩ (.int x hx : Value D (.integer ⟨true, bits⟩))).val) = _
      rw [num]
    rw [model]
    by_cases range : (Integer.carrier ⟨true, bits⟩).lo ≤ -x ∧
        -x ≤ (Integer.carrier ⟨true, bits⟩).hi
    · have hm : Solidity.PrimTy.int.inRange (-x) = true :=
        (carrier_range_iff ⟨true, bits⟩ (-x)).mpr range
      rw [show Solidity.PrimTy.int.ofInt? (-x) = some ⟨-x, hm⟩ from dif_pos hm]
      simp only [Source.intRes, dif_pos range]
      rfl
    · have hm : ¬ Solidity.PrimTy.int.inRange (-x) = true :=
        fun h => range ((carrier_range_iff ⟨true, bits⟩ (-x)).mp h)
      rw [show Solidity.PrimTy.int.ofInt? (-x) = none from dif_neg hm]
      simp only [Source.intRes, dif_neg range, if_true]
      rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Checked unsigned negation uses actual model subtraction from zero. -/
theorem checkedUnsignedNegation_agrees {D : Source.Layout} (bits : Nat)
    (v : Value D (.integer ⟨false, bits⟩)) :
    Source.unaryVal true .neg v =
      match CheckedArithmetic.sub.evalModel ⟨false, bits⟩
        (toModel (D := D) ⟨false, bits⟩ (.int 0 (Source.IntTy.u256.wrap_mem 0))) (toModel ⟨false, bits⟩ v) with
      | some w => .ok (ofModel ⟨false, bits⟩ w)
      | none => .error (.revert (Source.panicData .arithmetic)) := by
  cases v with
  | int x hx =>
    have h := checkedArithmetic_agrees (D := D) .sub ⟨false, bits⟩ (.int 0 (Source.IntTy.u256.wrap_mem 0)) (.int x hx)
    change Source.intRes (Integer.carrier ⟨false, bits⟩) true (-x) = _
    change Source.intRes (Integer.carrier ⟨false, bits⟩) true (0 - x) = _ at h
    generalize hm : CheckedArithmetic.sub.evalModel _ _ _ = result at h ⊢
    cases result <;> simpa only [Int.zero_sub, CheckedArithmetic.failure] using h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual intrinsically typed model sign cast, including the child's own failure.
This does not identify arbitrary Source/model child executions or global states. -/
theorem carrierSign_toInt_modelRun {D : Source.Layout} {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (bits : Nat) (a : Solidity.Val C Γ .uint) (state : Solidity.State C Γ) :
    (Solidity.Val.unop .toInt rfl rfl a).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok v => .ok (toModel ⟨true, bits⟩
          (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ v))) := by
  rw [Solidity.Val.evalT]
  generalize h : a.evalT state = result
  cases result with
  | error why => rfl
  | ok v =>
    have cast := carrierSign_toInt bits (ofModel (D := D) ⟨false, bits⟩ v)
    rw [toModel_ofModel] at cast
    change Solidity.TRes.ofOpt (Solidity.UnOp.evalT .toInt rfl v) = _
    rw [cast]
    rfl

theorem carrierSign_toUint_modelRun {D : Source.Layout} {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (bits : Nat) (a : Solidity.Val C Γ .int) (state : Solidity.State C Γ) :
    (Solidity.Val.unop .toUint rfl rfl a).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok v => .ok (toModel ⟨false, bits⟩
          (carrierSignValue false (ofModel (D := D) ⟨true, bits⟩ v))) := by
  rw [Solidity.Val.evalT]
  generalize h : a.evalT state = result
  cases result with
  | error why => rfl
  | ok v =>
    have cast := carrierSign_toUint bits (ofModel (D := D) ⟨true, bits⟩ v)
    rw [toModel_ofModel] at cast
    change Solidity.TRes.ofOpt (Solidity.UnOp.evalT .toUint rfl v) = _
    rw [cast]
    rfl

/-- Actual intrinsically typed model Boolean operation, not a surrogate truth
function. Child failures keep their original model outcome. -/
def Logical.modelExpr {C : Solidity.Contract} {Γ : Solidity.Ctx} (op : Logical)
    (a b : Solidity.Val C Γ .bool) : Solidity.Val C Γ .bool :=
  .binop op.toModel (by cases op <;> rfl) (by cases op <;> rfl) a b

/-- Model short-circuit dispatch uses the same Boolean choice. This endpoint
makes no assumption equating arbitrary Source/model children or their states. -/
theorem Logical.modelExpr_run {C : Solidity.Contract} {Γ : Solidity.Ctx} (op : Logical)
    (a b : Solidity.Val C Γ .bool) (state : Solidity.State C Γ) :
    (op.modelExpr a b).evalT state =
      match a.evalT state with
      | .error why => .error why
      | .ok value => if op.short value then .ok value else b.evalT state := by
  cases op <;> simp only [Logical.modelExpr, Logical.toModel, Solidity.Val.evalT]
  all_goals
    generalize ha : a.evalT state = result
    cases result with
    | error why => rfl
    | ok value =>
      cases value <;> first | rfl | skip
      generalize hb : b.evalT state = result
      cases result with
      | error why => rfl
      | ok value => cases value <;> rfl

/-- Actual model word negation: unsigned wrapping subtraction from zero,
with the existing signed cast composition when the carrier is signed. -/
def uncheckedNegationModel (t : Integer) (v : t.prim.Denote) : Option t.prim.Denote := by
  cases t with
  | mk signed bits =>
    cases signed
    · exact WrappingArithmetic.sub.evalModel ⟨0, by decide⟩ v
    · exact WrappingArithmetic.sub.evalSigned ⟨0, by decide⟩ v

/-- Native unchecked negation and actual model word negation always return
the same full carrier. This is not metadata-width wrapping or raw-mode dispatch. -/
theorem uncheckedNegation_agrees {D : Source.Layout} (t : Integer)
    (v : Value D (.integer t)) :
    ∃ w : t.prim.Denote, uncheckedNegationModel t (toModel t v) = some w ∧
      Source.unaryVal false .neg v = .ok (ofModel t w) := by
  cases t with
  | mk signed bits =>
    cases signed with
    | false =>
      cases v with
      | int x hx =>
        obtain ⟨w, hm, hs⟩ := unsignedWrapping_agrees .sub bits
          (ofModel (D := D) ⟨false, bits⟩ ⟨0, by decide⟩) (.int x hx)
        rw [toModel_ofModel] at hm
        refine ⟨w, hm, ?_⟩
        change Source.intRes (Integer.carrier ⟨false, bits⟩) false (-x) = _
        change Source.intRes (Integer.carrier ⟨false, bits⟩) false (0 - x) = _ at hs
        simpa only [Int.zero_sub] using hs
      | memRef h _ => cases h
      | storRef h _ => cases h
      | cdRef h _ _ => cases h
    | true =>
      cases v with
      | int x hx =>
        obtain ⟨w, hm, hs⟩ := signedWrapping_agrees .sub bits
          (ofModel (D := D) ⟨true, bits⟩ ⟨0, by decide⟩) (.int x hx)
        rw [toModel_ofModel] at hm
        refine ⟨w, hm, ?_⟩
        change Source.intRes (Integer.carrier ⟨true, bits⟩) false (-x) = _
        change Source.intRes (Integer.carrier ⟨true, bits⟩) false (0 - x) = _ at hs
        simpa only [Int.zero_sub] using hs
      | memRef h _ => cases h
      | storRef h _ => cases h
      | cdRef h _ _ => cases h

/-- Actual model word complement agrees with native Source bit-not at every
metadata width and checkedness, without requiring the operand to fit metadata. -/
theorem unsignedComplement_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (v : Value D (.integer ⟨false, bits⟩)) :
    ∃ w : Solidity.PrimTy.uint.Denote,
      Solidity.UnOp.evalT .bnot rfl (toModel ⟨false, bits⟩ v) = some w ∧
      Source.unaryVal checked .bitNot v = .ok (ofModel ⟨false, bits⟩ w) := by
  cases v with
  | int x hx =>
    have wrap : (Integer.carrier ⟨false, bits⟩).wrap (Source.Int.bitNot x) =
        Solidity.Semantics.uintBound - 1 - x := by
      change 0 ≤ x ∧ x ≤ ((2^256-1 : Nat) : Int) at hx
      change (-x-1) % Solidity.Semantics.uintBound = _
      rw [← Int.add_emod_left Solidity.Semantics.uintBound (-x-1)]
      have h : Solidity.Semantics.uintBound + (-x-1) =
          Solidity.Semantics.uintBound-1-x := by omega
      rw [h]
      apply Int.emod_eq_of_lt <;> unfold Solidity.Semantics.uintBound <;> omega
    let value : Value D (.integer ⟨false, bits⟩) :=
      Source.intWrap (Integer.carrier ⟨false, bits⟩) (Source.Int.bitNot x)
    refine ⟨toModel ⟨false, bits⟩ value, ?_, ?_⟩
    · have range := (carrier_range_iff ⟨false, bits⟩ _).mpr
        ((Integer.carrier ⟨false, bits⟩).wrap_mem (Source.Int.bitNot x))
      rw [wrap] at range
      change Solidity.PrimTy.uint.ofInt? (Solidity.Semantics.uintBound-1-x) = _
      rw [show Solidity.PrimTy.uint.ofInt? (Solidity.Semantics.uintBound-1-x) =
        some ⟨_, range⟩ from dif_pos range]
      congr 1
      exact Subtype.ext wrap.symm
    · rw [ofModel_toModel]
      rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual model signed word complement through the unsigned word operations. -/
def signedComplementModel (a : Solidity.PrimTy.int.Denote) :
    Option Solidity.PrimTy.int.Denote := do
  let x ← Solidity.UnOp.evalT .toUint rfl a
  let y ← Solidity.UnOp.evalT .bnot rfl x
  Solidity.UnOp.evalT .toInt rfl y

/-- Unsigned reduction before complement preserves the resulting signed word. -/
theorem signedComplement_word (bits : Nat) (x : Int) :
    (Integer.carrier ⟨true, bits⟩).wrap
      ((Integer.carrier ⟨false, bits⟩).wrap
        (Source.Int.bitNot ((Integer.carrier ⟨false, bits⟩).wrap x))) =
      (Integer.carrier ⟨true, bits⟩).wrap (Source.Int.bitNot x) := by
  have modEq : Source.Int.bitNot (x % Solidity.Semantics.uintBound) %
      Solidity.Semantics.uintBound = Source.Int.bitNot x % Solidity.Semantics.uintBound := by
    have h := Int.sub_emod (-1) (x % Solidity.Semantics.uintBound) Solidity.Semantics.uintBound
    rw [Int.emod_emod] at h
    rw [← Int.sub_emod] at h
    simpa only [Source.Int.bitNot, show ∀ y : Int, -y - 1 = -1 - y by omega] using h
  simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits, Source.bitsHi,
    Bool.false_eq_true, false_and, if_false, true_and, if_true, Int.emod_emod]
  unfold Solidity.Semantics.uintBound at modEq
  rw [modEq]

/-- Signed complement uses actual casts and model bit-not and agrees with
native Source for all metadata widths, signed carrier values and checkedness. -/
theorem signedComplement_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨true, bits⟩)) :
    ∃ v : Solidity.PrimTy.int.Denote,
      signedComplementModel (toModel ⟨true, bits⟩ a) = some v ∧
      Source.unaryVal checked .bitNot a = .ok (ofModel ⟨true, bits⟩ v) := by
  obtain ⟨w, hw, hs⟩ := unsignedComplement_agrees bits checked (carrierSignValue false a)
  refine ⟨toModel ⟨true, bits⟩ (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ w)), ?_, ?_⟩
  · unfold signedComplementModel
    rw [carrierSign_toUint bits a]
    change (Solidity.UnOp.evalT .bnot rfl _).bind _ = _
    rw [hw]
    change Solidity.UnOp.evalT .toInt rfl w = _
    have h := carrierSign_toInt (D := D) bits (ofModel ⟨false, bits⟩ w)
    rw [toModel_ofModel] at h
    exact h
  · rw [ofModel_toModel]
    cases a with
    | int x hx =>
      change Except.ok (Source.intWrap (Integer.carrier ⟨false, bits⟩)
        (Source.Int.bitNot ((Integer.carrier ⟨false, bits⟩).wrap x))) =
          Except.ok (ofModel ⟨false, bits⟩ w) at hs
      have value := Except.ok.inj hs
      rw [← value]
      change Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩) (Source.Int.bitNot x)) =
        Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩)
          ((Integer.carrier ⟨false, bits⟩).wrap
            (Source.Int.bitNot ((Integer.carrier ⟨false, bits⟩).wrap x))))
      simp only [Source.intWrap, signedComplement_word]
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h

/-- The actual model operator corresponding to each typed comparison family. -/
def Comparison.toModel : Comparison → Solidity.BinOp
  | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge | .eq => .eqB | .ne => .neB

theorem Comparison.model_accepts (op : Comparison) (t : Integer) :
    op.toModel.accepts t.prim = true := by
  cases t with | mk signed bits => cases signed <;> cases op <;> rfl

theorem Comparison.model_result (op : Comparison) (t : Integer) :
    op.toModel.ret t.prim = .bool := by cases op <;> rfl

/-- Actual model operation, with its intrinsic Boolean result transported. -/
def Comparison.evalModel (op : Comparison) (t : Integer) (a b : t.prim.Denote) : Option Bool :=
  cast (congrArg (fun p : Solidity.PrimTy => Option p.Denote) (op.model_result t))
    (op.toModel.evalT (op.model_accepts t) a b)

/-- Both actual endpoints return exactly the same Boolean for every carrier
value. Metadata widths impose no operand-range or spelling premise. -/
theorem comparison_agrees {D : Source.Layout} (op : Comparison) (t : Integer)
    (a b : Value D (.integer t)) :
    ∃ value : Bool, Source.cmpVal op.toSource a b = .ok value ∧
      op.evalModel t (toModel t a) (toModel t b) = some value := by
  cases a with
  | int x hx =>
    cases b with
    | int y hy =>
      cases t with
      | mk signed bits =>
        cases signed <;> cases op <;> refine ⟨_, rfl, ?_⟩ <;>
          first | rfl | exact congrArg some (decide_not (p := x = y)).symm
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- The comparison family also constructs an actual intrinsically typed model expression. -/
def Comparison.modelExpr {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (op : Comparison) (t : Integer) (a b : Solidity.Val C Γ t.prim) : Solidity.Val C Γ .bool :=
  .binop op.toModel (op.model_accepts t) (op.model_result t) a b

/-- Actual model expression evaluation, including either operand's error.
This does not assert correspondence of arbitrary Source/model operand effects. -/
theorem Comparison.modelExpr_run {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (op : Comparison) (t : Integer) (a b : Solidity.Val C Γ t.prim)
    (state : Solidity.State C Γ) :
    (op.modelExpr t a b).evalT state = (do
      let x ← a.evalT state
      let y ← b.evalT state
      Solidity.TRes.ofOpt (op.evalModel t x y)) := by
  cases op <;> rfl

/-- Integer bitwise operations, separate from arithmetic and comparisons. -/
inductive Bitwise where
  | and | or | xor

def Bitwise.toInteger : Bitwise → IntegerOp
  | .and => .bitAnd | .or => .bitOr | .xor => .bitXor

def Bitwise.raw : Bitwise → Nat → Nat → Nat
  | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)

/-- Actual model unsigned operators, retaining their intrinsic value types. -/
def Bitwise.evalModel : Bitwise → Solidity.PrimTy.uint.Denote →
    Solidity.PrimTy.uint.Denote → Option Solidity.PrimTy.uint.Denote
  | .and => Solidity.BinOp.evalT .band rfl
  | .or => Solidity.BinOp.evalT .bor rfl
  | .xor => Solidity.BinOp.evalT .bxor rfl

def Bitwise.toModel : Bitwise → Solidity.BinOp
  | .and => .band | .or => .bor | .xor => .bxor

/-- Expose the actual model arithmetic step without unfolding bitwise recursion. -/
theorem Bitwise.eval_step (op : Bitwise) (a b : Solidity.PrimTy.uint.Denote) :
    op.evalModel a b = (op.toModel.arithInt a.val b.val).bind Solidity.PrimTy.uint.ofInt? := by
  cases op <;> rfl

theorem Bitwise.arithmetic_nat (op : Bitwise) (x y : Nat) :
    op.toModel.arithInt (x : Int) (y : Int) = some (op.raw x y : Int) := by
  cases op <;> exact congrArg some (Solidity.Semantics.uintBitwise_natCast _ x y)

/-- Bitwise results retain the bound already supplied by their input words. -/
theorem Bitwise.raw_lt (op : Bitwise) {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n) :
    op.raw x y < 2^n := by
  cases op with
  | and => exact Nat.and_lt_two_pow x hy
  | or => exact Nat.or_lt_two_pow hx hy
  | xor => exact Nat.xor_lt_two_pow hx hy

/-- Convert an intrinsic unsigned upper bound without expanding a word-sized numeral. -/
theorem Bitwise.nat_lt_of_upper {n x : Nat} (h : (x : Int) ≤ ((2^n-1 : Nat) : Int)) :
    x < 2^n := by
  have positive := Nat.two_pow_pos n
  omega

/-- Exact native Source step on nonnegative carrier operands. -/
theorem Bitwise.source_nat {D : Source.Layout} (op : Bitwise) (bits : Nat) (checked : Bool)
    (x y : Nat)
    (hx : (Integer.carrier ⟨false, bits⟩).lo ≤ (x : Int) ∧ (x : Int) ≤ (Integer.carrier ⟨false, bits⟩).hi)
    (hy : (Integer.carrier ⟨false, bits⟩).lo ≤ (y : Int) ∧ (y : Int) ≤ (Integer.carrier ⟨false, bits⟩).hi) :
    Source.binVal checked op.toInteger.toSource (.int x hx : Value D (.integer ⟨false, bits⟩)) (.int y hy) =
      .ok (Source.intWrap (Integer.carrier ⟨false, bits⟩) (op.raw x y : Int)) := by
  cases op <;> rfl

/-- A model range conversion at an abstract integer avoids unfolding its expression. -/
theorem Bitwise.ofInt_run (z : Int) (h : Solidity.PrimTy.uint.inRange z = true) :
    Solidity.PrimTy.uint.ofInt? z = some ⟨z, h⟩ := by
  simp only [Solidity.PrimTy.ofInt?, dif_pos h]

/-- An abstract arithmetic-result equation suffices for actual model execution. -/
theorem Bitwise.word_of_arithmetic (op : Bitwise) (x y : Solidity.PrimTy.uint.Denote)
    (z : Int) (h : Solidity.PrimTy.uint.inRange z = true)
    (computed : op.toModel.arithInt x.val y.val = some z) :
    op.evalModel x y = some ⟨z, h⟩ := by
  rw [Bitwise.eval_step, computed]
  simpa only [Option.bind_some] using Bitwise.ofInt_run z h

/-- Model bitwise execution at intrinsic natural-number carriers. -/
theorem Bitwise.word_nat (op : Bitwise) (x y : Nat)
    (hx : Solidity.PrimTy.uint.inRange (x : Int) = true)
    (hy : Solidity.PrimTy.uint.inRange (y : Int) = true)
    (hr : Solidity.PrimTy.uint.inRange (op.raw x y : Int) = true) :
    op.evalModel ⟨(x : Int), hx⟩ ⟨(y : Int), hy⟩ = some ⟨(op.raw x y : Int), hr⟩ := by
  exact Bitwise.word_of_arithmetic op ⟨(x : Int), hx⟩ ⟨(y : Int), hy⟩
    (op.raw x y : Int) hr (Bitwise.arithmetic_nat op x y)

/-- Natural-operand form of the intrinsic unsigned bitwise bridge. -/
theorem Bitwise.agrees_nat {D : Source.Layout} (op : Bitwise) (bits : Nat) (checked : Bool)
    (x y : Nat)
    (hx : (Integer.carrier ⟨false, bits⟩).lo ≤ (x : Int) ∧ (x : Int) ≤ (Integer.carrier ⟨false, bits⟩).hi)
    (hy : (Integer.carrier ⟨false, bits⟩).lo ≤ (y : Int) ∧ (y : Int) ≤ (Integer.carrier ⟨false, bits⟩).hi) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      op.evalModel (ModelWidthV2.toModel (D := D) ⟨false, bits⟩ (.int x hx))
        (ModelWidthV2.toModel (D := D) ⟨false, bits⟩ (.int y hy)) = some v ∧
      Source.binVal checked op.toInteger.toSource (.int x hx : Value D (.integer ⟨false, bits⟩)) (.int y hy) =
        .ok (ofModel ⟨false, bits⟩ v) := by
  have left : x < 2^256 := Bitwise.nat_lt_of_upper hx.2
  have right : y < 2^256 := Bitwise.nat_lt_of_upper hy.2
  have bound := op.raw_lt left right
  have sourceRange : (Integer.carrier ⟨false, bits⟩).lo ≤ (op.raw x y : Int) ∧
      (op.raw x y : Int) ≤ (Integer.carrier ⟨false, bits⟩).hi :=
    ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_pred_of_lt bound)⟩
  have range := (carrier_range_iff ⟨false, bits⟩ (op.raw x y : Int)).mpr sourceRange
  change Solidity.PrimTy.uint.inRange (op.raw x y : Int) = true at range
  refine ⟨⟨(op.raw x y : Int), range⟩, ?_, ?_⟩
  · exact Bitwise.word_nat op x y _ _ range
  · have wrapped := carrier_wrap_of_range ⟨false, bits⟩ (op.raw x y : Int)
      ((carrier_range_iff ⟨false, bits⟩ _).mp range)
    rw [Bitwise.source_nat]
    simp only [Source.intWrap, wrapped]
    rfl

/-- Actual unsigned AND/OR/XOR agree with native Source at every metadata
width and checkedness. Result success and range are derived, not premises. -/
theorem unsignedBitwise_agrees {D : Source.Layout} (op : Bitwise) (bits : Nat)
    (checked : Bool) (a b : Value D (.integer ⟨false, bits⟩)) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      op.evalModel (toModel ⟨false, bits⟩ a) (toModel ⟨false, bits⟩ b) = some v ∧
      Source.binVal checked op.toInteger.toSource a b = .ok (ofModel ⟨false, bits⟩ v) := by
  cases a with
  | int x hx =>
    cases x with
    | negSucc x => have h : 0 ≤ Int.negSucc x := hx.1; omega
    | ofNat x =>
      cases b with
      | int y hy =>
        cases y with
        | negSucc y => have h : 0 ≤ Int.negSucc y := hy.1; omega
        | ofNat y => exact Bitwise.agrees_nat op bits checked x y hx hy
      | memRef h _ => cases h
      | storRef h _ => cases h
      | cdRef h _ _ => cases h
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Metadata range test on an existing full carrier, with Nat subtraction at
signed width zero. This never narrows or replaces the input value. -/
def Integer.fits {D : Source.Layout} (t : Integer) (v : Value D (.integer t)) : Bool := by
  cases v with
  | int n _ => exact decide (Source.bitsLo t.signed t.bits ≤ n ∧ n ≤ Source.bitsHi t.signed t.bits)
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Unsigned callers already have the lower bound intrinsically; the metadata
check is exactly the upper-bound comparison, without a new input premise. -/
theorem Integer.fits_unsigned {D : Source.Layout} (bits : Nat) (n : Int)
    (range : (Integer.carrier ⟨false, bits⟩).lo ≤ n ∧ n ≤ (Integer.carrier ⟨false, bits⟩).hi) :
    Integer.fits (D := D) ⟨false, bits⟩ (.int n range) =
      decide (n ≤ Source.bitsHi false bits) := by
  have lower : (0 : Int) ≤ n := range.1
  simp only [Integer.fits, Source.bitsLo, Bool.false_eq_true, if_false, lower, true_and]

/-- Actual model left shift on unsigned carriers. Metadata is not a mask. -/
def unsignedShiftLeftModel (a k : Solidity.PrimTy.uint.Denote) :
    Option Solidity.PrimTy.uint.Denote := Solidity.BinOp.evalT .shl rfl a k

/-- Unsigned full-carrier left shift agrees for every intrinsic model amount.
This does not classify arbitrary Source constant amounts or raw width casts. -/
theorem unsignedShiftLeft_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Solidity.PrimTy.uint.Denote) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      unsignedShiftLeftModel (toModel ⟨false, bits⟩ a) k = some v ∧
      Source.shiftVal checked .shl k.val.toNat a = .ok (ofModel ⟨false, bits⟩ v) := by
  cases a with
  | int x hx =>
    have nonneg : 0 ≤ k.val := (of_decide_eq_true k.property).1
    by_cases small : k.val < 256
    · have smallNat : ¬ k.val.toNat ≥ 256 := by omega
      obtain ⟨v, hm, hs⟩ := intRes_unsigned_wrapping (D := D) bits (x * 2 ^ k.val.toNat)
      refine ⟨v, ?_, ?_⟩
      · simpa only [unsignedShiftLeftModel, Solidity.BinOp.evalT,
          Solidity.BinOp.evalNum, Solidity.BinOp.arithInt, if_pos small,
          Option.bind_some] using hm
      · rw [intRes_unchecked] at hs
        simpa only [Source.shiftVal, Ty.erase, Integer.carrier, Source.IntTy.bits,
          if_neg smallNat] using hs
    · have largeNat : k.val.toNat ≥ 256 := by omega
      obtain ⟨v, hm, hs⟩ := intRes_unsigned_wrapping (D := D) bits 0
      refine ⟨v, ?_, ?_⟩
      · simpa only [unsignedShiftLeftModel, Solidity.BinOp.evalT,
          Solidity.BinOp.evalNum, Solidity.BinOp.arithInt, if_neg small,
          Option.bind_some, Int.zero_emod] using hm
      · rw [intRes_unchecked] at hs
        simpa only [Source.shiftVal, Ty.erase, Integer.carrier, Source.IntTy.bits,
          if_pos largeNat] using hs
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual Source amount extraction agrees with total unsigned carrier transport. -/
theorem unsignedCarrier_amount {D : Source.Layout} (bits : Nat)
    (v : Value D (.integer ⟨false, bits⟩)) :
    (Source.RVal.val v).amount = .ok (toModel ⟨false, bits⟩ v).val.toNat := by
  cases v with
  | int n h => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Total shift-count encoding: all counts at least256 have the same left-shift
behavior. This is operation-specific, not numeric carrier transport. -/
def leftShiftAmount (k : Nat) : Solidity.PrimTy.uint.Denote :=
  ⟨(min k 256 : Nat), by
    change decide (0 ≤ ((min k 256 : Nat) : Int) ∧
      ((min k 256 : Nat) : Int) < Solidity.Semantics.uintBound) = true
    apply decide_eq_true
    have bound : ((min k 256 : Nat) : Int) ≤ 256 := Int.ofNat_le.mpr (Nat.min_le_right k 256)
    have upper : (256 : Int) < Solidity.Semantics.uintBound := by decide
    constructor
    · exact Int.natCast_nonneg _
    · omega⟩

/-- Encoding arbitrary natural counts preserves the frozen Source left shift,
including counts larger than the256-bit carrier range. -/
theorem unsignedShiftLeft_count {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Nat) :
    Source.shiftVal checked .shl (leftShiftAmount k).val.toNat a =
      Source.shiftVal checked .shl k a := by
  cases a with
  | int x hx =>
    change Source.shiftVal checked .shl (min k 256) (.int x hx) = _
    by_cases h : k < 256
    · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    · have large : 256 ≤ k := by omega
      simp only [Nat.min_eq_right large, Source.shiftVal, Ty.erase, Integer.carrier,
        Source.IntTy.bits, Nat.le_refl, large, if_true]
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual model left shift agrees for every natural Source count, without a
count-range premise. Independent child/constant evaluation remains separate. -/
theorem unsignedShiftLeft_nat_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Nat) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      unsignedShiftLeftModel (toModel ⟨false, bits⟩ a) (leftShiftAmount k) = some v ∧
      Source.shiftVal checked .shl k a = .ok (ofModel ⟨false, bits⟩ v) := by
  obtain ⟨v, hm, hs⟩ := unsignedShiftLeft_agrees bits checked a (leftShiftAmount k)
  exact ⟨v, hm, (unsignedShiftLeft_count bits checked a k).symm.trans hs⟩

/-- Actual model right shift on unsigned carriers. -/
def unsignedShiftRightModel (a k : Solidity.PrimTy.uint.Denote) :
    Option Solidity.PrimTy.uint.Denote := Solidity.BinOp.evalT .shr rfl a k

/-- Unsigned right shift agrees at full carrier width, for every intrinsic
unsigned amount and arbitrary metadata. Success is derived from carrier bounds. -/
theorem unsignedShiftRight_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Solidity.PrimTy.uint.Denote) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      unsignedShiftRightModel (toModel ⟨false, bits⟩ a) k = some v ∧
      Source.shiftVal checked .shr k.val.toNat a = .ok (ofModel ⟨false, bits⟩ v) := by
  cases a with
  | int x hx =>
    let t : Integer := ⟨false, bits⟩
    have nonneg : 0 ≤ x := hx.1
    have amountNonneg : 0 ≤ k.val := (of_decide_eq_true k.property).1
    have wrapped : Source.wrapBits false 256 x = x := carrier_wrap_of_range t x hx
    by_cases small : k.val < 256
    · have smallNat : ¬ k.val.toNat ≥ 256 := by omega
      have lower : 0 ≤ x / 2^k.val.toNat := Int.ediv_nonneg nonneg (Int.pow_nonneg (by decide))
      have upper := Int.ediv_le_self (2^k.val.toNat) nonneg
      have range : t.carrier.lo ≤ x / 2^k.val.toNat ∧ x / 2^k.val.toNat ≤ t.carrier.hi :=
        ⟨lower, Int.le_trans upper hx.2⟩
      let w : Value D (.integer t) := .int (x / 2^k.val.toNat) range
      refine ⟨toModel t w, ?_, ?_⟩
      · have hr := (carrier_range_iff t (x / 2^k.val.toNat)).mpr range
        change Solidity.PrimTy.uint.inRange (x / 2^k.val.toNat) = true at hr
        change (Solidity.BinOp.arithInt .shr x k.val).bind Solidity.PrimTy.uint.ofInt? = _
        simp only [Solidity.BinOp.arithInt, if_pos small, Option.bind_some,
          Solidity.PrimTy.ofInt?, dif_pos hr]
        rfl
      · rw [ofModel_toModel]
        change Except.ok (Source.intWrap t.carrier
          (if k.val.toNat ≥ 256 then 0 else ((Source.wrapBits false 256 x).toNat / 2^k.val.toNat : Nat))) = _
        rw [wrapped]
        simp only [if_neg smallNat, Int.natCast_ediv, Int.toNat_of_nonneg nonneg, Int.natCast_pow]
        change Except.ok (Source.intWrap t.carrier (x / 2^k.val.toNat)) = Except.ok w
        simp only [Source.intWrap, carrier_wrap_of_range t _ range]
        rfl
    · have largeNat : k.val.toNat ≥ 256 := by omega
      have notneg : ¬ x < 0 := by omega
      let w : Value D (.integer t) := Source.intWrap t.carrier 0
      refine ⟨toModel t w, ?_, ?_⟩
      · change (Solidity.BinOp.arithInt .shr x k.val).bind Solidity.PrimTy.uint.ofInt? = _
        simp only [Solidity.BinOp.arithInt, if_neg small, if_neg notneg, Option.bind_some]
        rfl
      · rw [ofModel_toModel]
        change Except.ok (Source.intWrap t.carrier
          (if k.val.toNat ≥ 256 then 0 else ((Source.wrapBits false 256 x).toNat / 2^k.val.toNat : Nat))) = _
        simp only [if_pos largeNat]
        rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- The arithmetic and logical spellings coincide on the full unsigned carrier,
for every natural count. This does not identify the signed operations. -/
theorem unsignedShiftRight_spelling {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Nat) :
    Source.shiftVal checked .sar k a = Source.shiftVal checked .shr k a := by
  cases a with
  | int x hx => rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual model right shift agrees with the Source arithmetic-shift spelling
on unsigned carriers, without a metadata-fit or operation-success premise. -/
theorem unsignedShiftRight_sar_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Solidity.PrimTy.uint.Denote) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      unsignedShiftRightModel (toModel ⟨false, bits⟩ a) k = some v ∧
      Source.shiftVal checked .sar k.val.toNat a = .ok (ofModel ⟨false, bits⟩ v) := by
  obtain ⟨v, hm, hs⟩ := unsignedShiftRight_agrees bits checked a k
  exact ⟨v, hm, (unsignedShiftRight_spelling bits checked a k.val.toNat).trans hs⟩

/-- Operation-specific unsigned right-shift count encoding, not numeric transport. -/
def rightShiftAmount (k : Nat) : Solidity.PrimTy.uint.Denote := leftShiftAmount k

/-- Encoding arbitrary natural counts preserves the frozen Source unsigned arithmetic right shift,
including counts larger than the256-bit carrier range. -/
theorem unsignedShiftRight_sar_count {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Nat) :
    Source.shiftVal checked .sar (rightShiftAmount k).val.toNat a =
      Source.shiftVal checked .sar k a := by
  cases a with
  | int x hx =>
    change Source.shiftVal checked .sar (min k 256) (.int x hx) = _
    by_cases h : k < 256
    · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    · have large : 256 ≤ k := by omega
      simp only [Nat.min_eq_right large, Source.shiftVal, Ty.erase, Integer.carrier,
        Source.IntTy.bits, Bool.false_eq_true, false_and, if_false, Nat.le_refl, large, if_true]
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual model unsigned arithmetic right shift agrees for every natural Source count, without a
count-range premise. Independent child/constant evaluation remains separate. -/
theorem unsignedShiftRight_sar_nat_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨false, bits⟩)) (k : Nat) :
    ∃ v : Solidity.PrimTy.uint.Denote,
      unsignedShiftRightModel (toModel ⟨false, bits⟩ a) (rightShiftAmount k) = some v ∧
      Source.shiftVal checked .sar k a = .ok (ofModel ⟨false, bits⟩ v) := by
  obtain ⟨v, hm, hs⟩ := unsignedShiftRight_sar_agrees bits checked a (rightShiftAmount k)
  exact ⟨v, hm, (unsignedShiftRight_sar_count bits checked a k).symm.trans hs⟩

/-- Operation-specific signed shift count. Saturation avoids interpreting large
unsigned counts as negative signed counts; this is not numeric transport. -/
def signedShiftAmount (k : Nat) : Solidity.PrimTy.int.Denote :=
  ⟨(min k 256 : Nat), by
    apply (carrier_range_iff ⟨true, 0⟩ _).mpr
    have lower : (Integer.carrier ⟨true, 0⟩).lo ≤ 0 := by decide
    have upper : 256 ≤ (Integer.carrier ⟨true, 0⟩).hi := by decide
    have nonneg := Int.natCast_nonneg (min k 256)
    have bound := Int.ofNat_le.mpr (Nat.min_le_right k 256)
    constructor <;> omega⟩

/-- Actual signed model arithmetic right shift after total natural-count encoding. -/
def signedShiftRightModel (a : Solidity.PrimTy.int.Denote) (k : Nat) :
    Option Solidity.PrimTy.int.Denote :=
  Solidity.BinOp.evalT .shr rfl a (signedShiftAmount k)

/-- Every natural Source count agrees with the actual signed model operation.
This does not assert that a raw producer inserts this count encoding. -/
theorem signedShiftRight_nat_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨true, bits⟩)) (k : Nat) :
    ∃ v : Solidity.PrimTy.int.Denote,
      signedShiftRightModel (toModel ⟨true, bits⟩ a) k = some v ∧
      Source.shiftVal checked .sar k a = .ok (ofModel ⟨true, bits⟩ v) := by
  cases a with
  | int x hx =>
    let t : Integer := ⟨true, bits⟩
    let n : Int := if k ≥ 256 then (if x < 0 then -1 else 0) else x / 2^k
    have zeroRange : t.carrier.lo ≤ 0 ∧ 0 ≤ t.carrier.hi := by
      change (Integer.carrier ⟨true, 0⟩).lo ≤ 0 ∧ 0 ≤ (Integer.carrier ⟨true, 0⟩).hi
      decide
    have minusRange : t.carrier.lo ≤ -1 ∧ -1 ≤ t.carrier.hi := by
      change (Integer.carrier ⟨true, 0⟩).lo ≤ -1 ∧ -1 ≤ (Integer.carrier ⟨true, 0⟩).hi
      decide
    have range : t.carrier.lo ≤ n ∧ n ≤ t.carrier.hi := by
      dsimp only [n]
      split
      · split <;> assumption
      · have positive : (0 : Int) < 2^k := Int.pow_pos (by decide)
        by_cases nonneg : 0 ≤ x
        · have lo := Int.ediv_nonneg nonneg (Int.le_of_lt positive)
          have hi := Int.ediv_le_self (2^k) nonneg
          exact ⟨Int.le_trans zeroRange.1 lo, Int.le_trans hi hx.2⟩
        · have nonpos : x ≤ 0 := by omega
          have lo := Int.self_le_ediv_of_nonpos_of_nonneg nonpos (Int.le_of_lt positive)
          have hi := Int.ediv_nonpos_of_nonpos_of_neg nonpos positive
          exact ⟨Int.le_trans hx.1 lo, Int.le_trans hi zeroRange.2⟩
    have arithmetic : Solidity.BinOp.arithInt .shr x (signedShiftAmount k).val = some n := by
      change some (if ((min k 256 : Nat) : Int) < 256 then x / 2^(min k 256)
        else if x < 0 then -1 else 0) = some n
      by_cases small : k < 256
      · have minEq : min k 256 = k := Nat.min_eq_left (Nat.le_of_lt small)
        have smallInt : (k : Int) < 256 := by omega
        have notLarge : ¬ k ≥ 256 := by omega
        simp only [minEq, smallInt, if_true, n, notLarge, if_false]
      · have large : 256 ≤ k := by omega
        simp only [Nat.min_eq_right large, n, large, if_true]
        rfl
    let w : Value D (.integer t) := .int n range
    refine ⟨toModel t w, ?_, ?_⟩
    · have hr := (carrier_range_iff t n).mpr range
      change Solidity.PrimTy.int.inRange n = true at hr
      change (Solidity.BinOp.arithInt .shr x (signedShiftAmount k).val).bind Solidity.PrimTy.int.ofInt? = _
      rw [arithmetic]
      simp only [Option.bind_some, Solidity.PrimTy.ofInt?, dif_pos hr]
      rfl
    · rw [ofModel_toModel]
      change Except.ok (Source.intWrap t.carrier
        (if k ≥ 256 then (if x < 0 then -1 else 0) else x / ((2^k : Nat) : Int))) = _
      simp only [Int.natCast_pow]
      change Except.ok (Source.intWrap t.carrier n) = Except.ok w
      simp only [Source.intWrap, carrier_wrap_of_range t n range]
      rfl
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h
/-- Actual model signed left shift through unsigned word shift and sign casts.
Natural count encoding is operation-specific, not numeric transport. -/
def signedShiftLeftModel (a : Solidity.PrimTy.int.Denote) (k : Nat) :
    Option Solidity.PrimTy.int.Denote := do
  let x ← Solidity.UnOp.evalT .toUint rfl a
  let y ← unsignedShiftLeftModel x (leftShiftAmount k)
  Solidity.UnOp.evalT .toInt rfl y

/-- Unsigned reduction before left shift preserves the resulting signed word. -/
theorem signedShiftLeft_word (bits : Nat) (x : Int) (k : Nat) :
    (Integer.carrier ⟨true, bits⟩).wrap
      ((Integer.carrier ⟨false, bits⟩).wrap
        (if k ≥ 256 then 0 else (Integer.carrier ⟨false, bits⟩).wrap x * 2^k)) =
      (Integer.carrier ⟨true, bits⟩).wrap (if k ≥ 256 then 0 else x * 2^k) := by
  by_cases large : k ≥ 256
  · simp only [if_pos large]
    rfl
  · simp only [if_neg large]
    have left := Int.mul_emod (x % Solidity.Semantics.uintBound) (2^k) Solidity.Semantics.uintBound
    have right := Int.mul_emod x (2^k) Solidity.Semantics.uintBound
    rw [Int.emod_emod] at left
    have residue := left.trans right.symm
    simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits, Source.bitsHi,
      Bool.false_eq_true, false_and, if_false, true_and, if_true, Int.emod_emod]
    unfold Solidity.Semantics.uintBound at residue
    rw [residue]

/-- Cast/unsigned-shift/cast agrees with native signed Source left shift for
all metadata, carriers, checkedness and natural counts. No raw-mode selection. -/
theorem signedShiftLeft_nat_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨true, bits⟩)) (k : Nat) :
    ∃ v : Solidity.PrimTy.int.Denote,
      signedShiftLeftModel (toModel ⟨true, bits⟩ a) k = some v ∧
      Source.shiftVal checked .shl k a = .ok (ofModel ⟨true, bits⟩ v) := by
  obtain ⟨w, hw, hs⟩ := unsignedShiftLeft_nat_agrees bits checked (carrierSignValue false a) k
  refine ⟨toModel ⟨true, bits⟩ (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ w)), ?_, ?_⟩
  · unfold signedShiftLeftModel
    rw [carrierSign_toUint bits a]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hw]
    simp only [Option.bind_some]
    have h := carrierSign_toInt (D := D) bits (ofModel ⟨false, bits⟩ w)
    rw [toModel_ofModel] at h
    exact h
  · rw [ofModel_toModel]
    cases a with
    | int x hx =>
      change Except.ok (Source.intWrap (Integer.carrier ⟨false, bits⟩)
        (if k ≥ 256 then 0 else (Integer.carrier ⟨false, bits⟩).wrap x * 2^k)) =
          Except.ok (ofModel ⟨false, bits⟩ w) at hs
      have value := Except.ok.inj hs
      rw [← value]
      change Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩)
        (if k ≥ 256 then 0 else x * 2^k)) =
          Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩)
            ((Integer.carrier ⟨false, bits⟩).wrap
              (if k ≥ 256 then 0 else (Integer.carrier ⟨false, bits⟩).wrap x * 2^k)))
      simp only [Source.intWrap, signedShiftLeft_word]
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h

/-- Logical right shift of a signed carrier through actual unsigned model shift.
This differs from arithmetic right shift and makes no raw spelling claim. -/
def signedLogicalShiftRightModel (a : Solidity.PrimTy.int.Denote) (k : Nat) :
    Option Solidity.PrimTy.int.Denote := do
  let x ← Solidity.UnOp.evalT .toUint rfl a
  let y ← unsignedShiftRightModel x (rightShiftAmount k)
  Solidity.UnOp.evalT .toInt rfl y

/-- Unsigned reduction before logical shift and signed interpretation after it
preserve the native signed-carrier logical shift, including count zero. -/
theorem signedLogicalShiftRight_word (bits : Nat) (x : Int) (k : Nat) :
    (Integer.carrier ⟨true, bits⟩).wrap
      ((Integer.carrier ⟨false, bits⟩).wrap
        (if k ≥ 256 then 0 else
          ((((Integer.carrier ⟨false, bits⟩).wrap
            ((Integer.carrier ⟨false, bits⟩).wrap x)).toNat / 2^k : Nat) : Int))) =
      (Integer.carrier ⟨true, bits⟩).wrap
        (if k ≥ 256 then 0 else
          ((((Integer.carrier ⟨false, bits⟩).wrap x).toNat / 2^k : Nat) : Int)) := by
  simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits, Source.bitsHi,
    Bool.false_eq_true, false_and, if_false, true_and, if_true, Int.emod_emod]

/-- Actual cast/unsigned-right-shift/cast agrees with native signed Source .shr
for every metadata width, carrier, checkedness and natural count. -/
theorem signedLogicalShiftRight_nat_agrees {D : Source.Layout} (bits : Nat) (checked : Bool)
    (a : Value D (.integer ⟨true, bits⟩)) (k : Nat) :
    ∃ v : Solidity.PrimTy.int.Denote,
      signedLogicalShiftRightModel (toModel ⟨true, bits⟩ a) k = some v ∧
      Source.shiftVal checked .shr k a = .ok (ofModel ⟨true, bits⟩ v) := by
  obtain ⟨w, hw, hs⟩ := unsignedShiftRight_sar_nat_agrees bits checked (carrierSignValue false a) k
  refine ⟨toModel ⟨true, bits⟩ (carrierSignValue true (ofModel (D := D) ⟨false, bits⟩ w)), ?_, ?_⟩
  · unfold signedLogicalShiftRightModel
    rw [carrierSign_toUint bits a]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hw]
    simp only [Option.bind_some]
    have h := carrierSign_toInt (D := D) bits (ofModel ⟨false, bits⟩ w)
    rw [toModel_ofModel] at h
    exact h
  · rw [ofModel_toModel]
    cases a with
    | int x hx =>
      change Except.ok (Source.intWrap (Integer.carrier ⟨false, bits⟩)
        (if k ≥ 256 then 0 else
          ((((Integer.carrier ⟨false, bits⟩).wrap
            ((Integer.carrier ⟨false, bits⟩).wrap x)).toNat / 2^k : Nat) : Int))) =
          Except.ok (ofModel ⟨false, bits⟩ w) at hs
      have value := Except.ok.inj hs
      rw [← value]
      change Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩)
        (if k ≥ 256 then 0 else
          ((((Integer.carrier ⟨false, bits⟩).wrap x).toNat / 2^k : Nat) : Int))) =
          Except.ok (Source.intWrap (Integer.carrier ⟨true, bits⟩)
            ((Integer.carrier ⟨false, bits⟩).wrap
              (if k ≥ 256 then 0 else
                ((((Integer.carrier ⟨false, bits⟩).wrap
                  ((Integer.carrier ⟨false, bits⟩).wrap x)).toNat / 2^k : Nat) : Int))))
      simp only [Source.intWrap, signedLogicalShiftRight_word]
    | memRef h _ => cases h
    | storRef h _ => cases h
    | cdRef h _ _ => cases h

/-- A finite word complement is XOR with its all-ones mask. The bound is
internal word arithmetic, not a restriction on model metadata or callers. -/
theorem Bitwise.mask_xor {n a : Nat} (ha : a < 2^n) :
    (2^n - 1) ^^^ a = 2^n - (a + 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have high := Nat.testBit_mod_two_pow a n i
  rw [Nat.mod_eq_of_lt ha] at high
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ ha]
  cases h : decide (i < n) with
  | false =>
    have hz : a.testBit i = false := by simpa only [h, Bool.false_and] using high
    simp only [hz]; rfl
  | true => cases a.testBit i <;> rfl

/-- Negative Source integers reduce to the complement of the reduced natural
predecessor, for every word width including zero and arbitrary integer magnitude. -/
theorem Bitwise.negSucc_word (n a : Nat) :
    (Int.negSucc a % (2^n : Nat)).toNat = (2^n - 1) ^^^ (a % 2^n) := by
  have positive := Nat.two_pow_pos n
  have bound := Nat.mod_lt a positive
  rw [Bitwise.mask_xor bound]
  rw [Int.negSucc_emod a (by omega)]
  have reduced : (a : Int) % (2^n : Nat) = ((a % 2^n : Nat) : Int) := rfl
  rw [reduced]
  omega

/-- Native signed Source XOR commutes with reduction to a finite unsigned
word. This is unconditional in both integers and the reduction width. -/
theorem Bitwise.xor_word (n : Nat) (x y : Int) :
    (Source.Int.bitXor x y % (2^n : Nat)).toNat =
      (x % (2^n : Nat)).toNat ^^^ (y % (2^n : Nat)).toNat := by
  have natWord (a : Nat) : (Int.ofNat a % (2^n : Nat)).toNat = a % 2^n := rfl
  cases x <;> cases y <;>
    simp only [Source.Int.bitXor, Bitwise.negSucc_word, natWord, Nat.xor_mod_two_pow]
  · ac_rfl
  · ac_rfl
  · rename_i a b
    symm
    calc
      ((2^n - 1) ^^^ (a % 2^n)) ^^^ ((2^n - 1) ^^^ (b % 2^n)) =
          ((2^n - 1) ^^^ (2^n - 1)) ^^^ ((a % 2^n) ^^^ (b % 2^n)) := by ac_rfl
      _ = _ := by simp only [Nat.xor_self, Nat.zero_xor]

/-- Reducing both operands before native Source XOR preserves its result word;
no input range or positive-width premise is required. -/
theorem Bitwise.xor_emod (n : Nat) (x y : Int) :
    Source.Int.bitXor (x % (2^n : Nat)) (y % (2^n : Nat)) % (2^n : Nat) =
      Source.Int.bitXor x y % (2^n : Nat) := by
  have reduced := Bitwise.xor_word n (x % (2^n : Nat)) (y % (2^n : Nat))
  simp only [Int.emod_emod] at reduced
  have original := Bitwise.xor_word n x y
  have positive : (0 : Int) < (2^n : Nat) := by exact_mod_cast Nat.two_pow_pos n
  have left := Int.emod_nonneg
    (Source.Int.bitXor (x % (2^n : Nat)) (y % (2^n : Nat))) (by omega : ((2^n : Nat) : Int) ≠ 0)
  have right := Int.emod_nonneg (Source.Int.bitXor x y) (by omega : ((2^n : Nat) : Int) ≠ 0)
  omega

/-- Unsigned operand transport followed by signed result interpretation
preserves native signed-carrier XOR for all integer inputs and metadata widths. -/
theorem signedXor_word (bits : Nat) (x y : Int) :
    (Integer.carrier ⟨true, bits⟩).wrap
      (Source.Int.bitXor ((Integer.carrier ⟨false, bits⟩).wrap x)
        ((Integer.carrier ⟨false, bits⟩).wrap y)) =
      (Integer.carrier ⟨true, bits⟩).wrap (Source.Int.bitXor x y) := by
  simp only [Integer.carrier, Source.IntTy.wrap, Source.wrapBits,
    Bool.false_eq_true, false_and, if_false, Bitwise.xor_emod]

end Solidity.Source.ModelWidthV2
