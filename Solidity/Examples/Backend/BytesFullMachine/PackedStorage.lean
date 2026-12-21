import Solidity.Backend.Scalar.Typed
import Solidity.Backend.Environment.ByteConstants
import Solidity.Storage.Representation.Transport
import Solidity.Yul.Views.PackedCellUpdate

/-! Kernel controls for packed storage: nonzero offset, both residual regions,
neighboring fields, other words and the actual SSTORE/SLOAD stack protocol. -/
namespace Solidity.Examples.Backend.BytesFullMachine.PackedStorage

open Solidity.Backend Solidity.Backend.Passes.Bytes.FullMachine
open Solidity.Yul.Views
open Solidity.Backend.Passes.Bytes.FullMachine.PackedStorage

def middle : Field := ⟨1, 2, by decide, by decide⟩
def low : Field := ⟨0, 1, by decide, by decide⟩
def high : Field := ⟨3, 29, by decide, by decide⟩
def slot : Roadmap.Word := 17
def original : WordStore := fun _ => environmentWord 0xaabbccdd
def changed : WordStore := write original slot middle ⟨0x1234, by decide⟩

/-- `uint16` at byte offset one changes only its own two bytes. -/
theorem exact_word : (slots changed slot).val = 0xaa1234dd := by decide

/-- A whole-slot replacement would destroy both residual regions. -/
theorem not_whole_word : (slots changed slot).val ≠ 0x1234 := by decide

/-- The lower neighboring `uint8` is preserved. -/
theorem low_neighbor : low.findWord (slots changed slot) = low.findWord (slots original slot) :=
  other_field original slot middle low _ (Or.inr (by decide))

/-- Every byte above the packed member is preserved. -/
theorem high_neighbor : high.findWord (slots changed slot) = high.findWord (slots original slot) :=
  other_field original slot middle high _ (Or.inl (by decide))

/-- An unrelated slot retains the complete old word. -/
theorem other_slot : changed 18 = original 18 :=
  other_word original slot middle _ 18 (by decide)

/-- Numeric store keys beyond the EVM address range are also unchanged. -/
theorem unaddressable_key : changed (2^256) = original (2^256) :=
  other_word original slot middle _ (2^256) (by decide)

theorem payload_value : Backend.Passes.Bytes.FullMachine.PackedStorage.payload
    original slot middle ⟨0x1234, by decide⟩ = 0xaa1234dd := by decide

/-- SLOAD alone preserves the complete original store and stack tail. -/
theorem load_instruction : storageStep (.op .SLOAD) [17, 99] original =
    some ([0xaabbccdd, 99], original) := by
  have h := sload original slot [99]
  simpa only [slots, original, encode_environmentWord, BitVec.ofFin_toFin] using h

/-- SSTORE alone consumes address/value and installs exactly the packed update. -/
theorem store_instruction : storageStep (.op .SSTORE) [17, 0xaa1234dd, 99] original =
    some ([99], changed) := by
  have h := sstore original slot middle ⟨0x1234, by decide⟩ [99]
  rw [payload_value] at h
  exact h

/-- SSTORE then SLOAD preserves the tail and returns the patched entire word. -/
theorem instructions :
    (storageStep (.op .SSTORE) [17, Backend.Passes.Bytes.FullMachine.PackedStorage.payload original slot middle ⟨0x1234, by decide⟩, 99]
      original).bind (fun r => storageStep (.op .SLOAD) (17 :: r.1) r.2) =
      some ([0xaa1234dd, 99], changed) :=
by
  have h := sstore_sload original slot middle ⟨0x1234, by decide⟩ [99]
  rw [payload_value] at h
  exact h

/-- Bounds also allow a full-width field and its maximum value. -/
theorem full_width (store : WordStore) :
    let field : Field := ⟨0, 32, by decide, by decide⟩
    field.findWord (slots (write store 0 field ⟨256^32-1, by decide⟩) 0) =
      ⟨256^32-1, by decide⟩ :=
  read_write store 0 _ _

/-- A value cannot be silently truncated into an eight-bit field. -/
theorem overflow_rejected : ¬ (256 < low.modulus) := by decide

/-- Two distinct typed Boolean members share a word with dirty high bytes. -/
def member (D : Source.Layout) (second : Bool) :
    ScalarPath D (fun _ => Source.STy.bool) where
  path := ⟨⟨some "Packed", if second then "second" else "first"⟩, []⟩
  slot := 7
  field := ⟨if second then 1 else 0, 1, by decide, by cases second <;> decide⟩
  codec := boolCodecAt D (if second then 1 else 0) (by cases second <;> decide)
  width := .bool

def members (D : Source.Layout) := [member D false, member D true]
def typedInitial : WordStore := fun _ => environmentWord 0xa50000

theorem separated (D : Source.Layout) : finiteSeparated (members D) := by
  simp only [members, finiteSeparated, List.pairwise_cons, List.Pairwise.nil,
    List.mem_cons, List.not_mem_nil, or_false, and_true]
  constructor
  · intro c hc
    subst c
    exact ⟨by dsimp [member]; decide, Or.inr (Or.inl (by dsimp [member]; decide))⟩
  · intro c hc
    cases hc

/-- The nonempty typed representation holds before the update. -/
theorem typed_before (D : Source.Layout) :
    finiteView (members D) Source.Storage.empty (slots typedInitial) := by
  intro c hc
  simp only [members, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;>
    simp only [scalarPathView, slots, typedInitial, encode_environmentWord]
  · apply congrArg some
    apply Fin.ext
    change (0 : Nat) = 0xa50000 / (256 ^ 0) % (256 ^ 1)
    decide
  · apply congrArg some
    apply Fin.ext
    change (0 : Nat) = 0xa50000 / (256 ^ 1) % (256 ^ 1)
    decide

/-- Writing the first Boolean preserves the represented neighboring member. -/
theorem typed_after (D : Source.Layout) :
    finiteView (members D)
      ((Source.Storage.empty : Source.Storage D (fun _ => .bool)).write
        (member D false).path (.bool true))
      (slots (write typedInitial 7 (member D false).field
        ((member D false).codec.encode (.bool true)))) :=
  typed_write (members D) (member D false) (by simp [members]) (separated D)
    Source.Storage.empty typedInitial (typed_before D) (.bool true)

/-- Typed reconstruction uses the original dirty complement, not a zero word. -/
theorem typed_roundtrip (D : Source.Layout) :
    finiteEncode (members D)
      ((Source.Storage.empty : Source.Storage D (fun _ => .bool)).write
        (member D false).path (.bool true)) (packedMask (members D) (slots typedInitial)) =
      some (slots (write typedInitial 7 (member D false).field
        ((member D false).codec.encode (.bool true)))) :=
  typed_reencode (members D) (member D false) (by simp [members]) (separated D)
    Source.Storage.empty typedInitial (typed_before D) (.bool true)

/-- A dirty loaded word decodes to the represented Boolean, not its whole-word value. -/
theorem loaded_bool (D : Source.Layout) :
    canonicalScalarDecode (member D false).codec
      ((member D false).field.findWord (0xa50000 : Scalar.Word).toFin) =
      some (Source.Val.bool false) := by
  have ran : storageStep (.op .SLOAD) [7, 99] typedInitial =
      some ([0xa50000, 99], typedInitial) := by
    simpa only [slots, typedInitial, encode_environmentWord, BitVec.ofFin_toFin] using
      sload typedInitial (member D false).slot [99]
  exact (sload_typed (members D) (member D false) (by simp [members])
    Source.Storage.empty typedInitial (typed_before D) [99] [99] 0xa50000 typedInitial ran).2.2

/-- The actual packed store result retains the typed view and dirty complement. -/
theorem stored_bool (D : Source.Layout) :
    let c := member D false
    let next := write typedInitial c.slot c.field (c.codec.encode (.bool true))
    finiteView (members D)
      ((Source.Storage.empty : Source.Storage D (fun _ => .bool)).write c.path (.bool true))
      (slots next) ∧ packedMask (members D) (slots next) =
        packedMask (members D) (slots typedInitial) := by
  have result := sstore_typed (members D) (member D false) (by simp [members])
    (separated D) Source.Storage.empty typedInitial (typed_before D) (.bool true)
    [99] [99] _ (sstore typedInitial (member D false).slot (member D false).field
      ((member D false).codec.encode (.bool true)) [99])
  exact ⟨result.2.1, result.2.2.1⟩

/-- Noncanonical Boolean bits are not silently decoded as a typed value. -/
theorem invalid_bool (D : Source.Layout) : (boolCodec D).decode ⟨2, by decide⟩ = none := rfl

#print axioms loaded_bool
#print axioms stored_bool
#print axioms exact_word
#print axioms instructions
#print axioms full_width
#print axioms typed_after
#print axioms typed_roundtrip

end Solidity.Examples.Backend.BytesFullMachine.PackedStorage
