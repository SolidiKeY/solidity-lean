import Solidity.Source.State
import Solidity.Storage.HashedLayout
import Solidity.Roadmap.Contracts

/-! Physical primitives shared by the layout geometry and its Views consumers.
The original names, types, bodies and proofs are retained. -/
namespace Solidity.Yul.Views

/-- A Solidity packed scalar occupies 1–32 bytes, inside one slot. -/
structure Field where
  offset : Nat
  width : Nat
  positive : 0 < width
  fits : offset + width ≤ 32

def Field.base (f : Field) : Nat := 256 ^ f.offset
def Field.modulus (f : Field) : Nat := 256 ^ f.width
abbrev Field.Value (f : Field) := Fin f.modulus

def Field.find (f : Field) (w : Nat) : Nat := w / f.base % f.modulus

/-- Preserve both unowned low and high bits. Input value is intrinsically bounded. -/
def Field.save (f : Field) (w : Nat) (v : f.Value) : Nat :=
  w % f.base + f.base * (v.val + f.modulus * (w / f.base / f.modulus))

/-- Codec values retain the actual source type; arbitrary bit patterns may fail
 decoding (for example an invalid enum). No cast from an untyped state occurs. -/
structure ScalarCodec (D : Source.Layout) (τ : Source.STy) (f : Field) where
  encode : Source.Val D τ → f.Value
  decode : f.Value → Option (Source.Val D τ)
  decode_encode : ∀ v, decode (encode v) = some v

/-- Numeric slots are derived through the existing hashed-layout interpretation. -/
def physicalSlot (H : Storage.Pre → Nat) (l : Storage.Loc) : Roadmap.Word :=
  ⟨l.word (2 ^ 256) H, by cases l <;> exact Nat.mod_lt _ (by decide)⟩

/-- Split/recombine identity; no bit is discarded by an unchanged writeback. -/
theorem split_join (w b : Nat) : w % b + b * (w / b) = w := by
  exact Nat.mod_add_div w b

theorem Field.save_unchanged (f : Field) (w : Nat) :
    f.save w ⟨f.find w, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ = w := by
  unfold Field.save Field.find
  rw [Nat.mod_add_div, Nat.mod_add_div]

/-- Writing a field reads back exactly its bounded value. -/
theorem Field.find_save (f : Field) (w : Nat) (v : f.Value) :
    f.find (f.save w v) = v.val := by
  have hb : 0 < f.base := Nat.pow_pos (by decide)
  unfold Field.find Field.save
  rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb)]
  simp only [Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]

/-- Bits below the field survive every update. -/
theorem Field.save_low (f : Field) (w : Nat) (v : f.Value) :
    f.save w v % f.base = w % f.base := by
  simp only [Field.save, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Bits above the field survive every update. -/
theorem Field.save_high (f : Field) (w : Nat) (v : f.Value) :
    f.save w v / f.base / f.modulus = w / f.base / f.modulus := by
  have hb : 0 < f.base := Nat.pow_pos (by decide)
  have hm : 0 < f.modulus := Nat.pow_pos (by decide)
  unfold Field.save
  rw [Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt (Nat.mod_lt _ hb), Nat.zero_add,
    Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt v.isLt,
    Nat.zero_add]

/-- Packed updates stay words: `fits` prevents overflow into bit 256. -/
theorem Field.save_lt (f : Field) (w : Nat) (hw : w < 256 ^ 32) (v : f.Value) :
    f.save w v < 256 ^ 32 := by
  have he : f.base * f.modulus * 256 ^ (32 - (f.offset + f.width)) = 256 ^ 32 := by
    unfold Field.base Field.modulus
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le f.fits]
  have hd : f.save w v / 256 ^ 32 = w / 256 ^ 32 := by
    rw [← he, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Field.save_high, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, he]
    rw [← Nat.mul_assoc, he]
  exact Nat.lt_of_div_eq_zero (Nat.pow_pos (by decide)) (hd.trans (Nat.div_eq_of_lt hw))

/-- The physical packed update is intrinsically word-sized. -/
def Field.saveWord (f : Field) (w : Roadmap.Word) (v : f.Value) : Roadmap.Word :=
  ⟨f.save w.val v, f.save_lt w.val w.isLt v⟩

def Field.findWord (f : Field) (w : Roadmap.Word) : f.Value :=
  ⟨f.find w.val, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem Field.find_saveWord (f : Field) (w : Roadmap.Word) (v : f.Value) :
    f.findWord (f.saveWord w v) = v := by
  apply Fin.ext
  exact f.find_save w.val v

theorem Field.saveWord_unchanged (f : Field) (w : Roadmap.Word) :
    f.saveWord w (f.findWord w) = w := by
  apply Fin.ext
  exact f.save_unchanged w.val

/-- Another field above the update is unchanged. -/
theorem Field.find_save_above (f g : Field) (w : Nat) (v : f.Value)
    (h : f.offset + f.width ≤ g.offset) : g.find (f.save w v) = g.find w := by
  have factor : f.base * f.modulus * 256 ^ (g.offset - (f.offset + f.width)) = g.base := by
    unfold Field.base Field.modulus
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le h]
  have quotient (x : Nat) : x / g.base =
      x / f.base / f.modulus / 256 ^ (g.offset - (f.offset + f.width)) := by
    simp only [Nat.div_div_eq_div_mul, factor]
  unfold Field.find
  rw [quotient (f.save w v), Field.save_high, ← quotient w]

/-- Another field below the update is unchanged. -/
theorem Field.find_save_below (f g : Field) (w : Nat) (v : f.Value)
    (h : g.offset + g.width ≤ f.offset) : g.find (f.save w v) = g.find w := by
  have factor : g.base * g.modulus * 256 ^ (f.offset - (g.offset + g.width)) = f.base := by
    unfold Field.base Field.modulus
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le h]
  have observe (x : Nat) : g.find (x % f.base) = g.find x := by
    unfold Field.find
    rw [← factor, Nat.mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  calc
    g.find (f.save w v) = g.find (f.save w v % f.base) := (observe _).symm
    _ = g.find (w % f.base) := congrArg g.find (f.save_low w v)
    _ = g.find w := observe w

theorem Field.find_save_disjoint (f g : Field) (w : Nat) (v : f.Value)
    (h : f.offset + f.width ≤ g.offset ∨ g.offset + g.width ≤ f.offset) :
    g.find (f.save w v) = g.find w := by
  rcases h with above | below
  · exact f.find_save_above g w v above
  · exact f.find_save_below g w v below

/-- A concrete codec for the existing intrinsically typed Solidity bool. -/
def boolField : Field := ⟨0, 1, by decide, by decide⟩

def boolCodec (D : Source.Layout) : ScalarCodec D .bool boolField where
  encode v := by
    cases v with
    | bool b => exact ⟨if b then 1 else 0, by cases b <;> decide⟩
    | memRef h _ | storRef h _ | cdRef h _ => cases h
  decode v := if v.val = 0 then some (.bool false)
    else if v.val = 1 then some (.bool true) else none
  decode_encode v := by
    cases v with
    | bool b => cases b <;> rfl
    | memRef h _ | storRef h _ | cdRef h _ => cases h

abbrev ByteView := Nat → UInt8

/-- A non-wrapping EVM byte interval; empty intervals do not access memory. -/
def ValidRange (a n : Nat) : Prop := n = 0 ∨ a + n ≤ 2 ^ 256

def saveByte (m : ByteView) (a : Nat) (v : UInt8) : ByteView :=
  fun b => if b = a then v else m b

theorem find_saveByte (m : ByteView) (a : Nat) (v : UInt8) :
    saveByte m a v a = v := by simp only [saveByte, ↓reduceIte]

theorem find_saveByte_other (m : ByteView) {a b : Nat} (v : UInt8) (h : b ≠ a) :
    saveByte m a v b = m b := by simp only [saveByte, if_neg h]

/-- Snapshot copy: the right-hand side always reads the original `src`. -/
def copyBytes (dst src : ByteView) (to start n : Nat) : ByteView :=
  fun a => if to ≤ a ∧ a < to + n then src (start + (a - to)) else dst a

def mcopy (m : ByteView) (to start n : Nat) : ByteView := copyBytes m m to start n

theorem find_copyBytes (dst src : ByteView) (to start n i : Nat) (hi : i < n) :
    copyBytes dst src to start n (to + i) = src (start + i) := by
  simp only [copyBytes, Nat.le_add_right, Nat.add_lt_add_iff_left, hi,
    and_self, if_true, Nat.add_sub_cancel_left]

theorem copyBytes_outside (dst src : ByteView) (to start n a : Nat)
    (h : ¬ (to ≤ a ∧ a < to + n)) : copyBytes dst src to start n a = dst a := by
  simp only [copyBytes, if_neg h]

theorem copyBytes_zero (dst src : ByteView) (to start : Nat) :
    copyBytes dst src to start 0 = dst := by
  funext a
  have h : ¬ (to ≤ a ∧ a < to + 0) := by omega
  exact copyBytes_outside dst src to start 0 a h

theorem mcopy_self (m : ByteView) (a n : Nat) : mcopy m a a n = m := by
  funext b
  unfold mcopy copyBytes
  split
  · rename_i h
    rw [Nat.add_sub_of_le h.1]
  · rfl

/-- Big-endian word bytes: byte zero is most significant. -/
def wordByte (w : Roadmap.Word) (i : Fin 32) : UInt8 :=
  UInt8.ofNat (w.val / 256 ^ (31 - i.val))

/-- Mathematical big-endian read, exactly 32 bytes. -/
def readBE (m : ByteView) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 256 * readBE m a n + (m (a + n)).toNat

def mloadNat (m : ByteView) (a : Nat) : Nat := readBE m a 32

def mstore (m : ByteView) (a : Nat) (w : Roadmap.Word) : ByteView :=
  fun b => if h : a ≤ b ∧ b < a + 32 then wordByte w ⟨b - a, by omega⟩ else m b

def mstore8 (m : ByteView) (a : Nat) (w : Roadmap.Word) : ByteView :=
  saveByte m a (UInt8.ofNat w.val)

theorem find_mstore (m : ByteView) (a : Nat) (w : Roadmap.Word) (i : Fin 32) :
    mstore m a w (a + i.val) = wordByte w i := by
  simp only [mstore, Nat.le_add_right, Nat.add_lt_add_iff_left, i.isLt,
    and_self, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem mstore_outside (m : ByteView) (a b : Nat) (w : Roadmap.Word)
    (h : ¬ (a ≤ b ∧ b < a + 32)) : mstore m a w b = m b := by
  simp only [mstore, dif_neg h]

/-- `mload` as bytes, useful before the numeric word codec is composed. -/
def readBytes (m : ByteView) (a n : Nat) : List UInt8 :=
  (List.range n).map fun i => m (a + i)

abbrev SlotView := Roadmap.Word → Roadmap.Word

def saveSlot (m : SlotView) (a : Roadmap.Word) (v : Roadmap.Word) : SlotView :=
  fun b => if b = a then v else m b

theorem find_saveSlot (m : SlotView) (a : Roadmap.Word) (v : Roadmap.Word) : saveSlot m a v a = v := by
  simp only [saveSlot, ↓reduceIte]

theorem find_saveSlot_other (m : SlotView) (a b : Roadmap.Word) (v : Roadmap.Word) (h : b ≠ a) :
    saveSlot m a v b = m b := by simp only [saveSlot, if_neg h]

theorem saveSlot_unchanged (m : SlotView) (a : Roadmap.Word) : saveSlot m a (m a) = m := by
  funext b
  by_cases h : b = a
  · subst b; exact find_saveSlot m a (m a)
  · exact find_saveSlot_other m a b (m a) h

/-- First fitting low-byte position, including the mandatory inter-slot gap. -/
def packedStart (cursor width : Nat) : Nat :=
  if cursor % 32 + width ≤ 32 then cursor else cursor + (32 - cursor % 32)

/-- Solidity memory object layout: bytes/string payloads are packed; ordinary
 arrays and structs use words, with a length header only for dynamic arrays. -/
inductive MemoryShape where
  | bytes (length : Nat)
  | array (dynamic : Bool) (length : Nat)
  | strct (fields : Nat)
  deriving DecidableEq, Repr

def MemoryShape.size : MemoryShape → Nat
  | .bytes n => 32 + ((n + 31) / 32) * 32
  | .array dynamic n => (if dynamic then 32 else 0) + n * 32
  | .strct n => n * 32

/-- Raw calldata loads pad missing bytes with zero, even beyond the end. -/
def calldataBytes (input : List UInt8) : ByteView := fun a => input[a]?.getD 0

def bytesObjectView (bs : List UInt8) (length_bound : bs.length < 2 ^ 256)
    (residual : ByteView) (base : Nat) : ByteView :=
  copyBytes (mstore residual base ⟨bs.length, length_bound⟩)
    (calldataBytes bs) (base + 32) 0 bs.length

def scalarPathView {D : Source.Layout} {L : Source.SPath → Source.STy} {f : Field}
    (p : Source.SPath) (c : ScalarCodec D (L p) f) (slot : Roadmap.Word)
    (s : Source.Storage D L) (m : SlotView) : Prop :=
  (s.read p).map c.encode = some (f.findWord (m slot))

def patchScalarSlot (m : SlotView) (slot : Roadmap.Word) (f : Field) (v : f.Value) : SlotView :=
  saveSlot m slot (f.saveWord (m slot) v)

def encodeScalarPath {D : Source.Layout} {L : Source.SPath → Source.STy} {f : Field}
    (p : Source.SPath) (c : ScalarCodec D (L p) f) (slot : Roadmap.Word)
    (s : Source.Storage D L) (residual : SlotView) : Option SlotView :=
  (s.read p).map (fun v => patchScalarSlot residual slot f (c.encode v))

theorem patchScalarSlot_find (m : SlotView) (slot : Roadmap.Word) (f : Field) (v : f.Value) :
    f.findWord (patchScalarSlot m slot f v slot) = v := by
  rw [patchScalarSlot, find_saveSlot, Field.find_saveWord]

end Solidity.Yul.Views

/-! Shared layout vocabulary and slot placement, independent of the per-shape
instance relation. The original `Solidity.Goals.Shrink` names are retained so
existing goals and consumers use the same definitions. -/
namespace Solidity.Goals.Shrink

open Solidity.Yul.Views

/-- Where a value lives. -/
inductive Region where
  | storage
  | transient
  | memory
  deriving DecidableEq, Repr

/-- The layout description: the one inductive type the view recurses on.
`scalar w` is a value of `w` bytes (packed when `w < 32` in storage). -/
inductive Layout where
  | scalar (width : Nat)
  | fixedArray (elem : Layout) (length : Nat)
  | dynArray (elem : Layout)
  | bytes
  | struct (fields : List Layout)
  | mapping (value : Layout)

/-- A location: a region, a slot or memory address, a byte offset in the slot. -/
structure Loc where
  region : Region
  word : Nat
  offset : Nat

/-- The physical machine the views read: persistent and transient slots, memory. -/
structure Phys where
  storage : SlotView
  transient : SlotView
  memory : ByteView

/-- The abstract value a layout holds. -/
inductive Tree where
  | leaf (value : Nat)
  | node (children : List Tree)
  | keyed (entry : Roadmap.Word → Option Tree)
  | blob (bytes : List UInt8)

/-- One physical byte: a byte of a slot (least significant first) or of memory. -/
inductive Cell where
  | slot (region : Region) (word : Roadmap.Word) (byte : Nat)
  | mem (address : Nat)

/-- A word of `2 ^ 256`, from a natural number. -/
def toWord (n : Nat) : Roadmap.Word := ⟨n % 2 ^ 256, Nat.mod_lt _ (by decide)⟩

/-- The byte a cell holds. -/
def Phys.byte (m : Phys) : Cell → Nat
  | .slot .storage w b => (m.storage w).val / 256 ^ b % 256
  | .slot .transient w b => (m.transient w).val / 256 ^ b % 256
  | .slot .memory _ _ => 0
  | .mem a => (m.memory a).toNat

/-- The free-memory pointer (`mload(0x40)`). -/
def Phys.free (m : Phys) : Nat := mloadNat m.memory 64

/-- The slot view replaced, memory and the other slots left as they are. -/
def Phys.withStorage (m : Phys) (s : SlotView) : Phys := { m with storage := s }

/-- The transient slot view replaced. -/
def Phys.withTransient (m : Phys) (s : SlotView) : Phys := { m with transient := s }

/-- The memory image replaced, slots left as they are. -/
def Phys.withMemory (m : Phys) (b : ByteView) : Phys := { m with memory := b }

/-- The slots of a slot region. -/
def Phys.slots (m : Phys) : Region → SlotView
  | .transient => m.transient
  | _ => m.storage

/-- The slots of a slot region replaced. -/
def Phys.withSlots (m : Phys) : Region → SlotView → Phys
  | .transient, s => m.withTransient s
  | _, s => m.withStorage s

/-- The pipeline/codec parameters every law quantifies over: the slot hash
(as `physicalSlot` reads it), whether dirty high bits of a narrow memory
value are cleaned on read, and the solc pipeline. -/
structure Params where
  hash : Storage.Pre → Nat
  cleanDirty : Bool
  pipeline : Roadmap.Pipeline

/-- The per-constructor geometry of the view: leaf codecs and placements.
The view and its writer are NOT fields: they are `Geometry.read` and
`Geometry.write`, structural recursions over `Layout`. -/
structure Geometry where
  scalar : Params → Nat → Loc → Phys → Option Nat
  writeScalar : Params → Nat → Loc → Nat → Phys → Option Phys
  elem : Params → Layout → Loc → Nat → Loc
  field : Params → List Layout → Loc → Nat → Loc
  length : Params → Loc → Phys → Nat
  writeLength : Params → Loc → Nat → Phys → Option Phys
  data : Params → Loc → Phys → Loc
  key : Params → Loc → Roadmap.Word → Loc
  blob : Params → Loc → Phys → Option (List UInt8)
  writeBlob : Params → Loc → List UInt8 → Phys → Option Phys
  /-- The cells a scalar, a dynamic length word and a blob payload read. -/
  scalarCells : Params → Nat → Loc → Cell → Prop
  lengthCells : Params → Loc → Cell → Prop
  blobCells : Params → Loc → Phys → Cell → Prop


/-- The footprint `[base, base + size)` of a memory object. -/
def objectCells (base size : Nat) : Cell → Prop
  | .mem x => base ≤ x ∧ x < base + size
  | .slot _ _ _ => False

mutual
/-- The static storage slots a layout occupies (solc's storage layout):
narrow scalars of an array pack `32 / w` per slot, struct members pack by
`packedStart` and an aggregate member starts a fresh slot; a dynamic array,
bytes or mapping takes its one head slot. -/
def Layout.slots : Layout → Nat
  | .scalar _ => 1
  | .fixedArray (.scalar w) n => (n + 32 / w - 1) / (32 / w)
  | .fixedArray e n => n * e.slots
  | .dynArray _ => 1
  | .bytes => 1
  | .struct fs => (Layout.memberEnd fs 0 + 31) / 32
  | .mapping _ => 1
/-- The byte cursor after struct members from `cursor`. -/
def Layout.memberEnd : List Layout → Nat → Nat
  | [], cursor => cursor
  | .scalar w :: fs, cursor => Layout.memberEnd fs (packedStart cursor w + w)
  | f :: fs, cursor => Layout.memberEnd fs ((cursor + 31) / 32 * 32 + 32 * f.slots)
end

/-- The byte start of struct member `i` from `cursor`. -/
def Layout.memberStart : List Layout → Nat → Nat → Nat
  | [], _, _ => 0
  | .scalar w :: _, cursor, 0 => packedStart cursor w
  | _ :: _, cursor, 0 => (cursor + 31) / 32 * 32
  | .scalar w :: fs, cursor, i + 1 => Layout.memberStart fs (packedStart cursor w + w) i
  | f :: fs, cursor, i + 1 => Layout.memberStart fs ((cursor + 31) / 32 * 32 + 32 * f.slots) i

end Solidity.Goals.Shrink
