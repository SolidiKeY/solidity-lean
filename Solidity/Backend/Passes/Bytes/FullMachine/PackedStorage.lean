import Solidity.Backend.Passes.Bytes.FullMachine.Storage
import Solidity.Yul.Views.PackedCellUpdate

/-!
# Packed members at the numeric storage instruction boundary

Proposal for semantic-owner/consumer review. `slots` changes word coordinates
only; `write` is the existing numeric word update with the existing bounded
field patch. No layout or hash injectivity premise is added.

The typed transport below concerns `Solidity.Source.Storage`, as used by the
existing Yul packed views. It does not identify that model with the intrinsic
`Solidity.Storage` observed by `FullMachine.SourceIntrinsic`. Producer/layout
linkage, accepted-domain instantiation, complete state/event and rollback
composition and endpoint binding remain obligations of the full-machine owner.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.PackedStorage

open Solidity.Yul.Views

/-- Lossless coordinates at each representable numeric slot. -/
def slots (store : WordStore) : SlotView :=
  fun slot => (Scalar.encodeValue .uint (store slot.val)).toFin

/-- Preserve the original word outside the intrinsically bounded field. -/
def payload (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) : Scalar.Word :=
  BitVec.ofFin (field.saveWord (slots store slot) value)

def write (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) : WordStore :=
  Solidity.Storage.Representation.writeWord store slot.val
    (environmentWord (payload store slot field value))

/-- Exact representation transport, reusing the physical packed update. -/
theorem slots_write (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) :
    slots (write store slot field value) = patchScalarSlot (slots store) slot field value := by
  funext other
  by_cases same : other = slot
  · subst other
    simp only [slots, write, Solidity.Storage.Representation.writeWord, ite_true,
      encode_environmentWord, payload, BitVec.toFin_ofFin, patchScalarSlot, saveSlot]
  · have different : other.val ≠ slot.val := fun h => same (Fin.ext h)
    simp only [slots, write, Solidity.Storage.Representation.writeWord, if_neg different,
      patchScalarSlot, saveSlot, if_neg same]

/-- Actual SLOAD returns the entire original word, including residual bits. -/
theorem sload (store : WordStore) (slot : Roadmap.Word) (tail : Scalar.Stack) :
    storageStep (.op .SLOAD) (BitVec.ofFin slot :: tail) store =
      some (BitVec.ofFin (slots store slot) :: tail, store) := by
  simp only [storageStep, BitVec.toNat_ofFin, slots, BitVec.ofFin_toFin]

/-- Actual SSTORE installs exactly the packed update, preserving the tail. -/
theorem sstore (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) (tail : Scalar.Stack) :
    storageStep (.op .SSTORE)
      (BitVec.ofFin slot :: payload store slot field value :: tail) store =
      some (tail, write store slot field value) := rfl

/-- The actual store/load sequence returns the full patched word. -/
theorem sstore_sload (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) (tail : Scalar.Stack) :
    (storageStep (.op .SSTORE)
      (BitVec.ofFin slot :: payload store slot field value :: tail) store).bind
      (fun result => storageStep (.op .SLOAD) (BitVec.ofFin slot :: result.1) result.2) =
    some (payload store slot field value :: tail, write store slot field value) :=
  storage_read_after_write store (BitVec.ofFin slot) (payload store slot field value) tail

/-- Exact read-after-write for every valid offset, width and encoded value. -/
theorem read_write (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) : field.findWord (slots (write store slot field value) slot) = value := by
  rw [slots_write]
  exact patchScalarSlot_find _ _ _ _

/-- Every disjoint field in the same word retains its exact bits. -/
theorem other_field (store : WordStore) (slot : Roadmap.Word) (field other : Field)
    (value : field.Value)
    (apart : field.offset + field.width ≤ other.offset ∨
      other.offset + other.width ≤ field.offset) :
    other.findWord (slots (write store slot field value) slot) =
      other.findWord (slots store slot) := by
  rw [slots_write]
  exact patchScalarSlot_other_field _ slot slot field other value (Or.inr apart)

/-- All other numeric keys are preserved, even outside the bounded slot domain. -/
theorem other_word (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) (key : Nat) (different : key ≠ slot.val) :
    write store slot field value key = store key :=
  if_neg different

/-- Both low and high residual bits survive, including arbitrary dirty bits. -/
theorem outside_field (store : WordStore) (slot : Roadmap.Word) (field : Field)
    (value : field.Value) :
    (slots (write store slot field value) slot).val % field.base =
      (slots store slot).val % field.base ∧
    (slots (write store slot field value) slot).val / field.base / field.modulus =
      (slots store slot).val / field.base / field.modulus := by
  rw [slots_write, patchScalarSlot, find_saveSlot]
  exact ⟨field.save_low _ value, field.save_high _ value⟩

/-- Typed source compatibility uses the published finite packed representation. -/
theorem typed_write {D L} (cs : List (ScalarPath D L)) (c : ScalarPath D L)
    (member : c ∈ cs) (separated : finiteSeparated cs) (s : Source.Storage D L)
    (store : WordStore) (before : finiteView cs s (slots store))
    (value : Source.Val D (L c.path)) :
    finiteView cs (s.write c.path value)
      (slots (write store c.slot c.field (c.codec.encode value))) := by
  rw [slots_write]
  exact PackedCellUpdate.view cs c member separated s _ before value

/-- Decode the word observed from an actual successful SLOAD. The result also
identifies the unchanged stack tail and numeric store; no source model is coerced. -/
theorem sload_typed {D L} (cs : List (ScalarPath D L)) (c : ScalarPath D L)
    (member : c ∈ cs) (s : Source.Storage D L) (store : WordStore)
    (before : finiteView cs s (slots store)) (tail rest : Scalar.Stack)
    (word : Scalar.Word) (next : WordStore)
    (ran : storageStep (.op .SLOAD) (BitVec.ofFin c.slot :: tail) store =
      some (word :: rest, next)) :
    rest = tail ∧ next = store ∧
      canonicalScalarDecode c.codec (c.field.findWord word.toFin) = s.read c.path := by
  rw [sload] at ran
  have equal := Option.some.inj ran
  have words := List.cons.inj (congrArg Prod.fst equal)
  cases words.1
  cases words.2
  cases congrArg Prod.snd equal
  exact ⟨rfl, rfl, by
    simpa only [BitVec.toFin_ofFin] using finiteView_decode cs s (slots store) before c member⟩

/-- Any successful packed SSTORE result transports the typed update and retains
its entire unowned complement, as well as every other numeric key. -/
theorem sstore_typed {D L} (cs : List (ScalarPath D L)) (c : ScalarPath D L)
    (member : c ∈ cs) (separated : finiteSeparated cs) (s : Source.Storage D L)
    (store : WordStore) (before : finiteView cs s (slots store))
    (value : Source.Val D (L c.path)) (tail rest : Scalar.Stack) (next : WordStore)
    (ran : storageStep (.op .SSTORE)
      (BitVec.ofFin c.slot :: payload store c.slot c.field (c.codec.encode value) :: tail)
      store = some (rest, next)) :
    rest = tail ∧ finiteView cs (s.write c.path value) (slots next) ∧
      packedMask cs (slots next) = packedMask cs (slots store) ∧
      ∀ key, key ≠ c.slot.val → next key = store key := by
  rw [sstore] at ran
  cases Option.some.inj ran
  refine ⟨rfl, typed_write cs c member separated s store before value, ?_, ?_⟩
  · rw [slots_write]
    exact PackedCellUpdate.complement cs c member value (slots store)
  · exact other_word store c.slot c.field (c.codec.encode value)

/-- Reencoding the updated typed store retains the original complete complement. -/
theorem typed_reencode {D L} (cs : List (ScalarPath D L)) (c : ScalarPath D L)
    (member : c ∈ cs) (separated : finiteSeparated cs) (s : Source.Storage D L)
    (store : WordStore) (before : finiteView cs s (slots store))
    (value : Source.Val D (L c.path)) :
    finiteEncode cs (s.write c.path value) (packedMask cs (slots store)) =
      some (slots (write store c.slot c.field (c.codec.encode value))) := by
  rw [slots_write]
  exact PackedCellUpdate.reencode_original_complement cs c member separated s _ before value

/-- Actual persistent source update, retaining its original static/bank conditions. -/
theorem source_write {E Γ} (F : Source.Fr) (s : Source.EMState E Γ)
    (cs : List (ScalarPath E.layout (E.lay F.this)))
    (c : ScalarPath E.layout (E.lay F.this)) (member : c ∈ cs)
    (separated : finiteSeparated cs) (store : WordStore)
    (before : finiteView cs (s.2.ex.world.accounts F.this).storage (slots store))
    (value : Source.Val E.layout (E.cellTy c.path))
    (bank : E.transientRoot c.path = false) (allowed : F.static = false) :
    finiteView cs
      (((Source.setCell F c.path (some value)).run s).2.2.ex.world.accounts F.this).storage
      (slots (write store c.slot c.field (c.codec.encode value))) := by
  rw [slots_write]
  exact PackedCellUpdate.source_view F s cs c member separated _ before value bank allowed

#print axioms slots_write
#print axioms sstore_sload
#print axioms read_write
#print axioms other_field
#print axioms other_word
#print axioms outside_field
#print axioms sload_typed
#print axioms sstore_typed
#print axioms typed_write
#print axioms typed_reencode
#print axioms source_write

end Solidity.Backend.Passes.Bytes.FullMachine.PackedStorage
