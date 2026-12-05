import Solidity.Backend.Passes.Bytes.FullMachine.SymbolicStorage
import Solidity.Examples.Backend.BytesFullMachine.DenseLocals
import Solidity.Precompiles.Osaka

/-! Checks for the symbolic-storage realization. The premise is inhabited
without any hash assumption on root slots, is needed (a wrapped array index
aliases), and the composed statement has an inhabited original Input. -/
namespace Solidity.Examples.Backend.BytesFullMachine.SymbolicStorage

open Solidity Backend
open Solidity.Evm (W Slot Machine wmod)
open Solidity.Goals.HashContract
open Backend.Passes.Bytes.FullMachine
open Backend.Passes.Bytes.FullMachine.V2
open Backend.Passes.Bytes.FullMachine.V2.SymbolicStorage

/-- The actual Keccak-256 is an instance of the fixed hash `keccak_key` asks for. -/
def actual : Roadmap.Fixed where
  evm := Precompiles.Osaka.fixed
  ledger := fun balances _ account => balances account
  regionLen := 1
  rootSlots := 2

theorem actual_keccak : actual.evm.keccak = Roadmap.Evm.keccakWord := rfl

/-- Scalar root slots meet the premise with no hash fact at all. -/
theorem scalars_collisionFree (F : Roadmap.Fixed) (region : F.regionLen ≤ W)
    (roots : F.rootSlots ≤ W) (two : 2 ≤ F.rootSlots) :
    CollisionFree F [] [.root 0, .root 1] := by
  refine ⟨region, roots, ?_, Roadmap.HashPremise.nil F⟩
  intro s member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;>
    (simp only [Storage.ofSlot, Storage.Loc.Bounded]; omega)

/-- Two scalars: after `x = value`, reading `y` returns its old symbolic word. -/
theorem scalar_frame (F : Roadmap.Fixed) (region : F.regionLen ≤ W)
    (roots : F.rootSlots ≤ W) (two : 2 ≤ F.rootSlots) (ideal : Evm.WordStore)
    (bytes : WordStore) (realized : Realizes F [.root 0, .root 1] ideal bytes)
    (value : Fin W) (tail : Scalar.Stack) :
    (storageStep (.op .SSTORE) (key (address F (.root 0)) :: key value :: tail) bytes).bind
      (fun result => storageStep (.op .SLOAD) (key (address F (.root 1)) :: result.1) result.2) =
    (storageStep (.op .SSTORE) (key (address F (.root 0)) :: key value :: tail) bytes).map
      (fun result => (key (ideal.cells (.root 1)) :: tail, result.2)) :=
  read_after_write (scalars_collisionFree F region roots two) realized
    (s := .root 0) (t := .root 1) (by decide) (by decide) value tail

/-- Control: without the region bound two distinct array cells share one byte
key, so no premise-free frame law for arbitrary symbolic slots can hold. -/
theorem wrapped_index_aliases (F : Roadmap.Fixed) (s : Slot) :
    Slot.data s 0 ≠ Slot.data s W ∧
      key (address F (.data s 0)) = key (address F (.data s W)) := by
  refine ⟨fun same => ?_, congrArg key ?_⟩
  · cases same
  · rw [array_key, array_key]
    apply Fin.ext
    simp only [wmod, Nat.add_zero, Nat.add_mod_right]

/-- A mapping entry of a represented source mapping is loaded from the byte
store at the keccak-layout key of its ABI preimage. -/
theorem mapping_entry {F : Roadmap.Fixed} {slots : List Slot} {bytes : WordStore}
    {view : Storage.Representation.Store} {K p : PrimTy} {entries : SMap K (.prim p)}
    {fallback : SVal (.prim p)} {s : Slot}
    (transported : Storage.Representation.Transport W (hashPre F)
      (slots.map Storage.ofSlot) view bytes)
    (represented : Storage.Representation.ValueRep (.map entries fallback) (.map .word)
      (Storage.ofSlot s) view)
    (k : K.Denote) (tail : Scalar.Stack)
    (member : Slot.hash ⟨Storage.Representation.keyWord k,
      Storage.Representation.keyWord_lt k⟩ s 0 ∈ slots) :
    ∃ x : p.Denote, (SVal.map entries fallback).find (.key k .nil) = some (.prim x) ∧
      address F (.hash ⟨Storage.Representation.keyWord k,
          Storage.Representation.keyWord_lt k⟩ s 0) =
        F.hash (encoded (.entry (Storage.Representation.keyWord k) (address F s).val)) ∧
      storageStep (.op .SLOAD) (key (address F (.hash ⟨Storage.Representation.keyWord k,
          Storage.Representation.keyWord_lt k⟩ s 0)) :: tail) bytes =
        some (Scalar.encodeValue .uint (PrimTy.toWord x) :: tail, bytes) := by
  obtain ⟨found, source, cell⟩ := Storage.Representation.mapping_read represented k
  cases found with
  | prim x => exact ⟨x, source, Hash.CompilerCorrect.address_hash F _ s,
      typed_read transported cell member tail⟩

/-- With the actual hash, the machine's own KECCAK256 leaves that entry key. -/
theorem mapping_hash_step (k : Fin W) (s : Slot) (state : V2.State)
    (offset length : Scalar.Word) (tail : Scalar.Stack)
    (shape : state.data.stack = offset :: length :: tail)
    (preimage : Environment.readMemory state.data.memory offset.toNat length.toNat =
      encoded (.entry k.val (address actual s).val)) :
    memoryStep (.op .KECCAK256) state = some (state.withData 1
      ⟨key (address actual (.hash k s 0)) :: tail, state.data.memory⟩) := by
  rw [Hash.CompilerCorrect.address_hash]
  exact keccak_key actual actual_keccak _ state offset length tail shape preimage

/-- A one-operand SSTORE is a checked fault with the untouched store. -/
theorem short_store_faults (code : List UInt8) (s : V2.State) (a : Scalar.Word)
    (shape : s.data.stack = [a]) : checkedEffect code (.op .SSTORE) s = some (s, some .fault) :=
  checked_refusal code _ s rfl (by simp only [shape, List.length_singleton]; omega)
    (by rw [shape]; rfl)

/-- Rollback: after a revert the entry byte store realizes the entry symbols. -/
theorem revert_rolls_back {F : Roadmap.Fixed} {slots : List Slot} {m : Machine}
    {v : Numeric} (entry : Represents F slots m v) :
    Realizes F slots (idealCommitted m .revert) (image (numericCommitted v .revert)) :=
  committed_realizes entry (out := .revert) (result := .revert) trivial (image_tracks _)

/-- The composed statement is inhabited at an original compiler Input. -/
theorem covered_available (C : Contract) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C [.val .uint, .val .uint]) (machine : Machine),
      r.Input 1 0 (fun _ => ⟨0, Evm.W_pos⟩) source machine ∧ Covered r := by
  obtain ⟨r, source, machine, compiled, input⟩ := DenseLocals.input C 2
  exact ⟨r, source, machine, input, compiled_covered 0 _ _ r compiled⟩

#print axioms scalar_frame
#print axioms mapping_entry
#print axioms covered_available

end Solidity.Examples.Backend.BytesFullMachine.SymbolicStorage
