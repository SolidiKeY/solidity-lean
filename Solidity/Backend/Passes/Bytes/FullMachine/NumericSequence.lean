import Solidity.Backend.Passes.Bytes.FullMachine.NumericMemory
import Solidity.Backend.Passes.Bytes.FullMachine.WordSequence

/-!
# Numeric memory under ordered checked stores

Compose the existing numeric codec, metadata relocation and checked sequence.
Logical updates use the existing upd and List.foldl; byte execution uses the
existing WordSequence. Repeated destinations retain their actual ordered effect.
Physical coordinates and stack capacity remain component conditions, not new
compiler-domain premises. Symbolic cells and the global producer remain open.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.NumericSequence

/-- The complete memory after ordered byte stores is the encoding of ordered
logical updates. No disjointness or pre-supplied result image is required. -/
theorem memory {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (writes : List (Nat × Fin Evm.W))
    (address : Nat → Scalar.Word)
    (coordinate : ∀ cell word, (cell, word) ∈ writes → (address cell).toNat = 160 + 32 * cell) :
    WordSequence.memory (EntryRelocation.memory source (NumericMemory.bytes words))
      (writes.map fun item => address item.1) (writes.map fun item => BitVec.ofFin item.2) =
    EntryRelocation.memory source (NumericMemory.bytes
      (writes.foldl (fun current item => Evm.upd current item.1 item.2) words)) := by
  induction writes generalizing words with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, WordSequence.memory, List.foldl_cons, BitVec.toNat_ofFin]
    rw [coordinate item.1 item.2 (List.mem_cons_self), ← NumericMemory.entry_write]
    exact ih _ (fun cell word member => coordinate cell word (List.mem_cons_of_mem _ member))

/-- Actual checked byte execution consumes all runtime values and establishes
the entire resulting numeric-memory encoding, at any placed byte prefix. -/
theorem placed {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (writes : List (Nat × Fin Evm.W))
    (address : Nat → Scalar.Word)
    (coordinate : ∀ cell word, (cell, word) ∈ writes → (address cell).toNat = 160 + 32 * cell)
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : writes.length + tail.length + 1 ≤ 1024) :
    let entered : State := { s with data := ⟨s.data.stack,
      EntryRelocation.memory source (NumericMemory.bytes words)⟩ }
    checkedAdvance (2 * writes.length)
      (before ++ (encode (WordSequence.code (writes.map fun item => address item.1)) ++ after))
      (entered.withControl ⟨before.length, (writes.map fun item => BitVec.ofFin item.2) ++ tail⟩) =
    some ({ s with pc := before.length + 34 * writes.length, data := ⟨tail,
      EntryRelocation.memory source (NumericMemory.bytes
        (writes.foldl (fun current item => Evm.upd current item.1 item.2) words))⟩ }, none) := by
  intro entered
  have actual := WordSequence.placed before after entered
    (writes.map fun item => address item.1) (writes.map fun item => BitVec.ofFin item.2) tail
    (by simp only [List.length_map]) (by simpa only [List.length_map] using capacity)
  simpa only [List.length_map, WordSequence.result, entered, memory source words writes address coordinate]
    using actual

/-- Every independent observation is preserved and reflected through the
actual sequence, retaining storage, frame and the complete updated memory. -/
theorem observes_iff {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (words : Nat → Fin Evm.W) (writes : List (Nat × Fin Evm.W))
    (address : Nat → Scalar.Word)
    (coordinate : ∀ cell word, (cell, word) ∈ writes → (address cell).toNat = 160 + 32 * cell)
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : writes.length + tail.length + 1 ≤ 1024) (observation : ByteObservation) :
    let entered : State := { s with data := ⟨s.data.stack,
      EntryRelocation.memory source (NumericMemory.bytes words)⟩ }
    ObservesBytes
      (before ++ (encode (WordSequence.code (writes.map fun item => address item.1)) ++ after))
      (entered.withControl ⟨before.length, (writes.map fun item => BitVec.ofFin item.2) ++ tail⟩)
      observation ↔
    ObservesBytes
      (before ++ (encode (WordSequence.code (writes.map fun item => address item.1)) ++ after))
      { s with pc := before.length + 34 * writes.length, data := ⟨tail,
        EntryRelocation.memory source (NumericMemory.bytes
          (writes.foldl (fun current item => Evm.upd current item.1 item.2) words))⟩ } observation := by
  intro entered
  exact observesBytes_prefix_iff _ _ _ (2 * writes.length)
    (placed source words writes address coordinate before after s tail capacity) observation

#print axioms memory
#print axioms placed
#print axioms observes_iff
end Solidity.Backend.Passes.Bytes.FullMachine.V2.NumericSequence
