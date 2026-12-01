import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentIsolation

/-!
# Entry relocation commutes with subsequent payload writes

Compose the existing entry encoder and byte writer. This is a whole-memory
equality, including the metadata prefix, without reinstalling metadata during
execution. Physical operand fit remains a local hypothesis; no accepted-domain
bound, pointer relocation or total producer is inferred.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EntryWrite

private theorem write_congr (bytes other : Environment.Memory) (offset : Nat)
    (payload : List UInt8) (i : Nat) (same : bytes i = other i) :
    Environment.writeBytes bytes offset payload i =
      Environment.writeBytes other offset payload i := by
  induction payload generalizing bytes other offset with
  | nil => exact same
  | cons value payload ih =>
    apply ih
    simp only [Environment.writeByte, same]

private theorem sequence_congr (bytes other : Environment.Memory)
    (addresses : List Scalar.Word) (values : Scalar.Stack) (i : Nat)
    (same : bytes i = other i) :
    WordSequence.memory bytes addresses values i =
      WordSequence.memory other addresses values i := by
  induction addresses generalizing bytes other values with
  | nil => exact same
  | cons address addresses ih =>
    cases values with
    | nil => exact same
    | cons value values => exact ih _ _ _ (write_congr _ _ _ _ _ same)

/-- An arbitrary payload write commutes with the total metadata entry encoder. -/
theorem commutes {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (offset : Nat) (payload : List UInt8) :
    EntryRelocation.memory source (Environment.writeBytes bytes offset payload) =
      Environment.writeBytes (EntryRelocation.memory source bytes) (160 + offset) payload := by
  funext i
  by_cases inside : i < 160
  · rw [Environment.writeBytes_frame payload (160 + offset) i _ (Or.inl (by omega))]
    exact sequence_congr
      (EntryRelocation.shift 160 (Environment.writeBytes bytes offset payload))
      (EntryRelocation.shift 160 bytes)
      (EnvironmentImageLossless.allKeys.map EnvironmentEntry.address)
      (EnvironmentPacket.values source EnvironmentImageLossless.allKeys) i
      (by simp only [EntryRelocation.zero_before 160 _ i inside])
  · have coordinate : i = 160 + (i - 160) := by omega
    rw [coordinate, EntryRelocation.recover]
    rw [write_congr (EntryRelocation.memory source bytes)
      (EntryRelocation.shift 160 bytes) (160 + offset) payload (160 + (i - 160))
      (by rw [EntryRelocation.recover, EntryRelocation.shifted])]
    rw [← EntryRelocation.writeBytes, EntryRelocation.shifted]

/-- Every translated read after writing is the read of the actual original update. -/
theorem read_after {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (offset : Nat) (payload : List UInt8)
    (selected length : Nat) :
    Environment.readMemory
      (Environment.writeBytes (EntryRelocation.memory source bytes) (160 + offset) payload)
      (160 + selected) length =
    Environment.readMemory (Environment.writeBytes bytes offset payload) selected length := by
  rw [← commutes, EntryRelocation.read_recover]

/-- Equality of reached memories reflects every byte of the original updates. -/
theorem reflects_after {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (bytes rest : Environment.Memory) (offset destination : Nat)
    (payload values : List UInt8)
    (same : Environment.writeBytes (EntryRelocation.memory source bytes)
        (160 + offset) payload =
      Environment.writeBytes (EntryRelocation.memory other rest)
        (160 + destination) values) :
    Environment.writeBytes bytes offset payload =
      Environment.writeBytes rest destination values := by
  rw [← commutes, ← commutes] at same
  exact EntryRelocation.reflects source other _ _ same

/-- An actual checked store reaches the encoded original-memory update.
The representable address and stack capacity are component conditions only. -/
theorem placed {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (before after : List UInt8) (s : State) (offset : Nat)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + offset) (capacity : tail.length + 2 ≤ 1024) :
    checkedAdvance 2 (before ++ (encode (WordWrite.code address) ++ after))
      ((EnvironmentIsolation.entry source s).withControl
        ⟨before.length, value :: tail⟩) =
      some ({ s with pc := before.length + 34, data := ⟨tail,
        EntryRelocation.memory source
          (Environment.writeBytes s.data.memory offset (Semantics.wordBytes value.toNat))⟩ },
        none) := by
  rw [WordWrite.placed before after (EnvironmentIsolation.entry source s)
    address value tail capacity]
  simp only [WordWrite.result, EnvironmentIsolation.entry, coordinate, commutes]

/-- Both directions retain the complete independent observation type. -/
theorem observes_iff {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (before after : List UInt8) (s : State) (offset : Nat)
    (address value : Scalar.Word) (tail : Scalar.Stack)
    (coordinate : address.toNat = 160 + offset) (capacity : tail.length + 2 ≤ 1024)
    (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (WordWrite.code address) ++ after))
      ((EnvironmentIsolation.entry source s).withControl
        ⟨before.length, value :: tail⟩) observation ↔
    ObservesBytes (before ++ (encode (WordWrite.code address) ++ after))
      { s with pc := before.length + 34, data := ⟨tail,
        EntryRelocation.memory source
          (Environment.writeBytes s.data.memory offset (Semantics.wordBytes value.toNat))⟩ }
      observation :=
  observesBytes_prefix_iff _ _ _ 2
    (placed source before after s offset address value tail coordinate capacity) observation

#print axioms commutes
#print axioms read_after
#print axioms reflects_after
#print axioms placed
#print axioms observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EntryWrite
