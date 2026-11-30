import Solidity.Backend.Passes.Bytes.FullMachine.EntryRelocation

/-!
# Metadata survival through actual disjoint writes

H3276 component: a total relocated entry retains preexisting byte memory and all five
logical environment values. Subsequent writes and reads execute using existing
checked semantics. Destination bounds and stack capacity are local component
conditions, not new compiler-domain premises or a proof of global isolation.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentIsolation

/-- Install the lossless relocated entry while preserving every other field. -/
def entry {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ) (s : State) : State :=
  { s with data := ⟨s.data.stack, EntryRelocation.memory source s.data.memory⟩ }

theorem entry_fields {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ) (s : State) :
    (entry source s).pc = s.pc ∧ (entry source s).data.stack = s.data.stack ∧
      (entry source s).storage = s.storage ∧ (entry source s).frame = s.frame :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Arbitrary byte writes above the prefix preserve each derived metadata image. -/
theorem write_image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (destination : Nat) (payload : List UInt8)
    (outside : 160 ≤ destination) (key : EnvKey) :
    Environment.readMemory
      (Environment.writeBytes (EntryRelocation.memory source bytes) destination payload)
      (EnvironmentEntry.address key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  WordImage.framed _ _ _ destination payload (EntryRelocation.image source bytes key)
    (Or.inl (Nat.le_trans (EnvironmentEntry.address_end key) outside))

/-- Ordered runtime-word writes preserve images without reinitializing entry. -/
theorem sequence_image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (addresses : List Scalar.Word) (values : Scalar.Stack)
    (outside : ∀ destination ∈ addresses, 160 ≤ destination.toNat) (key : EnvKey) :
    Environment.readMemory
      (WordSequence.memory (EntryRelocation.memory source bytes) addresses values)
      (EnvironmentEntry.address key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat := by
  apply WordSequence.framed _ addresses values _ _ (EntryRelocation.image source bytes key)
  intro destination member
  exact Or.inl (Nat.le_trans (EnvironmentEntry.address_end key) (outside destination member))

/-- Execute disjoint writes then read the surviving original environment value.
The final memory is the actual write result, not newly encoded metadata. -/
theorem read_after_writes {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (key : EnvKey) (before after : List UInt8) (s : State)
    (addresses : List Scalar.Word) (values tail : Scalar.Stack)
    (length : values.length = addresses.length)
    (capacity : values.length + tail.length + 1 ≤ 1024)
    (outside : ∀ destination ∈ addresses, 160 ≤ destination.toNat) :
    checkedAdvance (2 * addresses.length + 2)
      (before ++ (encode (WordSequence.code addresses ++
        WordRead.code (EnvironmentEntry.address key)) ++ after))
      ((entry source s).withControl ⟨before.length, values ++ tail⟩) =
      some (WordSequence.result (entry source s)
        (before.length + 34 * addresses.length + 34) addresses values
        (Scalar.encodeValue .uint (source.envVal key) :: tail), none) := by
  have first := WordSequence.placed before
    (encode (WordRead.code (EnvironmentEntry.address key)) ++ after)
    (entry source s) addresses values tail length capacity
  have second := WordRead.placed (before ++ encode (WordSequence.code addresses)) after
    (WordSequence.result (entry source s) 0 addresses values tail)
    (EnvironmentEntry.address key) (Scalar.encodeValue .uint (source.envVal key)) tail
    (sequence_image source s.data.memory addresses values outside key) (by omega)
  rw [checkedAdvance_add]
  simp only [encode_append, List.append_assoc] at *
  rw [first]
  simp only [Option.bind_some, resume]
  simpa only [List.length_append, WordSequence.width, WordSequence.result,
    State.withControl] using second

/-- Preserve and reflect every independent observation after the real writes. -/
theorem read_after_writes_observations {C : Contract} {Γ : Ctx}
    (source : Solidity.State C Γ) (key : EnvKey) (before after : List UInt8) (s : State)
    (addresses : List Scalar.Word) (values tail : Scalar.Stack)
    (length : values.length = addresses.length)
    (capacity : values.length + tail.length + 1 ≤ 1024)
    (outside : ∀ destination ∈ addresses, 160 ≤ destination.toNat)
    (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (WordSequence.code addresses ++
        WordRead.code (EnvironmentEntry.address key)) ++ after))
      ((entry source s).withControl ⟨before.length, values ++ tail⟩) observation ↔
    ObservesBytes (before ++ (encode (WordSequence.code addresses ++
        WordRead.code (EnvironmentEntry.address key)) ++ after))
      (WordSequence.result (entry source s) (before.length + 34 * addresses.length + 34)
        addresses values (Scalar.encodeValue .uint (source.envVal key) :: tail)) observation :=
  observesBytes_prefix_iff _ _ _ _
    (read_after_writes source key before after s addresses values tail length capacity outside)
    observation

#print axioms entry_fields
#print axioms write_image
#print axioms sequence_image
#print axioms read_after_writes
#print axioms read_after_writes_observations

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentIsolation
