import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentEntry

/-!
# Lossless Nat-indexed byte-memory relocation for H3276 entry

Reserve the selected metadata prefix without discarding preexisting bytes.
Reads and writes reuse the existing byte operations. These coordinate laws do
not establish that relocated offsets fit physical 256-bit operands, that compiled
accesses use these coordinates, or that source memory has already been encoded.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EntryRelocation

/-- Total translation in the existing Nat-indexed memory, with a zero prefix. -/
def shift (gap : Nat) (bytes : Environment.Memory) : Environment.Memory :=
  fun i => if i < gap then 0 else bytes (i - gap)

theorem shifted (gap : Nat) (bytes : Environment.Memory) (i : Nat) :
    shift gap bytes (gap + i) = bytes i := by
  simp only [shift, Nat.not_lt.mpr (Nat.le_add_right gap i), if_false,
    Nat.add_sub_cancel_left]

theorem zero_before (gap : Nat) (bytes : Environment.Memory) (i : Nat) (inside : i < gap) :
    shift gap bytes i = 0 := by
  simp only [shift, inside, if_true]

/-- Equality after shifting is exactly equality of the entire initial memory. -/
theorem shift_eq_iff (gap : Nat) (bytes other : Environment.Memory) :
    shift gap bytes = shift gap other ↔ bytes = other := by
  constructor
  · intro equal
    funext i
    have point :=  congrFun equal (gap + i)
    simpa only [shifted] using point
  · intro equal
    rw [equal]

/-- Every finite read is retained at the translated coordinate. -/
theorem read (gap : Nat) (bytes : Environment.Memory) (offset length : Nat) :
    Environment.readMemory (shift gap bytes) (gap + offset) length =
      Environment.readMemory bytes offset length := by
  simp only [Environment.readMemory, Nat.add_assoc, shifted]

/-- A single existing byte write commutes with translation. -/
theorem writeByte (gap : Nat) (bytes : Environment.Memory) (offset : Nat) (value : UInt8) :
    shift gap (Environment.writeByte bytes offset value) =
      Environment.writeByte (shift gap bytes) (gap + offset) value := by
  funext i
  by_cases inside : i < gap
  · have different : i ≠ gap + offset := by omega
    simp only [zero_before gap _ i inside, Environment.writeByte, different, if_false]
  · by_cases equal : i = gap + offset
    · subst i
      simp only [shifted, Environment.writeByte, if_true]
    · have different : i - gap ≠ offset := by omega
      simp only [shift, inside, if_false, Environment.writeByte, different, equal]

/-- Arbitrary ordered byte writes commute with translation, without truncation. -/
theorem writeBytes (gap : Nat) (bytes : Environment.Memory) (offset : Nat)
    (values : List UInt8) :
    shift gap (Environment.writeBytes bytes offset values) =
      Environment.writeBytes (shift gap bytes) (gap + offset) values := by
  induction values generalizing bytes offset with
  | nil => rfl
  | cons value values ih =>
    rw [Environment.writeBytes, ih, writeByte, Environment.writeBytes]
    simp only [Nat.add_assoc]

/-- H3276 metadata entry over relocated preexisting byte memory. -/
def memory {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) : Environment.Memory :=
  EnvironmentEntry.encode EnvironmentEntry.address source (shift 160 bytes)

/-- No original byte is overwritten by metadata installation. -/
theorem recover {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (i : Nat) :
    memory source bytes (160 + i) = bytes i := by
  rw [memory, EnvironmentEntry.exterior source _ _ (by omega), shifted]

theorem read_recover {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (offset length : Nat) :
    Environment.readMemory (memory source bytes) (160 + offset) length =
      Environment.readMemory bytes offset length := by
  simp only [Environment.readMemory, Nat.add_assoc, recover]

/-- Metadata images are derived from the same total constructor. -/
theorem image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (key : EnvKey) :
    Environment.readMemory (memory source bytes) (EnvironmentEntry.address key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  EnvironmentEntry.canonical_image source (shift 160 bytes) key

/-- Even with different metadata, equality reflects all original byte memory. -/
theorem reflects {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (bytes rest : Environment.Memory) (equal : memory source bytes = memory other rest) :
    bytes = rest := by
  funext i
  have point :=  congrFun equal (160 + i)
  simpa only [recover] using point

/-- The memory encodes exactly the original bytes and logical environment. -/
theorem memory_eq_iff {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (bytes rest : Environment.Memory) :
    memory source bytes = memory other rest ↔
      bytes = rest ∧ ∀ key : EnvKey, source.envVal key = other.envVal key := by
  constructor
  · intro equal
    have original := reflects source other bytes rest equal
    subst rest
    exact ⟨rfl, (EnvironmentEntry.encode_eq_iff source other (shift 160 bytes)).mp equal⟩
  · rintro ⟨rfl, same⟩
    exact (EnvironmentEntry.encode_eq_iff source other (shift 160 bytes)).mpr same

#print axioms shifted
#print axioms zero_before
#print axioms shift_eq_iff
#print axioms read
#print axioms writeByte
#print axioms writeBytes
#print axioms recover
#print axioms read_recover
#print axioms image
#print axioms reflects
#print axioms memory_eq_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EntryRelocation
