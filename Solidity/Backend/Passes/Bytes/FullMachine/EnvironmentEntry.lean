import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentImageLossless

/-!
# Total environment-memory entry construction (H3276)

Install all five full-width logical values before independent byte execution.
Reuse existing ordered writes; no byte prologue or physical identity conversion
is claimed. The canonical prefix is an unconditional component layout witness.
Relocating preexisting source memory and isolating subsequent compiled accesses
remain global producer obligations, not inferred from this constructor.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentEntry
open EnvironmentImageLossless (allKeys mem_allKeys)

/-- Source state supplies runtime entry data, never static producer input. -/
def encode {C : Contract} {Γ : Ctx} (layout : EnvKey → Scalar.Word)
    (source : Solidity.State C Γ) (bytes : Environment.Memory) : Environment.Memory :=
  WordSequence.memory bytes (allKeys.map layout) (EnvironmentPacket.values source allKeys)

/-- Every desired image is derived from the constructor, not an entry premise. -/
theorem image {C : Contract} {Γ : Ctx} (layout : EnvKey → Scalar.Word)
    (source : Solidity.State C Γ) (bytes : Environment.Memory)
    (separate : (allKeys.map layout).Pairwise (fun a b =>
      a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat)) (key : EnvKey) :
    Environment.readMemory (encode layout source bytes) (layout key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat := by
  obtain ⟨front, back, split⟩ := List.mem_iff_append.mp (mem_allKeys key)
  rw [split, List.map_append, List.map_cons] at separate
  have later := (List.pairwise_cons.mp (List.pairwise_append.mp separate).2.1).1
  unfold encode
  rw [split, List.map_append, List.map_cons]
  simpa only [EnvironmentPacket.values, List.map_append, List.map_cons] using
    WordSequence.image_at bytes (front.map layout) (back.map layout)
      (EnvironmentPacket.values source front) (EnvironmentPacket.values source back)
      (layout key) (Scalar.encodeValue .uint (source.envVal key))
      (by rw [EnvironmentPacket.length, List.length_map]) later

/-- A static 160-byte component prefix; no dependence on intrinsic frame base. -/
def address : EnvKey → Scalar.Word
  | .msgSender => 0
  | .msgValue => 32
  | .timestamp => 64
  | .selfBalance => 96
  | .selfAddress => 128

theorem separated : (allKeys.map address).Pairwise (fun a b =>
    a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat) := by decide

theorem address_end (key : EnvKey) : (address key).toNat + 32 ≤ 160 := by
  cases key <;> decide

/-- No source, intrinsic frame-base or physical-identity bound is needed. -/
theorem canonical_image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (key : EnvKey) :
    Environment.readMemory (encode address source bytes) (address key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  image address source bytes separated key

private theorem outside (bytes : Environment.Memory) (addresses : List Scalar.Word)
    (values : Scalar.Stack) (i : Nat)
    (free : ∀ a ∈ addresses, i < a.toNat ∨ a.toNat + 32 ≤ i) :
    WordSequence.memory bytes addresses values i = bytes i := by
  induction addresses generalizing bytes values with
  | nil => rfl
  | cons a addresses ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      rw [WordSequence.memory, ih _ values (by
        intro selected member
        exact free selected (by simp only [List.mem_cons]; exact Or.inr member))]
      apply Environment.writeBytes_frame
      simpa only [Environment.wordBytes_length] using free a (by simp)

/-- Encoding preserves every exterior byte, with no zero-memory assumption. -/
theorem exterior {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (bytes : Environment.Memory) (i : Nat) (beyond : 160 ≤ i) :
    encode address source bytes i = bytes i := by
  apply outside
  intro selected member
  obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
  exact Or.inr (Nat.le_trans (address_end key) beyond)

/-- Total environment component of byte entry. Preserve all other existing fields. -/
def enter {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ) (s : State) : State :=
  { s with data := ⟨s.data.stack, encode address source s.data.memory⟩ }

theorem enter_fields {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ) (s : State) :
    (enter source s).pc = s.pc ∧ (enter source s).data.stack = s.data.stack ∧
      (enter source s).storage = s.storage ∧ (enter source s).frame = s.frame :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem enter_image {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (s : State) (key : EnvKey) :
    Environment.readMemory (enter source s).data.memory (address key).toNat 32 =
      Semantics.wordBytes (Scalar.encodeValue .uint (source.envVal key)).toNat :=
  canonical_image source s.data.memory key

/-- Exact logical environment reflection over a shared memory base. -/
theorem encode_eq_iff {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (bytes : Environment.Memory) :
    encode address source bytes = encode address other bytes ↔
      ∀ key : EnvKey, source.envVal key = other.envVal key :=
  EnvironmentImageLossless.all_memory_eq_iff source other _ bytes rfl separated

/-- Actual checked reads from total entry need no assumed word image. -/
theorem read {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (key : EnvKey) (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) :
    checkedAdvance 2 (before ++ (Backend.encode (WordRead.code (address key)) ++ after))
      ((enter source s).withControl ⟨before.length, tail⟩) =
      some ((enter source s).withControl ⟨before.length + 34,
        Scalar.encodeValue .uint (source.envVal key) :: tail⟩, none) :=
  WordRead.placed before after (enter source s) (address key) _ tail
    (enter_image source s key) capacity

/-- Preserve and reflect the complete observation after the initialized read. -/
theorem read_observations {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (key : EnvKey) (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (Backend.encode (WordRead.code (address key)) ++ after))
      ((enter source s).withControl ⟨before.length, tail⟩) observation ↔
    ObservesBytes (before ++ (Backend.encode (WordRead.code (address key)) ++ after))
      ((enter source s).withControl ⟨before.length + 34,
        Scalar.encodeValue .uint (source.envVal key) :: tail⟩) observation :=
  observesBytes_prefix_iff _ _ _ 2
    (read source key before after s tail capacity) observation

/-- Original compiler Input links the actual intrinsic read to the initialized
byte read. This is a component theorem, not a global compilation result. -/
theorem input_read {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {source : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base source machine) (key : EnvKey)
    (before after : List UInt8) (s : State) (tail : Scalar.Stack)
    (capacity : tail.length + 1 ≤ 1024) :
    ∃ word : Fin Evm.W,
      Evm.run (Evm.compileSimple b (Simple.env (C := C) (Γ := Γ) key rfl)) machine =
        .ok (machine.push (.val word)) 0 ∧
      checkedAdvance 2 (before ++ (Backend.encode (WordRead.code (address key)) ++ after))
        ((enter source s).withControl ⟨before.length, tail⟩) =
        some ((enter source s).withControl ⟨before.length + 34,
          BitVec.ofNat 256 word.val :: tail⟩, none) := by
  obtain ⟨word, actual, encoded⟩ := EnvironmentInput.input_word r input key
  refine ⟨word, actual, ?_⟩
  rw [encoded]
  exact read source key before after s tail capacity

#print axioms image
#print axioms separated
#print axioms address_end
#print axioms canonical_image
#print axioms exterior
#print axioms enter_fields
#print axioms enter_image
#print axioms encode_eq_iff
#print axioms read
#print axioms read_observations
#print axioms input_read

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentEntry
