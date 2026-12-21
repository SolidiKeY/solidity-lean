import Solidity.Backend.Passes.Bytes.FullMachine.EnvironmentPacket
import Solidity.Backend.Passes.Bytes.FullMachine.WordSequenceLossless

/-!
# Environment images preserve all five logical values

Common representation laws independent of the pending global entry convention.
The conclusions compare environment values, not complete source states. Static
layout disjointness remains a local obligation; no global entry is frozen here.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentImageLossless

/-- A complete enumeration, without selecting addresses or an entry mechanism. -/
def allKeys : List EnvKey :=
  [.msgSender, .msgValue, .timestamp, .selfBalance, .selfAddress]

theorem mem_allKeys (key : EnvKey) : key ∈ allKeys := by
  cases key <;> simp [allKeys]

/-- Exact scalar packets agree iff every requested original environment value
agrees. Empty and repeated key lists retain their ordinary meaning. -/
theorem values_eq_iff {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (keys : List EnvKey) :
    EnvironmentPacket.values source keys = EnvironmentPacket.values other keys ↔
      ∀ key ∈ keys, source.envVal key = other.envVal key := by
  induction keys with
  | nil => simp [EnvironmentPacket.values]
  | cons key keys ih =>
    change (Scalar.encodeValue .uint (source.envVal key) :: EnvironmentPacket.values source keys =
      Scalar.encodeValue .uint (other.envVal key) :: EnvironmentPacket.values other keys) ↔ _
    constructor
    · intro same selected member
      have parts := List.cons.inj same
      rcases List.mem_cons.mp member with head | tail
      · subst selected
        exact Scalar.encode_uint_injective parts.1
      · exact ih.mp parts.2 selected tail
    · intro same
      apply List.cons_eq_cons.mpr
      constructor
      · rw [same key (by simp)]
      · apply ih.mpr
        intro selected member
        exact same selected (by simp only [List.mem_cons]; exact Or.inr member)

/-- The complete packet retains full256-bit identities and every other EnvKey. -/
theorem all_values_eq_iff {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ) :
    EnvironmentPacket.values source allKeys = EnvironmentPacket.values other allKeys ↔
      ∀ key : EnvKey, source.envVal key = other.envVal key := by
  rw [values_eq_iff]
  constructor
  · intro same key
    exact same key (mem_allKeys key)
  · intro same key _
    exact same key

/-- Equality of constructed memories reflects every represented source value,
even over different initial memories. No claim about exterior bytes is needed. -/
theorem memory_reflects {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (keys : List EnvKey) (addresses : List Scalar.Word) (bytes initial : Environment.Memory)
    (length : keys.length = addresses.length)
    (separate : addresses.Pairwise (fun a b =>
      a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat))
    (same : WordSequence.memory bytes addresses (EnvironmentPacket.values source keys) =
      WordSequence.memory initial addresses (EnvironmentPacket.values other keys)) :
    ∀ key ∈ keys, source.envVal key = other.envVal key := by
  apply (values_eq_iff source other keys).mp
  exact WordSequence.words_injective bytes initial addresses _ _
    (by rw [EnvironmentPacket.length]; exact length)
    (by rw [EnvironmentPacket.length]; exact length) separate same

/-- Full environment equality and its complete constructed memory image agree
in both directions over a common base. This does not equate entire source states. -/
theorem all_memory_eq_iff {C : Contract} {Γ : Ctx} (source other : Solidity.State C Γ)
    (addresses : List Scalar.Word) (bytes : Environment.Memory)
    (length : addresses.length = 5)
    (separate : addresses.Pairwise (fun a b =>
      a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat)) :
    WordSequence.memory bytes addresses (EnvironmentPacket.values source allKeys) =
      WordSequence.memory bytes addresses (EnvironmentPacket.values other allKeys) ↔
      ∀ key : EnvKey, source.envVal key = other.envVal key := by
  rw [WordSequence.memory_eq_iff bytes addresses _ _
    (by rw [EnvironmentPacket.length, length]; rfl)
    (by rw [EnvironmentPacket.length, length]; rfl) separate]
  exact all_values_eq_iff source other

#print axioms mem_allKeys
#print axioms values_eq_iff
#print axioms all_values_eq_iff
#print axioms memory_reflects
#print axioms all_memory_eq_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.EnvironmentImageLossless
