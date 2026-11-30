import Solidity.Backend.Passes.Bytes.FullMachine.WordSequenceImage

/-!
# Lossless ordered word images

Local codec laws shared by either proposed environment-entry convention.
Disjointness is an explicit local layout contract, not a new compiler-domain
premise or a choice of global entry. Reuse actual word-image decoding.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.WordSequence

/-- Independent byte images retain every bit of an unsigned scalar word. -/
theorem word_bytes_injective (value other : Scalar.Word)
    (same : Semantics.wordBytes value.toNat = Semantics.wordBytes other.toNat) :
    value = other := by
  apply BitVec.eq_of_toNat_eq
  have decoded := congrArg ofBytesBE same
  rw [Yul.World.LoadV2Port.word_image ⟨value.toNat, value.isLt⟩,
    Yul.World.LoadV2Port.word_image ⟨other.toNat, other.isLt⟩] at decoded
  exact decoded

/-- Equal final memory determines all supplied words, even when the initial
memories differ. Later writes cannot hide earlier values under this local layout. -/
theorem words_injective (bytes other : Environment.Memory) (addresses : List Scalar.Word)
    (values words : Scalar.Stack) (valuesLength : values.length = addresses.length)
    (wordsLength : words.length = addresses.length)
    (separate : addresses.Pairwise (fun a b =>
      a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat))
    (same : memory bytes addresses values = memory other addresses words) : values = words := by
  induction addresses generalizing bytes other values words with
  | nil =>
    have left : values = [] := List.length_eq_zero_iff.mp valuesLength
    have right : words = [] := List.length_eq_zero_iff.mp wordsLength
    exact left.trans right.symm
  | cons address addresses ih =>
    cases values with
    | nil => simp only [List.length_nil, List.length_cons] at valuesLength; omega
    | cons value values =>
      cases words with
      | nil => simp only [List.length_nil, List.length_cons] at wordsLength; omega
      | cons word words =>
        have parts := List.pairwise_cons.mp separate
        have first := image_at bytes [] addresses [] values address value rfl parts.1
        have second := image_at other [] addresses [] words address word rfl parts.1
        have readSame := congrArg (fun m => Environment.readMemory m address.toNat 32) same
        have heads := word_bytes_injective value word (first.symm.trans (readSame.trans second))
        have tails := ih
          (Environment.writeBytes bytes address.toNat (Semantics.wordBytes value.toNat))
          (Environment.writeBytes other address.toNat (Semantics.wordBytes word.toNat)) values words
          (by simp only [List.length_cons] at valuesLength; omega)
          (by simp only [List.length_cons] at wordsLength; omega) parts.2 same
        exact List.cons_eq_cons.mpr ⟨heads, tails⟩

/-- Exact agreement of word packets and their constructed images over one base. -/
theorem memory_eq_iff (bytes : Environment.Memory) (addresses : List Scalar.Word)
    (values words : Scalar.Stack) (valuesLength : values.length = addresses.length)
    (wordsLength : words.length = addresses.length)
    (separate : addresses.Pairwise (fun a b =>
      a.toNat + 32 ≤ b.toNat ∨ b.toNat + 32 ≤ a.toNat)) :
    memory bytes addresses values = memory bytes addresses words ↔ values = words := by
  constructor
  · exact words_injective bytes bytes addresses values words valuesLength wordsLength separate
  · intro same
    rw [same]

#print axioms word_bytes_injective
#print axioms words_injective
#print axioms memory_eq_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.WordSequence
