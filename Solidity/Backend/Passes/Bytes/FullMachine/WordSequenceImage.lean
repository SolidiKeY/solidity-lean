import Solidity.Backend.Passes.Bytes.FullMachine.WordSequence

/-!
# Images established by ordered checked initialization

A chosen stored word survives all later disjoint writes; earlier writes may
alias it. This local composition does not choose metadata addresses or assume
global isolation. It reuses the existing byte writer and checked read/store
proofs, retaining complete state and every subsequent observation.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.WordSequence

/-- Split the ordered memory result at any matching prefix. -/
theorem memory_append (bytes : Environment.Memory) (left right : List Scalar.Word)
    (front back : Scalar.Stack) (length : front.length = left.length) :
    memory bytes (left ++ right) (front ++ back) =
      memory (memory bytes left front) right back := by
  induction left generalizing bytes front with
  | nil =>
    have empty : front = [] := List.length_eq_zero_iff.mp length
    subst front
    rfl
  | cons address left ih =>
    cases front with
    | nil => simp only [List.length_nil, List.length_cons] at length; omega
    | cons value front =>
      simp only [List.cons_append, memory]
      apply ih
      simp only [List.length_cons] at length
      omega

/-- Arbitrary-length disjoint initialization preserves an existing full image. -/
theorem framed (bytes : Environment.Memory) (addresses : List Scalar.Word)
    (values : Scalar.Stack) (address value : Scalar.Word)
    (image : Environment.readMemory bytes address.toNat 32 = Semantics.wordBytes value.toNat)
    (separate : ∀ destination ∈ addresses,
      address.toNat + 32 ≤ destination.toNat ∨ destination.toNat + 32 ≤ address.toNat) :
    Environment.readMemory (memory bytes addresses values) address.toNat 32 =
      Semantics.wordBytes value.toNat := by
  induction addresses generalizing bytes values with
  | nil => exact image
  | cons destination addresses ih =>
    cases values with
    | nil => exact image
    | cons word values =>
      apply ih
      · apply WordImage.framed bytes address value destination.toNat
          (Semantics.wordBytes word.toNat) image
        simpa only [Environment.wordBytes_length] using separate destination (by simp)
      · intro other member
        exact separate other (by simp only [List.mem_cons]; exact Or.inr member)

/-- Read the actual value at an arbitrary sequence position. Earlier writes are
unrestricted; only later writes must be disjoint from this particular image. -/
theorem image_at (bytes : Environment.Memory) (left right : List Scalar.Word)
    (front back : Scalar.Stack) (address value : Scalar.Word)
    (length : front.length = left.length)
    (separate : ∀ destination ∈ right,
      address.toNat + 32 ≤ destination.toNat ∨ destination.toNat + 32 ≤ address.toNat) :
    Environment.readMemory (memory bytes (left ++ address :: right) (front ++ value :: back))
      address.toNat 32 = Semantics.wordBytes value.toNat := by
  rw [memory_append bytes left (address :: right) front (value :: back) length]
  exact framed _ right back address value
    (WordImage.written (memory bytes left front) address value) separate

/-- Actual initialization followed by readback of any surviving stored word.
Neither the image nor a successful execution is an input premise. -/
theorem readback (before after : List UInt8) (s : State)
    (left right : List Scalar.Word) (front back tail : Scalar.Stack)
    (address value : Scalar.Word) (frontLength : front.length = left.length)
    (backLength : back.length = right.length)
    (capacity : (front ++ value :: back).length + tail.length + 1 ≤ 1024)
    (separate : ∀ destination ∈ right,
      address.toNat + 32 ≤ destination.toNat ∨ destination.toNat + 32 ≤ address.toNat) :
    checkedAdvance (2 * (left ++ address :: right).length + 2)
      (before ++ (encode (code (left ++ address :: right) ++ WordRead.code address) ++ after))
      (s.withControl ⟨before.length, (front ++ value :: back) ++ tail⟩) =
      some (result s (before.length + 34 * (left ++ address :: right).length + 34)
        (left ++ address :: right) (front ++ value :: back) (value :: tail), none) := by
  have lengths : (front ++ value :: back).length = (left ++ address :: right).length := by
    simp only [List.length_append, List.length_cons, frontLength, backLength]
  have first := placed before (encode (WordRead.code address) ++ after) s
    (left ++ address :: right) (front ++ value :: back) tail lengths capacity
  have second := WordRead.placed (before ++ encode (code (left ++ address :: right))) after
    (result s 0 (left ++ address :: right) (front ++ value :: back) tail)
    address value tail (image_at s.data.memory left right front back address value frontLength separate)
    (by simp only [List.length_append, List.length_cons] at capacity; omega)
  rw [checkedAdvance_add]
  simp only [encode_append, List.append_assoc] at *
  rw [first]
  simp only [Option.bind_some, resume]
  simpa only [List.length_append, width, result, State.withControl] using second

/-- All observation kinds are transported through actual initialization/readback. -/
theorem readback_observes_iff (before after : List UInt8) (s : State)
    (left right : List Scalar.Word) (front back tail : Scalar.Stack)
    (address value : Scalar.Word) (frontLength : front.length = left.length)
    (backLength : back.length = right.length)
    (capacity : (front ++ value :: back).length + tail.length + 1 ≤ 1024)
    (separate : ∀ destination ∈ right,
      address.toNat + 32 ≤ destination.toNat ∨ destination.toNat + 32 ≤ address.toNat)
    (observation : ByteObservation) :
    ObservesBytes
      (before ++ (encode (code (left ++ address :: right) ++ WordRead.code address) ++ after))
      (s.withControl ⟨before.length, (front ++ value :: back) ++ tail⟩) observation ↔
    ObservesBytes
      (before ++ (encode (code (left ++ address :: right) ++ WordRead.code address) ++ after))
      (result s (before.length + 34 * (left ++ address :: right).length + 34)
        (left ++ address :: right) (front ++ value :: back) (value :: tail)) observation :=
  observesBytes_prefix_iff _ _ _ _
    (readback before after s left right front back tail address value
      frontLength backLength capacity separate) observation

#print axioms memory_append
#print axioms framed
#print axioms image_at
#print axioms readback
#print axioms readback_observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.WordSequence
