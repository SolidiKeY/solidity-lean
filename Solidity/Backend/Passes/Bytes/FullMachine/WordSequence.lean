import Solidity.Backend.Passes.Bytes.FullMachine.WordWrite

/-!
# Reusable checked initialization of runtime words

Local component for `Solidity.Goals.compilerTotal` under H3146/H3153. Static
addresses alone determine code; values are consumed from the runtime stack.
Composition reuses actual checked stores and the unchanged byte writer. No
metadata layout, source of runtime operands or global entry relation is chosen.
-/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.WordSequence

/-- Only static addresses are emission inputs. -/
def code : List Scalar.Word → Program
  | [] => []
  | address :: addresses => WordWrite.code address ++ code addresses

/-- The memory produced by successive existing byte writes. Execution below
proves this result; this function is not a substitute instruction evaluator. -/
def memory (bytes : Environment.Memory) : List Scalar.Word → Scalar.Stack → Environment.Memory
  | address :: addresses, value :: values =>
      memory (Environment.writeBytes bytes address.toNat (Semantics.wordBytes value.toNat))
        addresses values
  | _, _ => bytes

def result (s : State) (pc : Nat) (addresses : List Scalar.Word)
    (values tail : Scalar.Stack) : State :=
  { s with pc := pc, data := ⟨tail, memory s.data.memory addresses values⟩ }

/-- Exact byte width, independent of runtime values. -/
theorem width (addresses : List Scalar.Word) :
    (encode (code addresses)).length = 34 * addresses.length := by
  induction addresses with
  | nil => rfl
  | cons address addresses ih =>
    have one : (encode (WordWrite.code address)).length = 34 := by
      rw [length_encode]
      rfl
    simp only [code, encode_append, List.length_append, one, ih, List.length_cons]
    omega

/-- Empty initialization has no capacity or memory precondition. -/
theorem empty (before after : List UInt8) (s : State) (tail : Scalar.Stack) :
    checkedAdvance 0 (before ++ (encode (code []) ++ after))
      (s.withControl ⟨before.length, tail⟩) =
      some (s.withControl ⟨before.length, tail⟩, none) := rfl

/-- Execute every store at any byte prefix, consuming exactly the supplied words.
The local capacity bound includes the temporary address push. -/
theorem placed (before after : List UInt8) (s : State)
    (addresses : List Scalar.Word) (values tail : Scalar.Stack)
    (length : values.length = addresses.length)
    (capacity : values.length + tail.length + 1 ≤ 1024) :
    checkedAdvance (2 * addresses.length) (before ++ (encode (code addresses) ++ after))
      (s.withControl ⟨before.length, values ++ tail⟩) =
      some (result s (before.length + 34 * addresses.length) addresses values tail, none) := by
  induction addresses generalizing before s values with
  | nil =>
    have empty : values = [] := List.length_eq_zero_iff.mp length
    subst values
    rfl
  | cons address addresses ih =>
    cases values with
    | nil => simp only [List.length_nil, List.length_cons] at length; omega
    | cons value values =>
      have lengths : values.length = addresses.length := by
        simp only [List.length_cons] at length
        omega
      have room : (values ++ tail).length + 2 ≤ 1024 := by
        simp only [List.length_cons] at capacity
        simp only [List.length_append]
        omega
      have first := WordWrite.placed before (encode (code addresses) ++ after)
        s address value (values ++ tail) room
      have second := ih (before ++ encode (WordWrite.code address))
        (WordWrite.result s 0 address value (values ++ tail)) values lengths (by
          simp only [List.length_cons] at capacity
          omega)
      have one : (encode (WordWrite.code address)).length = 34 := by
        rw [length_encode]
        rfl
      have steps : 2 * (address :: addresses).length = 2 + 2 * addresses.length := by
        simp only [List.length_cons]
        omega
      rw [steps, checkedAdvance_add]
      simp only [code, encode_append, List.append_assoc, List.cons_append] at *
      rw [first]
      simp only [Option.bind_some, resume]
      simp only [List.length_append, one, WordWrite.result, State.withControl,
        result, memory, List.length_cons] at second ⊢
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 34] using second

/-- All subsequent finite results, payloads, divergence and refusal are preserved
and reflected with the complete written memory and unchanged other fields. -/
theorem observes_iff (before after : List UInt8) (s : State)
    (addresses : List Scalar.Word) (values tail : Scalar.Stack)
    (length : values.length = addresses.length)
    (capacity : values.length + tail.length + 1 ≤ 1024) (observation : ByteObservation) :
    ObservesBytes (before ++ (encode (code addresses) ++ after))
      (s.withControl ⟨before.length, values ++ tail⟩) observation ↔
    ObservesBytes (before ++ (encode (code addresses) ++ after))
      (result s (before.length + 34 * addresses.length) addresses values tail) observation :=
  observesBytes_prefix_iff _ _ _ (2 * addresses.length)
    (placed before after s addresses values tail length capacity) observation

#print axioms empty
#print axioms width
#print axioms placed
#print axioms observes_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2.WordSequence
