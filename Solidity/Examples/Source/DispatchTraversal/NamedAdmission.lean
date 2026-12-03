import Solidity.Source.AssumptionV2.DispatchTraversal

/-! Named-call admission controls through actual dispatch computation. Primitive
Source errors here are distinct from recursive assumption-refusal receipts.
These controls do not establish aggregate traversal or lowerLoopsCorrect. -/
namespace Solidity.Examples.Source.DispatchTraversal.NamedAdmission
open Solidity.Source Solidity.Source.AssumptionV2
open Solidity.Roadmap Solidity.Source.EM

/-- Actual Solidity lookup excludes missing signatures. Thus the defensive
`signature` error arm is unreachable, rather than a realizable admission case. -/
theorem picked_has_signature {E} (G : Glob E) (F : Fr) (input : Bytes) (d : Decl)
    (picked : G.pickFn F input = some d) : d.fnSig E ≠ none := by
  have accepted := List.find?_some picked
  intro missing
  simp only [missing, Bool.and_false, Bool.false_eq_true] at accepted

/-- The defensive missing-signature arm computes this exact error and state.
Its lookup/signature premises cannot jointly hold (see picked_has_signature). -/
theorem missing_signature {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d) (before : State E [])
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = none) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.stuck "signature")), before) := by
  simp only [DispatchStep.run, picked, nonempty, signature, AM.halt]
  rfl

/-- A nonpayable Solidity call rejects value before checking calldata or
running any decoder or internal callback. -/
theorem nonpayable_value {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps rs) (before : State E [])
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = some (ps, rs))
    (payment : (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.revert [])), before) := by
  simp only [DispatchStep.run, picked, nonempty, signature, payment, ↓reduceIte]
  rfl

/-- After accepting payment, insufficient Solidity argument calldata reverts
without decoding or calling the internal function. -/
theorem short_calldata {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps rs) (before : State E [])
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = some (ps, rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true)
    (short : input.length < 4 + 32 * ps.length) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source (.revert [])), before) := by
  simp only [DispatchStep.run, picked, nonempty, signature, payment, short, ↓reduceIte, pure_bind]
  rfl

/-- A Solidity argument decoder's primitive failure is forwarded exactly,
including all decoder effects. Arbitrary callbacks show that no internal call
is needed on this path; the failure cannot become a recursive refusal. -/
theorem decoder_failure {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path input d ps rs) (before after : State E []) (why : Solidity.Source.Halt)
    (picked : G.pickFn F input = some d) (nonempty : input.isEmpty = false)
    (signature : d.fnSig E = some (ps, rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true)
    (length : ¬ input.length < 4 + 32 * ps.length)
    (decoded : (decodeArgs (E := E) (input.drop 4) ps 0).run before =
      (.error why, after)) :
    (DispatchStep.run G F n callbacks path input).run before =
      (.error (.source why), after) := by
  simp only [DispatchStep.run, picked, nonempty, signature, payment, length,
    ↓reduceIte, Bool.false_eq_true, pure_bind]
  rw [AM.run_bind, AM.lift_run, decoded]
  rfl

/-- Retained conditional equation with an impossible one-byte lookup premise.
It supplies no admission or ordering coverage: actual selectors have four bytes.
The meaningful additive control is `payment_before_length` below. -/
example {E} (G : Glob E) (callbacks : DispatchCalls G) (n F path d rs)
    (before : State E []) (picked : G.pickFn F [1] = some d)
    (signature : d.fnSig E = some ([.bool], rs))
    (payment : (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (DispatchStep.run G F n callbacks path [1]).run before =
      (.error (.source (.revert [])), before) :=
  nonpayable_value G callbacks n F path _ d _ rs before picked rfl signature payment

/-- A matching Solidity selector has exactly four bytes. For a Boolean
argument its word is missing, but payment rejection wins before length admission. -/
theorem payment_before_length {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path d rs) (before : State E [])
    (picked : G.pickFn F (G.selector (sigOf E.layout d.name [.bool])) = some d)
    (signature : d.fnSig E = some ([.bool], rs))
    (payment : (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (G.selector (sigOf E.layout d.name [.bool])).length = 4 ∧
    (G.selector (sigOf E.layout d.name [.bool])).length < 4 + 32 * ([.bool] : List STy).length ∧
    (DispatchStep.run G F n callbacks path (G.selector (sigOf E.layout d.name [.bool]))).run before =
      (.error (.source (.revert [])), before) := by
  have size : (G.selector (sigOf E.layout d.name [.bool])).length = 4 := by
    simp only [Glob.selector, List.length_take, wordBytes_length]
    rfl
  have nonempty : (G.selector (sigOf E.layout d.name [.bool])).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro empty
    rw [empty] at size
    contradiction
  refine ⟨size, ?_, nonpayable_value G callbacks n F path _ d _ rs before
    picked nonempty signature payment⟩
  rw [size]
  decide

/-- The decoder accepts this model-level zero offset, allocates, and then
rejects the Boolean word, regardless of any remaining argument types. -/
private theorem decode_alloc_then_reject {E} (before : State E []) (tail : List STy) :
    (decodeArgs (E := E) (List.replicate 32 0 ++ List.replicate 31 0 ++ [2])
      (.bytes .memory :: .bool :: tail) 0).run before =
      (.error (.revert []), (before.1, {before.2 with heap :=
        (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := by
  let data : Bytes := List.replicate 32 0 ++ List.replicate 31 0 ++ [2]
  let after : State E [] := (before.1, {before.2 with heap :=
    (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})
  have first : (AM.lift (decodeArg data 0 (.bytes .memory))).run before =
      (.ok (.memRef rfl before.2.heap.next), after) := rfl
  have second : (AM.lift (decodeArgs data (.bool :: tail) 1)).run after =
      (.error (.source (.revert [])), after) := by rfl
  have computed : (AM.lift (decodeArgs data (.bytes .memory :: .bool :: tail) 0)).run before =
      (.error (.source (.revert [])), after) := by
    rw [decodeArgs, AM.lift_bind, AM.run_bind, first]
    simp only [AM.lift_bind, AM.run_bind, second]
  have forgotten := congrArg AM.forget computed
  rw [AM.lift_run, AM.forget_inject] at forgotten
  exact Option.some.inj forgotten

/-- Concrete Solidity `f(bytes memory, bool)`: the first argument allocates an
empty byte string from the model-accepted zero offset, then Boolean word 2
is refused by the ABI decoder.
The allocation survives in the exact primitive-revert state, before callbacks. -/
theorem allocated_decoder_rejection {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path d rs) (before : State E [])
    (picked : G.pickFn F
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2]) = some d)
    (signature : d.fnSig E = some ([.bytes .memory, .bool], rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (DispatchStep.run G F n callbacks path
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2])).run before =
      (.error (.source (.revert [])),
        (before.1, {before.2 with heap :=
          (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := by
  apply decoder_failure G callbacks n F path _ d _ rs before _ (.revert [])
    picked rfl signature payment (by decide)
  exact decode_alloc_then_reject before []

/-- Solidity length admission wins over a decoder that would allocate and
then reject Boolean word 2. Comparing complete states makes the ordering
observable even though both failures have the primitive revert tag. -/
theorem length_before_decoder {E} (G : Glob E) (callbacks : DispatchCalls G)
    (n F path d rs) (before : State E [])
    (picked : G.pickFn F
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2]) = some d)
    (signature : d.fnSig E = some ([.bytes .memory, .bool, .bool, .bool], rs))
    (payment : ¬ (F.value.val ≠ 0 && d.fnMut != some .payable) = true) :
    (DispatchStep.run G F n callbacks path
      ([1, 2, 3, 4] ++ List.replicate 32 0 ++ List.replicate 31 0 ++ [2])).run before =
      (.error (.source (.revert [])), before) ∧
    (decodeArgs (E := E)
      (List.replicate 32 0 ++ List.replicate 31 0 ++ [2])
      [.bytes .memory, .bool, .bool, .bool] 0).run before =
      (.error (.revert []), (before.1, {before.2 with heap :=
        (before.2.heap.alloc ⟨.bytes .memory, Data.bytes []⟩).1})) := by
  constructor
  · exact short_calldata G callbacks n F path _ d _ rs before picked rfl signature payment (by decide)
  · exact decode_alloc_then_reject before [.bool, .bool]

end Solidity.Examples.Source.DispatchTraversal.NamedAdmission
