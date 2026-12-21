import Solidity.Storage.Representation.Transport
import Solidity.Backend.Environment.Composition
import Solidity.Backend.Failure.Slice
import Solidity.Backend.Selection.ExecutionTrace

/-! A concrete capacity counterexample: an actual fetched backward loop grows
its stack forever in the raw machine, but produces a finite checked fault.
An empty initial stack suffices. This is not a source/compiler loop claim. -/
namespace Solidity.Examples.Backend.BytesFullMachine.OverflowLoop

open Solidity Backend
open Backend.Passes.Bytes.FullMachine
open Backend.Passes.Bytes.FullMachine.V2

def program : Program :=
  [.op .JUMPDEST, .push ⟨0, by decide⟩ #v[],
   .push ⟨0, by decide⟩ #v[], .op .JUMP]

def code : List UInt8 := encode program

/-- The four real instructions leave one extra stack word and execute the backedge. -/
theorem iteration (s : V2.State) :
    advance 4 code { s with pc := 0 } =
      some ({ s with pc := 0, data := { s.data with stack := 0 :: s.data.stack } }, none) := by
  have dest : validJumpdest code 0 = true := by
    simpa only [List.append_nil, offset, List.take_zero, size, List.map_nil, List.sum_nil]
      using validJumpdest_encode_append program [] (k := 0) (by rfl)
  change validJumpdest [Op.JUMPDEST.code, pushCode 0, pushCode 0, Op.JUMP.code] 0 = true at dest
  simp [advance, runFor, step, effect, component, liftControl, State.control, State.withControl,
    LabelExec.effect, Scalar.step, Scalar.numericStep, Scalar.immediate,
    code, program, encode, Instr.encode, Instr.size, Creation.fetch,
    Op.pushWidth_code, Op.ofCode_code, pushWidth_pushCode, ofBytesBE, dest, resume]

/-- Expected iteration endpoints, not another instruction evaluator. -/
def afterRounds (s : V2.State) (n : Nat) : V2.State :=
  { s with pc := 0, data := { s.data with stack := List.replicate n 0 ++ s.data.stack } }

/-- Raw composition retains the complete memory, storage and frame at every round. -/
theorem rounds (s : V2.State) (n : Nat) :
    advance (n * 4) code { s with pc := 0 } = some (afterRounds s n, none) := by
  induction n with
  | zero => simp only [Nat.zero_mul, advance, runFor, afterRounds, List.replicate_zero, List.nil_append]
  | succ n ih =>
    simp only [advance] at ih ⊢
    rw [Nat.succ_mul, runFor_add, ih]
    simp only [Option.bind_some, resume]
    simpa only [advance, afterRounds, List.replicate_succ, List.cons_append]
      using iteration (afterRounds s n)

/-- Arbitrarily long raw continuing prefixes follow from actual four-step rounds. -/
theorem forever (s : V2.State) : ContinuesForever code { s with pc := 0 } := by
  intro n
  have long := rounds s n
  have split : n * 4 = n + (n * 4 - n) := by omega
  have composition : advance (n * 4) code { s with pc := 0 } =
      (advance n code { s with pc := 0 }).bind (resume (advance (n * 4 - n) code)) := by
    exact (congrArg (fun k => advance k code { s with pc := 0 }) split).trans
      (runFor_add (step code) n (n * 4 - n) _)
  rw [composition] at long
  cases first : advance n code { s with pc := 0 } with
  | none => simp only [first, Option.bind_none, reduceCtorEq] at long
  | some result =>
    obtain ⟨t, outcome⟩ := result
    cases outcome with
    | none => exact ⟨t, rfl⟩
    | some outcome =>
      simp only [first, Option.bind_some, resume, Option.some.injEq,
        Prod.mk.injEq, reduceCtorEq, and_false] at long

/-- An algebraic overflow witness avoids evaluating thousands of instructions. -/
theorem finite_fault (s : V2.State) :
    ∃ n t, checkedAdvance n code { s with pc := 0 } = some (t, some .fault) := by
  apply (raw_forever_fault_iff_overflow code _ (forever s)).mpr
  refine ⟨1025 * 4, afterRounds s 1025, rounds s 1025, ?_⟩
  simp only [afterRounds, List.length_append, List.length_replicate]
  omega

/-- This raw infinite loop is not a checked divergent execution. -/
theorem not_divergent (s : V2.State) : ¬ Diverges code { s with pc := 0 } := by
  obtain ⟨n, t, faulted⟩ := finite_fault s
  exact not_diverges_of_exit code _ t n .fault faulted

/-- The distinction holds from a valid empty stack, not only an oversized entry. -/
theorem empty_stack_control (s : V2.State) :
    let initial := { s with pc := 0, data := { s.data with stack := [] } }
    initial.data.stack.length = 0 ∧ ContinuesForever code initial ∧
      (∃ n t, checkedAdvance n code initial = some (t, some .fault)) ∧
      ¬ Diverges code initial := by
  let empty := { s with data := { s.data with stack := [] } }
  exact ⟨rfl, forever empty, finite_fault empty, not_divergent empty⟩

/-- A closed zero-memory/store/frame witness makes the empty-stack control inhabited. -/
theorem empty_stack_counterexample :
    ∃ s : V2.State, s.data.stack.length = 0 ∧ ContinuesForever code s ∧
      (∃ n t, checkedAdvance n code s = some (t, some .fault)) ∧ ¬ Diverges code s := by
  let zero := environmentWord (0 : Scalar.Word)
  let initial : V2.State :=
    { pc := 0, data := { stack := [], memory := fun _ => 0 }, storage := fun _ => zero,
      frame := ⟨Environment.account zero, Environment.account zero,
        zero, zero, fun _ => zero⟩ }
  exact ⟨initial, rfl, forever initial, finite_fault initial, not_divergent initial⟩

#print axioms empty_stack_counterexample
#print axioms iteration
#print axioms rounds
#print axioms forever
#print axioms finite_fault
#print axioms not_divergent
#print axioms empty_stack_control

end Solidity.Examples.Backend.BytesFullMachine.OverflowLoop
