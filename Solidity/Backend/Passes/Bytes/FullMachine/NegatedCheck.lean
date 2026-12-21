import Solidity.Backend.Passes.Bytes.FullMachine.ScalarCheckTrace
import Solidity.Backend.Passes.Bytes.FullMachine.CheckFragmentSource

/-! A concrete nonliteral source condition: the existing negatedTrue certificate.
Construction uses static code only. Source evaluation and layout are proved;
scalar bounds follow from the stated entry capacity. Full-domain production stays open. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.NegatedCheck

def conditionCode : Program := Scalar.literal .bool true ++ Scalar.booleanNot.code

theorem condition_size : size conditionCode = 34 := rfl

theorem condition_run (tail : Scalar.Stack) : Scalar.run conditionCode tail = some (0 :: tail) :=
  Scalar.negatedTrue_target (C := { vars := [] }) (Γ := []) tail

theorem condition_capacity (tail : Scalar.Stack) (room : tail.length + 1 ≤ 1024) :
    Scalar.stackBound conditionCode (tail.length : Int) = true := by
  change Scalar.stackBound [Scalar.pushWord 1, .op .ISZERO] (tail.length : Int) = true
  simp only [Scalar.stackBound, Scalar.heightTrace, Scalar.pushWord, Scalar.stackDelta,
    Scalar.numericDelta, Scalar.unary, Option.isSome_some, ↓reduceIte, Scalar.safeHeight, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, and_true]
  omega

theorem condition_fits (assertion : Bool) :
    size conditionCode + CheckFragment.destination assertion < 256 ^ 32 := by
  rw [condition_size]
  cases assertion <;> decide

def artifact (assertion : Bool) (suffix : Program) : Assembled Empty :=
  ScalarCheck.artifact conditionCode assertion suffix (condition_fits assertion)

theorem assembly (assertion : Bool) (suffix : Program) :
    assemble 0 LabelExec.emptyLink (SymbolicCheck.items conditionCode assertion suffix) =
      some (artifact assertion suffix) := ScalarCheck.assembly _ _ _ _

/-- Exact terminal state includes the emitter's byte writes, not just its payload. -/
theorem observes_iff (assertion : Bool) (suffix : Program) (tail : Scalar.Stack)
    (s : State) (capacity : tail.length + 2 ≤ 1024) :
    let body := Failure.emit 0 (CheckFragment.input assertion) ++ .op .JUMPDEST :: suffix
    let middle := s.withControl ⟨34 + (Instr.push (ScalarCheck.width conditionCode assertion suffix)
      (ScalarCheck.immediate conditionCode assertion suffix)).size + 1, tail⟩
    ∃ used, used ≤ body.length ∧ ∀ observation,
      ObservesBytes (encode (artifact assertion suffix).code) (s.withControl ⟨0, tail⟩) observation ↔
      observation = .finite (middle.withData (size (body.take used))
        { middle.data with memory := Failure.Slice.putBytes middle.data.memory 0 (CheckFragment.input assertion).bytes })
        (.completed (CheckFragment.input assertion).observation) := by
  have actual := ScalarCheck.false_observes_iff conditionCode assertion suffix
    (condition_fits assertion) tail tail (condition_run tail)
    (condition_capacity tail (by omega)) capacity s
  simpa only [condition_size] using actual

/-- Original nonliteral source failure and all actual assembled-byte observations.
Initial source/byte states are independent; global representation remains separate. -/
theorem source_agrees (assertion : Bool) {C : Contract} {Γ : Ctx}
    (σ : Solidity.State C Γ) (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (suffix : Program) (tail : Scalar.Stack) (s : State) (capacity : tail.length + 2 ≤ 1024) :
    ∃ final, Failure.ResultObserves encodeReturn
        ((CheckFragment.source assertion (.unop .not rfl rfl (.simple (.bool true)))).run σ)
        (CheckFragment.input assertion).observation ∧
      ∀ observation, ObservesBytes (encode (artifact assertion suffix).code)
        (s.withControl ⟨0, tail⟩) observation ↔
        observation = .finite final (.completed (CheckFragment.input assertion).observation) := by
  obtain ⟨_, _, observed⟩ := observes_iff assertion suffix tail s capacity
  exact ⟨_, CheckFragment.source_false_observed assertion _ σ
    (Scalar.negatedTrue_source σ) encodeReturn, observed⟩

#print axioms condition_run
#print axioms condition_capacity
#print axioms assembly
#print axioms observes_iff
#print axioms source_agrees
end Solidity.Backend.Passes.Bytes.FullMachine.V2.NegatedCheck
