import Solidity.Backend.Passes.Bytes.FullMachine.CheckFragmentTrace
import Solidity.Backend.Failure.Observe
import Solidity.Evm.MemoryLoopCompile

/-! The static check tag retains the original typed require/assert distinction.
The source condition's false evaluation is an explicit local fact; compiling
that evaluation into the byte entry word is not asserted here. No runtime source
result, desired payload or observation is an artifact-construction input. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment

/-- Select existing source syntax, not a replacement source evaluator. -/
def source (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) : Solidity.Prog C Γ Γ :=
  if assertion then .cons (.assert condition) .nil else .cons (.require condition) .nil

/-- The original typed semantics determines the statically selected failure bytes. -/
theorem source_false_observed (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) (σ : Solidity.State C Γ)
    (evaluated : condition.evalT σ = .ok false)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8) :
    Failure.ResultObserves encodeReturn ((source assertion condition).run σ)
      (input assertion).observation := by
  cases assertion with
  | false =>
    have halt : (Solidity.Stmt.require condition).run σ = .error .revert :=
      Failure.require_false_intrinsic condition σ evaluated
    change Failure.ResultObserves encodeReturn
      ((Solidity.Prog.cons (.require condition) .nil).run σ) (.revert [])
    rw [Evm.Memory.Loops.source_cons_halt halt]
    exact .failure .empty
  | true =>
    have halt : (Solidity.Stmt.assert condition).run σ = .error .panic :=
      Failure.assert_false_intrinsic condition σ evaluated
    change Failure.ResultObserves encodeReturn
      ((Solidity.Prog.cons (.assert condition) .nil).run σ) (.revert (Semantics.encodePanic 1))
    rw [Evm.Memory.Loops.source_cons_halt halt]
    exact .failure .panic

/-- Static source provenance and actual artifact execution retain the same failure
payload. The complete reached byte state remains in the bidirectional observation. -/
theorem false_agrees (assertion : Bool) {C : Contract} {Γ : Ctx}
    (condition : Val C Γ .bool) (σ : Solidity.State C Γ)
    (evaluated : condition.evalT σ = .ok false)
    (encodeReturn : Solidity.Out C σ.H Γ → List UInt8)
    (suffix : Program) (tail : Scalar.Stack) (s : State)
    (capacity : tail.length + 2 ≤ 1024) :
    ∃ final, Failure.ResultObserves encodeReturn ((source assertion condition).run σ)
        (input assertion).observation ∧
      ∀ observation, ObservesBytes (encode (artifact assertion suffix).code)
        (s.withControl ⟨0, 0 :: tail⟩) observation ↔
        observation = .finite final (.completed (input assertion).observation) := by
  obtain ⟨_, _, actual⟩ := false_observes_iff assertion suffix tail s capacity
  exact ⟨_, source_false_observed assertion condition σ evaluated encodeReturn, actual⟩

#print axioms source_false_observed
#print axioms false_agrees

end Solidity.Backend.Passes.Bytes.FullMachine.V2.CheckFragment
