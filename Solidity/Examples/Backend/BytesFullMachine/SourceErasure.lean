import Solidity.Backend.AbiWorld.PublicCompilerTotal
import Solidity.Backend.Failure.Observe

/-! A code-only observation cannot recover source distinctions erased by the
existing compiler. This control preserves the accepted domain and compiler;
it does not rule out a source-aware producer or assert byte agreement. -/
namespace Solidity.Examples.Backend.BytesFullMachine.SourceErasure

open Solidity
open Backend.AbiWorld.PublicCompilerTotal
open Backend.Failure

def contract : Contract := { vars := [] }
def initial : State contract [] := State.init contract

def requires : Prog contract [] [] := .cons (.require (.simple (.bool false))) .nil
def asserts : Prog contract [] [] := .cons (.assert (.simple (.bool false))) .nil

theorem requires_accepted : ProgOk [] requires := .cons (.require (.bool false)) .nil
theorem asserts_accepted : ProgOk [] asserts := .cons (.assert (.bool false)) .nil

/-- Identical intrinsic code for every base, not just one sample encoding. -/
theorem erased_code (base : Nat) :
    Evm.compileProg base requires = Evm.compileProg base asserts := rfl

theorem requires_result : requires.run initial = .error .revert := rfl
theorem asserts_result : asserts.run initial = .error .panic := rfl

/-- Full source execution retains distinct, exact terminal payloads. -/
theorem requires_observation :
    ResultObserves (fun _ => []) (requires.run initial) (.revert []) := by
  rw [requires_result]
  exact .failure .empty

theorem asserts_observation :
    ResultObserves (fun _ => []) (asserts.run initial)
      (.revert (Semantics.encodePanic 1)) := by
  rw [asserts_result]
  exact .failure .panic

/-- Any deterministic observer of erased code alone fails one accepted case.
An identical fixed entry can be closed over by `observe`; no byte model or
particular selection algorithm is assumed here. -/
theorem no_code_only_observer (base : Nat) (observe : List Evm.Instr → Roadmap.Outcome) :
    ¬ (ResultObserves (fun _ => []) (requires.run initial)
          (observe (Evm.compileProg base requires)) ∧
       ResultObserves (fun _ => []) (asserts.run initial)
          (observe (Evm.compileProg base asserts))) := by
  rintro ⟨hr, ha⟩
  have er := requires_observation.functional hr
  have ea := asserts_observation.functional ha
  rw [erased_code base] at er
  have unequal : Roadmap.Outcome.revert (Semantics.encodePanic 1) ≠ .revert [] := by decide
  exact unequal (ea.trans er.symm)

#print axioms requires_accepted
#print axioms asserts_accepted
#print axioms erased_code
#print axioms requires_result
#print axioms asserts_result
#print axioms requires_observation
#print axioms asserts_observation
#print axioms no_code_only_observer

end Solidity.Examples.Backend.BytesFullMachine.SourceErasure
