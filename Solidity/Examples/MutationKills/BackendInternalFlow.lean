import Solidity.Backend.InternalFlow.RuntimeFrameInterfaceV3
import Solidity.Backend.InternalFlow.RuntimeFrameNested
import Solidity.Backend.InternalFlow.RuntimeFrameP1LangV2
import Solidity.Backend.InternalFlow.RuntimeFrameCodeEquality

/-!
# Mutation kills: runtime frames of internal calls

Each theorem states a property of a definition under `Backend/InternalFlow/` that fails
under a one-change mutant of that definition, although every module using the definition
still checked under it (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.BackendInternalFlow
open Evm Backend.InternalFlow.RuntimeFrame

variable {C : Contract}

/-- The flat code comparison accepts a list whose instructions it all recognizes.
Mutant: two empty lists compare unequal, so no list is accepted. -/
theorem codeEquality_self (items : List Instr)
    (flat : ∀ item ∈ items, CodeEquality.instruction item item = true) :
    CodeEquality.code items items = true := by
  induction items with
  | nil => rfl
  | cons first rest ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨flat first (.head _), ih fun item inside => flat item (.tail _ inside)⟩

/-- The plan at depth `n` needs the scratch cells of depth `n`.
Mutant: it needs those of depth `0`. -/
theorem emissionAt_need {Γ Δ : Ctx} (plan : InterfaceV1.RecursiveEmission C Γ Δ) (n : Nat) :
    (plan.at n).need = plan.need n := rfl

/-- The plan at depth `n` has the heap cost of depth `n`.
Mutant: it has that of depth `0`. -/
theorem emissionAt_heapCost {Γ Δ : Ctx} (plan : InterfaceV1.RecursiveEmission C Γ Δ) (n : Nat) :
    (plan.at n).heapCost = plan.heapCost n := rfl

/-- Coverage of a family gives, at every depth, coverage by the plan of that depth.
Mutant: every depth is covered by the plan of depth `0`. -/
theorem familyCoverage_at {Γ Δ : Ctx} {b : Nat} {F : Frag Γ}
    {admitted : Nat → InterfaceV3.Admission C Γ} {plan : InterfaceV1.RecursiveEmission C Γ Δ}
    (covered : InterfaceV3.FamilyEntryCoverage b F admitted plan) (n : Nat) :
    InterfaceV3.EntryCoverage b F (admitted n) (plan.at n) := covered n

/-- Agreement of a family gives, at every depth, agreement with the domain of that depth.
Mutant: every approved domain agrees with the admitted domain of depth `0`. -/
theorem familyAgreement_at {Γ : Ctx} {approved admitted : Nat → InterfaceV3.Admission C Γ}
    (agreed : InterfaceV3.FamilyAdmissionAgreement approved admitted) (n : Nat) :
    InterfaceV3.AdmissionAgreement (approved n) (admitted n) := agreed n

/-- An accepted call is answered by a success with its output, a refused one by a revert
with its output.  Mutant: the two answers are swapped. -/
theorem callEvents_answer (r : CallRec) :
    (P1LangV2.callEvents r)[1]? = some (.answer
      (match r.success with | true => .success r.output | false => .revert r.output) none) := by
  cases h : r.success <;> simp only [P1LangV2.callEvents, h] <;> rfl

/-- A word that is an account address is observed as itself.
Mutant: the address is read from the high bits of the word. -/
theorem toAddress_of_lt (a : Fin W) (h : a.val < 2 ^ 160) :
    (P1LangV2.toAddress a).val = a.val := Nat.mod_eq_of_lt h

/-- The call depth of a conditional counts its `else` branch.
Mutant: only the `then` branch is counted. -/
theorem height_else {Γ Δ Ξ : Ctx} (condition : Val C Γ .bool) (thn : Prog C Γ Δ)
    (els : Prog C Γ Ξ) : Nested.height els ≤ Nested.statementHeight (.ite condition thn els) :=
  Nat.le_max_right _ _

/-- The call depth of a block counts every statement after the first.
Mutant: only the first statement is counted. -/
theorem height_rest {Γ Δ Ξ : Ctx} (s : Stmt C Γ Δ) (rest : Prog C Δ Ξ) :
    Nested.height rest ≤ Nested.height (.cons s rest) := Nat.le_max_right _ _

/-- `f();` with an empty body: one internal call. -/
def callOnce : Stmt C [] [] := .call "f" .nil .none (.nil : Prog C [] [])

/-- A program with one internal call is compiled.
Mutant: the depth is counted one short, and the call is refused. -/
theorem compile_callOnce : (Nested.compile (C := C) 1 (Frag.init []) (.cons callOnce .nil)).isSome = true := rfl

end Solidity.Examples.MutationKills.BackendInternalFlow

/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.codeEquality_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.codeEquality_self
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.emissionAt_need' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.emissionAt_need
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.emissionAt_heapCost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.emissionAt_heapCost
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.familyCoverage_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.familyCoverage_at
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.familyAgreement_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.familyAgreement_at
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.callEvents_answer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.callEvents_answer
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.toAddress_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.toAddress_of_lt
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.height_else' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.height_else
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.height_rest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.height_rest
/-- info: 'Solidity.Examples.MutationKills.BackendInternalFlow.compile_callOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalFlow.compile_callOnce
