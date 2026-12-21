import Solidity.Backend.Passes.Bytes.Stage

/-! Exact scalar underflow classification, reusing the existing arity-domain
and short-stack proofs rather than copying numeric or stack opcode cases. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2

/-- Every scalar instruction with an arity fails exactly on insufficient operands.
This concerns raw scalar failure; checked capacity faults remain separate. -/
theorem scalar_failure_iff (i : Instr) (consumed produced : Nat) (stack : Scalar.Stack)
    (row : LabelExec.arity i = some (consumed, produced)) :
    Scalar.step i stack = none ↔ stack.length < consumed := by
  constructor
  · intro failed
    by_cases short : stack.length < consumed
    · exact short
    obtain ⟨next, actual, _⟩ := LabelExec.arity_domain i consumed produced
      (stack.length - consumed) stack row (by omega)
    rw [failed] at actual
    cases actual
  · exact Bytes.step_short i consumed produced stack row

#print axioms scalar_failure_iff

end Solidity.Backend.Passes.Bytes.FullMachine.V2
