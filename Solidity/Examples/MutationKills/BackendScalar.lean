import Solidity.Backend.Scalar.Capacity

/-!
# Mutation kills: compiled scalar arithmetic

Each theorem states a property of a definition of `Backend/Scalar/Capacity.lean` or
`Backend/Scalar/Heights.lean` that one small change of the definition breaks, although the
modules using the definition still checked under it (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).  The docstrings name the change.
-/

namespace Solidity.MutationKillsBackendScalar

open Solidity.Backend Solidity.Backend.Scalar

variable {op : BinOp} {p : PrimTy} {h : op.accepts p = true} {c : CheckedCertificate op p h}
  {a b : p.Denote} {tail : Stack}

/-- The test bytes of a checked operation decode to its failure test.
Mutant: `CheckedInvocation.testBytes` encodes the body. -/
theorem testBytes_decode (v : CheckedInvocation c a b tail) :
    Backend.decode v.testBytes = some c.test :=
  Backend.decode_encode c.test

/-- The body bytes of a checked operation decode to its arithmetic.
Mutant: `CheckedInvocation.bodyBytes` encodes the test. -/
theorem bodyBytes_decode (v : CheckedInvocation c a b tail) :
    Backend.decode v.bodyBytes = some c.body :=
  Backend.decode_encode c.body

/-- `numericDelta` charges no opcode a rise of the stack, including the opcodes outside
the numeric slice; `stackDelta` charges PUSH and DUP separately.  Mutant: an opcode
outside the slice raises the height by one. -/
theorem numericDelta_nonpos (o : Op) : numericDelta o ≤ 0 := by
  unfold numericDelta
  repeat' split
  all_goals decide

end Solidity.MutationKillsBackendScalar

/-- info: 'Solidity.MutationKillsBackendScalar.testBytes_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendScalar.testBytes_decode
/-- info: 'Solidity.MutationKillsBackendScalar.bodyBytes_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendScalar.bodyBytes_decode
/-- info: 'Solidity.MutationKillsBackendScalar.numericDelta_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.MutationKillsBackendScalar.numericDelta_nonpos
