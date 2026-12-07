import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.ProducerRing
import Solidity.Syntax.Splice
import Solidity.Semantics.Run

/-! Kernel controls over intrinsic programs emitted by the production quotation.
These controls do not certify the opaque elaborator execution receipt. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing

private def C : Contract := contract!{}

private def unsignedAdd := sol[C]{
  uint8 x = 255; uint8 y = 1; unchecked { x = x + y; };
}

private def signedAdd := sol[C]{
  int8 x = 127; int8 y = 1; unchecked { x = x + y; };
}

private def unsignedSub := sol[C]{
  uint8 x = 0; uint8 y = 1; unchecked { x = x - y; };
}

private def signedMul := sol[C]{
  int8 x = 64; int8 y = 2; unchecked { x = x * y; };
}

/-- Unsigned overflow writes the aliased left operand. -/
theorem unsigned_add_alias :
    ((Prog.run (State.init C) unsignedAdd).toOption.map fun out =>
      (TEnv.get (show Idx [.val .uint, .val .uint] (.val .uint) from .there .here) out.st.env).val) = some 0 := by rfl

/-- Signed overflow executes the producer cast captures. -/
theorem signed_add_alias :
    ((Prog.run (State.init C) signedAdd).toOption.map fun out =>
      (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int, .val .int] (.val .int) from .there (.there (.there (.there .here)))) out.st.env).val) = some (-128) := by decide +kernel

/-- Unsigned subtraction underflow retains the destination/operand alias. -/
theorem unsigned_sub_alias :
    ((Prog.run (State.init C) unsignedSub).toOption.map fun out =>
      (TEnv.get (show Idx [.val .uint, .val .uint] (.val .uint) from .there .here) out.st.env).val) = some 255 := by rfl

/-- Signed multiplication overflow retains the destination/operand alias. -/
theorem signed_mul_alias :
    ((Prog.run (State.init C) signedMul).toOption.map fun out =>
      (TEnv.get (show Idx [.val .int, .val .uint, .val .uint, .val .int, .val .int] (.val .int) from .there (.there (.there (.there .here)))) out.st.env).val) = some (-128) := by decide +kernel

#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.uncheck_assignment
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.lower_assignment
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.chain_assignment
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.signedAtValue_run
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.signedAtValue_eq_cast
#print axioms Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerRing.signedAt_assignment_eq
#print axioms unsigned_add_alias
#print axioms signed_add_alias
#print axioms unsigned_sub_alias
#print axioms signed_mul_alias

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerRing
