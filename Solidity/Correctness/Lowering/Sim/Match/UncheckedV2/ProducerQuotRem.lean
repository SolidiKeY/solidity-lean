import Solidity.Syntax.Elab.Lower

/-! Exact raw-input lowering boundaries for quotient and remainder.
These equations do not assert elaboration success or a Source simulation. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerQuotRem

/-- One unchecked local quotient/remainder assignment. All names may alias. -/
def raw (rem : Bool) (dest left right : String) : List RawStmt :=
  [.unchecked [.assign (.name dest)
    (.binop (if rem then .mod else .div) (.name left) (.name right))]]

/-- Loop lowering retains the exact input and both complete state layers,
for either operator and every fresh-name implementation and return context. -/
theorem raw_lower [FreshNames] (rem : Bool) (dest left right : String)
    (rs : Option (List String)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (((lowerLoops rs (raw rem dest left right)).run sc).run st).run memo =
      .ok ((raw rem dest left right, st), memo) := by
  simp only [raw, lowerLoops, LowerKernel.fixed.1, LowerKernel.listStep,
    LowerKernel.fixed.2.1, LowerKernel.stmtStep, LowerKernel.stmtOutside,
    LowerKernel.stmtInside]
  rfl

#print axioms raw_lower
end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerQuotRem
