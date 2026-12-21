import Solidity.Source.Eval
import Solidity.Source.FailurePrimitives

namespace Solidity.Source.FailureExecution
open EM
variable {E : Env} {Γ : RCtx}

def emit (plan : RuntimePlan) (event : Roadmap.Event) : EM E Γ Unit :=
  Source.emitEvent event plan


/-- info: 'Solidity.Source.FailureExecution.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.check
/-- info: 'Solidity.Source.FailureExecution.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.pending
/-- info: 'Solidity.Source.FailureExecution.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.frame
/-- info: 'Solidity.Source.FailureExecution.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.emit

end Solidity.Source.FailureExecution
