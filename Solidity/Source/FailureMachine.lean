import Solidity.Source.Eval
import Solidity.Source.FailurePrimitives

namespace Solidity.Source.FailureExecution
open EM
variable {E : Env} {Γ : RCtx}

def emit (plan : RuntimePlan) (event : Roadmap.Event) : EM E Γ Unit :=
  Source.emitEvent event plan

theorem check_none : (check none : EM E Γ Unit) = pure () := rfl
theorem pending_none : (pending none : EM E Γ Bool) = pure false := rfl
theorem frame_none {α : Type} (body : EM E Γ α) : frame none body = body := rfl
theorem emit_none (event : Roadmap.Event) :
    (emit none event : EM E Γ Unit) = modSt fun s => { s with events := s.events ++ [event] } := rfl

/- BEGIN GENERATED H16 AXIOM PINS -/
/-- info: 'Solidity.Source.FailureExecution.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.check
/-- info: 'Solidity.Source.FailureExecution.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.pending
/-- info: 'Solidity.Source.FailureExecution.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.frame
/-- info: 'Solidity.Source.FailureExecution.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.FailureExecution.emit
/- END GENERATED H16 AXIOM PINS -/

end Solidity.Source.FailureExecution
