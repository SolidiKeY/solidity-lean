import Solidity.Yul.RawCheckedAdapter
import Solidity.Yul.RawControlledWhile

/-! Checked Source while composition over actual executable body producers.
Normal/continue recurse at actual postbody frames; break exits.
Source agreement retains producer, checked-frame and coherence premises. -/
namespace Solidity.Yul.RawCheckedAdapterLoop

def run {ctx returns modifier u condition yes}
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (one : RawCheckedAdapter.Adapter ctx returns modifier u yes)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    let first := RawCondition.eval test n state
    match first.1 with
    | .error halt => (.error halt,first.2)
    | .ok choice => if choice then
      let body := one.run pipeline n first.2
      match body.1 with
      | .error halt => (.error halt,body.2)
      | .ok flow => match flow with
        | .normal | .continue_ _ => run test one pipeline n body.2
        | .break_ _ => (.ok (),body.2)
        | .leave_ impossible => nomatch impossible
      else (.ok (),first.2)

end Solidity.Yul.RawCheckedAdapterLoop

namespace Solidity.Yul.RawCheckedAdapterLoop




end Solidity.Yul.RawCheckedAdapterLoop
