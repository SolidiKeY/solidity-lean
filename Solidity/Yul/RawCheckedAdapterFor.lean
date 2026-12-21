import Solidity.Yul.RawCheckedAdapterLoop
import Solidity.Yul.RawSourceAdapterFor

/-! Checked Source for composition with same-context initializer, present
condition and no post. Initializer control/error behavior and exact frames
follow existing Source evaluation; this is not general for admission. -/
namespace Solidity.Yul.RawCheckedAdapterFor

def run {ctx returns modifier u initial condition body}
    (initializer : RawCheckedAdapter.Adapter ctx returns modifier u initial)
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (inside : RawCheckedAdapter.Adapter ctx returns modifier u body)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    let first := initializer.run pipeline n state
    match first.1 with
    | .error halt => (.error halt,first.2)
    | .ok flow => match flow with
      | .normal => RawCheckedAdapterLoop.run test inside pipeline n first.2
      | .break_ _ | .continue_ _ => (.error (.stuck "for initializer"),first.2)
      | .leave_ impossible => nomatch impossible

end Solidity.Yul.RawCheckedAdapterFor

namespace Solidity.Yul.RawCheckedAdapterFor



end Solidity.Yul.RawCheckedAdapterFor
