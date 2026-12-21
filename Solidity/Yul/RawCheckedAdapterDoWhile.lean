import Solidity.Yul.RawCheckedAdapter
import Solidity.Yul.RawSourceAdapterDoWhile

/-! Body-first loop composition over checked executable statement producers.
Break skips the guard; normal/continue evaluate it on the exact postbody frame.
Source agreement uses the real fuel induction and checked/coherent premises. -/
namespace Solidity.Yul.RawCheckedAdapterDoWhile

def run {ctx returns modifier u condition stmt}
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (inside : RawCheckedAdapter.Adapter ctx returns modifier u stmt)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    let body := inside.run pipeline n state
    match body.1 with
    | .error halt => (.error halt,body.2)
    | .ok flow => match flow with
      | .break_ _ => (.ok (),body.2)
      | .normal | .continue_ _ =>
        RawSourceAdapterDoWhile.after test (run test inside pipeline n) n body.2
      | .leave_ impossible => nomatch impossible

end Solidity.Yul.RawCheckedAdapterDoWhile

namespace Solidity.Yul.RawCheckedAdapterDoWhile





end Solidity.Yul.RawCheckedAdapterDoWhile
