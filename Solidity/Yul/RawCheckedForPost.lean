import Solidity.Yul.RawCheckedAdapter
import Solidity.Yul.RawSourceForPost

/-! Checked same-context Source for iterations with a present boolean post.
Reuses the existing post evaluator and exact Source horizon; this does not
supply initialized/context-growing for-loop admission. -/
namespace Solidity.Yul.RawCheckedForPost

def run {ctx returns modifier u condition post body}
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (step : LocalBoolControl.Supported ctx.env ctx.tys post)
    (inside : RawCheckedAdapter.Adapter ctx returns modifier u body)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) : Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    let guard := RawCondition.eval test n state
    match guard.1 with
    | .error halt => (.error halt,guard.2)
    | .ok choice => if choice then
      let branch := inside.run pipeline n guard.2
      match branch.1 with
      | .error halt => (.error halt,branch.2)
      | .ok flow => match flow with
        | .normal | .continue_ _ => RawSourceForPost.after step (run test step inside pipeline n) n branch.2
        | .break_ _ => (.ok (),branch.2)
        | .leave_ impossible => nomatch impossible
      else (.ok (),guard.2)

end Solidity.Yul.RawCheckedForPost

namespace Solidity.Yul.RawCheckedForPost

end Solidity.Yul.RawCheckedForPost
