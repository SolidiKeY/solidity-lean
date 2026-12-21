import Solidity.Yul.RawSourceAdapterIfElse

/-! Actual do/while: the body precedes its condition; break skips the condition.
The raw local state and Source syntax remain intrinsic. -/
namespace Solidity.Yul.RawSourceAdapterDoWhile

def after {ctx condition}
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (resume : RawFrame.State ctx → Solidity.Source.R Unit × RawFrame.State ctx)
    (fuel : Nat) (state : RawFrame.State ctx) : Solidity.Source.R Unit × RawFrame.State ctx :=
  let next := RawCondition.eval test fuel state
  match next.1 with
  | .error halt => (.error halt,next.2)
  | .ok choice => if choice then resume next.2 else (.ok (),next.2)

def run {ctx returns modifier u condition stmt}
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (inside : RawSourceAdapter.Adapter ctx returns modifier u stmt)
    (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    let body := inside.run n state
    match body.1 with
    | .error halt => (.error halt,body.2)
    | .ok flow => match flow with
      | .break_ _ => (.ok (),body.2)
      | .normal | .continue_ _ =>
        after test (run test inside n) n body.2
      | .leave_ impossible => nomatch impossible










end Solidity.Yul.RawSourceAdapterDoWhile
