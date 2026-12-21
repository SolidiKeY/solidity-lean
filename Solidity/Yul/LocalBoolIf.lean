import Solidity.Yul.LocalBoolItemScope
import Solidity.Yul.RawSequence

/-! Conditional execution of a concrete certified Boolean item scope.
Condition and branch partial effects retain their actual reached contexts. -/
namespace Solidity.Yul.LocalBoolIf

def run {env returns modifier control types out condition items}
    (test : LocalBoolControl.Supported env types condition)
    (branch : LocalBoolItems.Supported env returns modifier control (types := types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 =>
    let actual := LocalBoolControl.eval test fuel state
    match actual.1 with
    | .error halt => .halted halt actual.2
    | .ok value =>
      if LocalBoolControl.truth value then LocalBoolItemScope.run branch fuel actual.2
      else .normal actual.2





end Solidity.Yul.LocalBoolIf
