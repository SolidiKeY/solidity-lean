import Solidity.Yul.LocalBoolIf
import Solidity.Yul.RawSequence

/-! Fuelled iteration of an actual Source Boolean condition and certified item scope.
Scope-local declarations are restored after each successful iteration. -/
namespace Solidity.Yul.LocalBoolWhile

def run {env returns modifier types out condition u items}
    (test : LocalBoolControl.Supported env types condition)
    (body : LocalBoolItems.Supported env returns modifier ⟨true,u⟩
      (types := types) (out := out) items) :
    Nat → LocalState env types → LocalBoolItems.Result env types
  | 0, state => .halted .timeout state
  | fuel+1, state =>
    let actual := LocalBoolControl.eval test fuel state
    match actual.1 with
    | .error halt => .halted halt actual.2
    | .ok value =>
      if LocalBoolControl.truth value then
        LocalBoolItems.Result.casesOn
          (motive := fun _ => LocalBoolItems.Result env types)
          (LocalBoolItemScope.run body fuel actual.2)
          (fun next => run test body fuel next)
          (fun {_reached} halt next => .halted halt next)
      else .normal actual.2



end Solidity.Yul.LocalBoolWhile
