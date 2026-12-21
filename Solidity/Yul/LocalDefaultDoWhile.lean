import Solidity.Yul.LocalDefaultWhile

/-! Actual Source do/while with a certified context-growing Boolean item scope. -/
namespace Solidity.Yul.LocalDefaultDoWhile
def run {env returns modifier types out condition u items}
    (test : LocalBoolControl.Supported env types condition)
    (body : LocalDefaultItems.Supported env returns modifier ⟨true,u⟩
      (types := types) (out := out) items) :
    Nat → LocalState env types → LocalBoolItems.Result env types
  | 0, state => .halted .timeout state
  | fuel+1, state =>
    LocalBoolItems.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types)
      (LocalDefaultItems.blockRun body fuel state)
      (fun next =>
        let actual := LocalBoolControl.eval test fuel next
        match actual.1 with
        | .error halt => .halted halt actual.2
        | .ok value =>
          if LocalBoolControl.truth value then run test body fuel actual.2
          else .normal actual.2)
      (fun {_reached} halt next => .halted halt next)













end Solidity.Yul.LocalDefaultDoWhile
