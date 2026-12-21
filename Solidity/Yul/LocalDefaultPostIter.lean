import Solidity.Yul.LocalDefaultWhile

/-! Actual for iterations with certified Boolean guard/post and a default-declaration scope. -/
namespace Solidity.Yul.LocalDefaultPostIter

def run {env returns modifier types out condition post u items}
    (test : LocalBoolControl.Supported env types condition)
    (step : LocalBoolControl.Supported env types post)
    (body : LocalDefaultItems.Supported env returns modifier ⟨true,u⟩
      (types := types) (out := out) items) :
    Nat → LocalState env types → LocalBoolItems.Result env types
  | 0, state => .halted .timeout state
  | fuel+1, state =>
    let actual := LocalBoolControl.eval test fuel state
    match actual.1 with
    | .error halt => .halted halt actual.2
    | .ok value =>
      if LocalBoolControl.truth value then
        LocalBoolItems.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types)
          (LocalDefaultItems.blockRun body fuel actual.2)
          (fun next =>
            let updated := LocalBoolControl.eval step fuel next
            match updated.1 with
            | .error halt => .halted halt updated.2
            | .ok _ => run test step body fuel updated.2)
          (fun {_reached} halt next => .halted halt next)
      else .normal actual.2






end Solidity.Yul.LocalDefaultPostIter
