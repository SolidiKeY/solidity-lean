import Solidity.Yul.LocalBoolWhile
import Solidity.Yul.RawSourceAdapterLoop
import Solidity.Yul.RawLocalScope

/-! Concrete for statements with a Boolean initializer, scoped item body and no post. -/
namespace Solidity.Yul.LocalBoolFor

def close {env types} (result : LocalBoolItems.Result env (.bool :: types)) :
    LocalBoolItems.Result env types :=
  LocalBoolItems.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types)
    result (fun next => .normal (next.1.2,next.2))
    (fun {_reached} halt next => .halted halt next)

def run {env returns modifier types out init condition u items}
    (initializer : LocalBoolControl.Supported env types init)
    (test : LocalBoolControl.Supported env (.bool :: types) condition)
    (body : LocalBoolItems.Supported env returns modifier ⟨true,u⟩
      (types := .bool :: types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 =>
    LocalBoolInitialization.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types)
      (LocalBoolInitialization.run initializer fuel state)
      (fun next => close (LocalBoolWhile.run test body fuel next))
      (fun halt next => .halted halt next)



end Solidity.Yul.LocalBoolFor
