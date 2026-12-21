import Solidity.Yul.LocalBoolFor
import Solidity.Yul.LocalBoolPostIter

/-! Actual for statements with certified Boolean initializer, guard/post and item body. -/
namespace Solidity.Yul.LocalBoolForPost
def run {env returns modifier types out init condition post u items}
    (initializer : LocalBoolControl.Supported env types init)
    (test : LocalBoolControl.Supported env (.bool :: types) condition)
    (step : LocalBoolControl.Supported env (.bool :: types) post)
    (body : LocalBoolItems.Supported env returns modifier ⟨true,u⟩
      (types := .bool :: types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 =>
    LocalBoolInitialization.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types)
      (LocalBoolInitialization.run initializer fuel state)
      (fun next => LocalBoolFor.close (LocalBoolPostIter.run test step body fuel next))
      (fun halt next => .halted halt next)


end Solidity.Yul.LocalBoolForPost
