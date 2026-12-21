import Solidity.Yul.RawSourceForPost
import Solidity.Yul.LocalBoolForPost

/-! Omitted for guards reuse the actual literal-true evaluator after exact Source transport. -/
namespace Solidity.Yul.LocalBoolForNoGuard



def run {env returns modifier types out init post u items}
    (initializer : LocalBoolControl.Supported env types init)
    (step : LocalBoolControl.Supported env (.bool :: types) post)
    (body : LocalBoolItems.Supported env returns modifier ⟨true,u⟩
      (types := .bool :: types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  LocalBoolForPost.run initializer (.base (.literal true)) step body fuel state



end Solidity.Yul.LocalBoolForNoGuard

