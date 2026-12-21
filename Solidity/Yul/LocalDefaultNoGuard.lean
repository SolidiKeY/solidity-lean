import Solidity.Yul.LocalDefaultPostIter
import Solidity.Yul.LocalBoolForNoGuard

/-! Concrete omitted-guard iterations reuse proved literal-true runners and Source transport. -/
namespace Solidity.Yul.LocalDefaultNoGuard

def run {env returns modifier types out post u items}
    (step : LocalBoolControl.Supported env types post)
    (body : LocalDefaultItems.Supported env returns modifier ⟨true,u⟩
      (types := types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  LocalDefaultPostIter.run (.base (.literal true)) step body fuel state










end Solidity.Yul.LocalDefaultNoGuard
