import Solidity.Yul.RawU8For
import Solidity.Yul.RawSourceForPost

/-! Concrete uint8-initialized loops with neither guard nor post. The existing
literal-true no-post producer and Source omission transport are composed;
actual body certificates and checked/coherent Source premises remain explicit. -/
namespace Solidity.Yul.RawU8ForAbsent
def run {ctx returns modifier u name initializer body}
    (initial : LocalU8Expr.Supported ctx.env ctx.tys initializer)
    (inside : RawCheckedAdapter.Adapter (ctx.push name LocalU8Expr.Ty) returns modifier u body)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  RawU8For.run initial (LocalBoolControl.Supported.base (.literal true)) inside pipeline fuel state

end Solidity.Yul.RawU8ForAbsent

namespace Solidity.Yul.RawU8ForAbsent
end Solidity.Yul.RawU8ForAbsent
