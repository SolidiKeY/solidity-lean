import Solidity.Yul.RawTypedScope
import Solidity.Yul.RawU8Declaration
import Solidity.Yul.RawCheckedAdapterLoop

/-! Growing checked no-post for composition with an actual supported uint8
initializer expression. The initializer's partial state, no-post iteration and scope
restoration are joined concretely; Source agreement retains checked/coherent
premises. This does not cover arbitrary initializer types or admission. -/
namespace Solidity.Yul.RawU8For

def run {ctx returns modifier u name initializer condition body}
    (initial : LocalU8Expr.Supported ctx.env ctx.tys initializer)
    (test : LocalBoolControl.Supported ctx.env (ctx.push name LocalU8Expr.Ty).tys condition)
    (inside : RawCheckedAdapter.Adapter (ctx.push name LocalU8Expr.Ty) returns modifier u body)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    match RawU8Declaration.run name initial pipeline n state with
    | .inl failure => (.error failure.1,failure.2)
    | .inr next =>
      let result := RawCheckedAdapterLoop.run test inside pipeline n next
      (result.1,RawTypedScope.drop result.2)

end Solidity.Yul.RawU8For

namespace Solidity.Yul.RawU8For
end Solidity.Yul.RawU8For

namespace Solidity.Yul.RawU8For
end Solidity.Yul.RawU8For
