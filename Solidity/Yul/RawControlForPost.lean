import Solidity.Yul.RawGrowingBlock
import Solidity.Yul.RawControlDeclaration
import Solidity.Yul.RawCheckedForPost

/-! Growing checked for/post composition with an actual supported Boolean
initializer expression. The initializer's partial state, iteration and scope
restoration are joined concretely; Source agreement retains checked/coherent
premises. This does not cover arbitrary initializer types or admission. -/
namespace Solidity.Yul.RawControlForPost

def run {ctx returns modifier u name initializer condition post body}
    (initial : LocalBoolControl.Supported ctx.env ctx.tys initializer)
    (test : LocalBoolControl.Supported ctx.env (ctx.push name .bool).tys condition)
    (step : LocalBoolControl.Supported ctx.env (ctx.push name .bool).tys post)
    (inside : RawCheckedAdapter.Adapter (ctx.push name .bool) returns modifier u body)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    match RawControlDeclaration.run name initial n state with
    | .inl failure => (.error failure.1,failure.2)
    | .inr next =>
      let result := RawCheckedForPost.run test step inside pipeline n next
      (result.1,RawGrowingBlock.drop result.2)

end Solidity.Yul.RawControlForPost

namespace Solidity.Yul.RawControlForPost
end Solidity.Yul.RawControlForPost

namespace Solidity.Yul.RawControlForPost
end Solidity.Yul.RawControlForPost
