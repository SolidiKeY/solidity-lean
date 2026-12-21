import Solidity.Yul.RawGrowingBlock
import Solidity.Yul.RawCheckedForPost

/-! Checked Source for execution with one growing Boolean literal initializer
and present Boolean condition/post. Iteration uses the existing concrete
producer; scope exit removes only that binder. No general initializer,
declaration-group or frontend admission claim. -/
namespace Solidity.Yul.RawGrowingForPost

def run {ctx returns modifier u name condition post body} (value : Bool)
    (test : LocalBoolControl.Supported ctx.env (ctx.push name .bool).tys condition)
    (step : LocalBoolControl.Supported ctx.env (ctx.push name .bool).tys post)
    (inside : RawCheckedAdapter.Adapter (ctx.push name .bool) returns modifier u body)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R Unit × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    match RawPreparedDeclaration.run name value n state with
    | .inl failure => (.error failure.1,failure.2)
    | .inr next =>
      let result := RawCheckedForPost.run test step inside pipeline n next
      (result.1,RawGrowingBlock.drop result.2)

end Solidity.Yul.RawGrowingForPost

namespace Solidity.Yul.RawGrowingForPost
end Solidity.Yul.RawGrowingForPost

namespace Solidity.Yul.RawGrowingForPost
end Solidity.Yul.RawGrowingForPost
