import Solidity.Yul.RawU8GrowingSequence
import Solidity.Yul.RawIntegerBlock

/-! Concrete block closure after a supported uint8 initializer and checked
grown tail. Existing close/drop/restoration are reused, with actual Source
composition. Other declaration types/groups and admission remain separate. -/
namespace Solidity.Yul.RawU8GrowingBlock
def run {ctx returns modifier u name initializer items}
    (initial : LocalU8Expr.Supported ctx.env ctx.tys initializer)
    (tail : RawCheckedAdapterSequence.Items (ctx.push name LocalU8Expr.Ty) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => RawIntegerBlock.close (RawU8GrowingSequence.run initial tail pipeline n state)
end Solidity.Yul.RawU8GrowingBlock

namespace Solidity.Yul.RawU8GrowingBlock

end Solidity.Yul.RawU8GrowingBlock

namespace Solidity.Yul.RawU8GrowingBlock
end Solidity.Yul.RawU8GrowingBlock
