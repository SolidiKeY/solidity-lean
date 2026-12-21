import Solidity.Yul.RawControlGrowingSequence
import Solidity.Yul.RawGrowingBlock

/-! Concrete block closure after a supported Boolean initializer and checked
grown tail. Existing close/drop/restoration are reused, with actual Source
composition. Other declaration types/groups and admission remain separate. -/
namespace Solidity.Yul.RawControlGrowingBlock
def run {ctx returns modifier u name initializer items}
    (initial : LocalBoolControl.Supported ctx.env ctx.tys initializer)
    (tail : RawCheckedAdapterSequence.Items (ctx.push name .bool) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => RawGrowingBlock.close (RawControlGrowingSequence.run initial tail pipeline n state)
end Solidity.Yul.RawControlGrowingBlock

namespace Solidity.Yul.RawControlGrowingBlock

end Solidity.Yul.RawControlGrowingBlock

namespace Solidity.Yul.RawControlGrowingBlock
end Solidity.Yul.RawControlGrowingBlock
