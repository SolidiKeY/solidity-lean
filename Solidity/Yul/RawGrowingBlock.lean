import Solidity.Yul.RawGrowingSequence
import Solidity.Yul.LocalBoolItemScope

/-! Concrete closure of one typed Boolean binder around a checked item tail.
The existing exact-word preparation and snapshot frame preserve older values;
only the bound prefix is dropped. Actual Source scope restoration remains the
projection contract. No frontend/general declaration admission is inferred. -/
namespace Solidity.Yul.RawGrowingBlock

def drop {ctx : Solidity.Source.Ctx} {name : String}
    (state : RawFrame.State (ctx.push name .bool)) : RawFrame.State ctx :=
  RawDeclarationFrame.ofSnapshot
    ⟨state.clean.drop 1,(RawCoherent.prepare state).1.2,state.world⟩

def close {ctx name} (result : RawGrowingSequence.Result ctx name) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match result with
  | .inl failure => (.error failure.1,failure.2)
  | .inr next => (next.1,drop next.2)

def run {ctx returns modifier u name items} (value : Bool)
    (tail : RawCheckedAdapterSequence.Items (ctx.push name .bool) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => close (RawGrowingSequence.run value tail pipeline n state)

end Solidity.Yul.RawGrowingBlock

namespace Solidity.Yul.RawGrowingBlock




end Solidity.Yul.RawGrowingBlock

namespace Solidity.Yul.RawGrowingBlock
end Solidity.Yul.RawGrowingBlock
