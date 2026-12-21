import Solidity.Yul.RawPreparedDeclaration
import Solidity.Yul.RawCheckedAdapterSequence

/-! Concrete checked Source item sequencing across a Boolean literal binder.
Pre-declaration errors retain the old context; reached tail frames retain the
grown context. Projection uses actual Source.Out.up for enclosing control.
This is item sequencing, not final block scope closure or admission. -/
namespace Solidity.Yul.RawGrowingSequence

abbrev Result (ctx : Solidity.Source.Ctx) (name : String) :=
  Sum (Solidity.Source.Halt × RawFrame.State ctx)
    (Solidity.Source.R RawLoopBody.Flow × RawFrame.State (ctx.push name .bool))

def run {ctx returns modifier u name items}
    (value : Bool)
    (tail : RawCheckedAdapterSequence.Items (ctx.push name .bool) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Result ctx name :=
  match fuel with
  | 0 => .inl (.timeout,state)
  | n+1 =>
    match RawPreparedDeclaration.run name value n state with
    | .inl failure => .inl failure
    | .inr next => .inr (tail.run pipeline n next)



end Solidity.Yul.RawGrowingSequence

namespace Solidity.Yul.RawGrowingSequence
end Solidity.Yul.RawGrowingSequence

namespace Solidity.Yul.RawGrowingSequence
end Solidity.Yul.RawGrowingSequence
