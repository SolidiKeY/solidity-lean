import Solidity.Yul.RawGrowingSequence
import Solidity.Yul.RawControlDeclaration

/-! Concrete item sequencing after a supported Boolean initializer expression.
Reuses the existing typed old-error/grown-tail result and Source.Out.up projection.
This does not close a block scope or admit general declarations. -/
namespace Solidity.Yul.RawControlGrowingSequence
def run {ctx returns modifier u name initializer items}
    (initial : LocalBoolControl.Supported ctx.env ctx.tys initializer)
    (tail : RawCheckedAdapterSequence.Items (ctx.push name .bool) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    RawGrowingSequence.Result ctx name :=
  match fuel with
  | 0 => .inl (.timeout,state)
  | n+1 =>
    match RawControlDeclaration.run name initial n state with
    | .inl failure => .inl failure
    | .inr next => .inr (tail.run pipeline n next)
end Solidity.Yul.RawControlGrowingSequence

namespace Solidity.Yul.RawControlGrowingSequence
end Solidity.Yul.RawControlGrowingSequence
