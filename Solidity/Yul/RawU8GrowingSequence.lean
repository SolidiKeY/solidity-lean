import Solidity.Yul.RawIntegerSequence
import Solidity.Yul.RawU8Declaration

/-! Concrete item sequencing after a supported uint8 initializer expression.
Reuses the existing typed old-error/grown-tail result and Source.Out.up projection.
This does not close a block scope or admit general declarations. -/
namespace Solidity.Yul.RawU8GrowingSequence
def run {ctx returns modifier u name initializer items}
    (initial : LocalU8Expr.Supported ctx.env ctx.tys initializer)
    (tail : RawCheckedAdapterSequence.Items (ctx.push name LocalU8Expr.Ty) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    RawIntegerSequence.Result ctx name Solidity.Source.IntTy.u8 :=
  match fuel with
  | 0 => .inl (.timeout,state)
  | n+1 =>
    match RawU8Declaration.run name initial pipeline n state with
    | .inl failure => .inl failure
    | .inr next => .inr (tail.run pipeline n next)
end Solidity.Yul.RawU8GrowingSequence

namespace Solidity.Yul.RawU8GrowingSequence
end Solidity.Yul.RawU8GrowingSequence
