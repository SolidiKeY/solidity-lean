import Solidity.Yul.RawPreparedInteger
import Solidity.Yul.RawU8Statement

/-! Checked uint8 expression declarations preserve actual partial raw locals.
The zero-valued backup is metadata for an incoherent result, not cleanup.
Source agreement requires genuine checked/coherent input. -/
namespace Solidity.Yul.RawU8Declaration
def run {ctx expr} (name : String)
    (proof : LocalU8Expr.Supported ctx.env ctx.tys expr)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name LocalU8Expr.Ty)) :=
  match fuel with
  | 0 => .inl (.timeout,state)
  | n+1 =>
    let actual := LocalU8Expr.eval proof pipeline n (RawCoherent.prepare state)
    match actual.1 with
    | .error halt => .inl (halt,RawCoherent.capture state actual.2)
    | .ok value =>
      .inr (RawCoherent.capture
        (RawFrame.ofClean (.cons (.int 0 (by decide)) state.clean) state.world)
        ((value,actual.2.1),actual.2.2))
end Solidity.Yul.RawU8Declaration

namespace Solidity.Yul.RawU8Declaration
end Solidity.Yul.RawU8Declaration
