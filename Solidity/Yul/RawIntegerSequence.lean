import Solidity.Yul.RawPreparedInteger
import Solidity.Yul.RawGrowingSequence
import Solidity.Yul.RawCheckedAdapterSequence

/-! Concrete checked Source item sequencing across an in-range integer literal binder.
Pre-declaration errors retain the old context; reached tail frames retain the
grown context. Projection uses actual Source.Out.up for enclosing control.
This is item sequencing, not final block scope closure or admission. -/
namespace Solidity.Yul.RawIntegerSequence

abbrev Result (ctx : Solidity.Source.Ctx) (name : String) (ty : Solidity.Source.IntTy) :=
  Sum (Solidity.Source.Halt × RawFrame.State ctx)
    (Solidity.Source.R RawLoopBody.Flow × RawFrame.State (ctx.push name (.int ty)))

def run {ctx returns modifier u name}
    (ty : Solidity.Source.IntTy) (value : Int) (inRange : ty.lo ≤ value ∧ value ≤ ty.hi)
    {items} (tail : RawCheckedAdapterSequence.Items (ctx.push name (.int ty)) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Result ctx name ty :=
  match fuel with
  | 0 => .inl (.timeout,state)
  | n+1 =>
    match RawPreparedInteger.run name ty value inRange n state with
    | .inl failure => .inl failure
    | .inr next => .inr (tail.run pipeline n next)



end Solidity.Yul.RawIntegerSequence

namespace Solidity.Yul.RawIntegerSequence
end Solidity.Yul.RawIntegerSequence
