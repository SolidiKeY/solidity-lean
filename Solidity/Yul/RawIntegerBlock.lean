import Solidity.Yul.RawIntegerSequence
import Solidity.Yul.RawTypedScope

/-! Integer literal declaration blocks reuse the existing generic LOCAL scope
closure. Source execution and older raw mutations are composed concretely;
arbitrary initializers and frontend admission remain separate. -/
namespace Solidity.Yul.RawIntegerBlock
def close {ctx name ty} (result : RawIntegerSequence.Result ctx name ty) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match result with
  | .inl failure => (.error failure.1,failure.2)
  | .inr next => RawTypedScope.close next
def run {ctx returns modifier u name}
    (ty : Solidity.Source.IntTy) (value : Int) (inRange : ty.lo ≤ value ∧ value ≤ ty.hi)
    {items} (tail : RawCheckedAdapterSequence.Items (ctx.push name (.int ty)) returns modifier u items)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => close (RawIntegerSequence.run ty value inRange tail pipeline n state)
end Solidity.Yul.RawIntegerBlock

namespace Solidity.Yul.RawIntegerBlock


end Solidity.Yul.RawIntegerBlock

namespace Solidity.Yul.RawIntegerBlock
end Solidity.Yul.RawIntegerBlock
