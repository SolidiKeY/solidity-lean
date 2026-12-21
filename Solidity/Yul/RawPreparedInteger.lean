import Solidity.Yul.RawIntegerInitialization
import Solidity.Yul.RawPreparedDeclaration

/-! In-range integer literal declarations in the existing named raw frame.
The real snapshot initializer is reused. Older authoritative words are prepared
without truncation; Source projection observes stored clean locals explicitly.
This is not arbitrary integer expression or dirty ordinary readback admission. -/
namespace Solidity.Yul.RawPreparedInteger
def run {ctx : Solidity.Source.Ctx} (name : String) (ty : Solidity.Source.IntTy)
    (value : Int) (inRange : ty.lo ≤ value ∧ value ≤ ty.hi)
    (fuel : Nat) (state : RawFrame.State ctx) :
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name (.int ty))) :=
  RawDefaultDeclaration.Result.casesOn (motive := fun _ =>
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name (.int ty))))
    (RawIntegerInitialization.run ty value inRange fuel (RawPreparedDeclaration.input state))
    (fun next => .inr (RawDeclarationFrame.ofSnapshot (ctx := ctx.push name (.int ty)) next))
    (fun halt _previous => .inl (halt,state))
end Solidity.Yul.RawPreparedInteger

namespace Solidity.Yul.RawPreparedInteger





end Solidity.Yul.RawPreparedInteger
