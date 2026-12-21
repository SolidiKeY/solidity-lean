import Solidity.Yul.RawDeclarationFrame
import Solidity.Yul.LocalBoolInitialization

/-! A concrete growing Boolean declaration over the existing certified Boolean
expression evaluator. Both success and error capture its real partial locals;
raw constructors stay raw. Clean Source agreement requires exact input coherence.
This does not supply general declarations or frontend admission. -/
namespace Solidity.Yul.RawControlDeclaration

def run {ctx expr} (name : String)
    (proof : LocalBoolControl.Supported ctx.env ctx.tys expr)
    (fuel : Nat) (state : RawFrame.State ctx) :
    Sum (Solidity.Source.Halt × RawFrame.State ctx)
      (RawFrame.State (ctx.push name .bool)) :=
  match fuel with
  | 0 => .inl (.timeout,state)
  | fuel+1 =>
    let actual := LocalBoolControl.eval proof fuel (RawCoherent.prepare state)
    match actual.1 with
    | .error halt => .inl (halt,RawCoherent.capture state actual.2)
    | .ok value =>
      .inr (RawCoherent.capture
        (RawFrame.ofClean (.cons (.bool false) state.clean) state.world)
        ((value,actual.2.1),actual.2.2))

end Solidity.Yul.RawControlDeclaration

namespace Solidity.Yul.RawControlDeclaration
end Solidity.Yul.RawControlDeclaration
