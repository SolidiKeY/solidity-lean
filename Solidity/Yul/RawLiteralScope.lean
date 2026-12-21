import Solidity.Yul.RawLiteralInitialization

/-! Execute a Boolean literal declaration and close its scope using the concrete
initializer producer. No ordinary dirty-read or arbitrary initializer policy. -/
namespace Solidity.Yul.RawLiteralScope
open RawLocalDeclaration RawDefaultDeclaration

def run {env types} (value : Bool)
    (fuel : Nat) (state : Snapshot env types) :
    Solidity.Source.R (Solidity.Source.Out env.layout types types) × Snapshot env types :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => match n with
    | 0 => (.error .timeout,state)
    | k+1 =>
      Result.casesOn (motive := fun _ =>
        Solidity.Source.R (Solidity.Source.Out env.layout types types) × Snapshot env types)
        (RawLiteralInitialization.run value k state)
        (fun next => let closed := RawDefaultScope.drop next
                     (.ok (.normal closed.clean),closed))
        (fun halt previous => (.error halt,previous))












end Solidity.Yul.RawLiteralScope
