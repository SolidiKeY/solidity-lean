import Solidity.Yul.RawDefaultDeclaration

/-! Execute a certified constant-default declaration and close its local scope.
This composes concrete producer bodies. It does not supply arbitrary initializers
or a dirty-read policy, and the real default certificate is retained. -/
namespace Solidity.Yul.RawDefaultScope
open RawLocalDeclaration RawDefaultDeclaration

def drop {env types ty} (state : Snapshot env (ty :: types)) : Snapshot env types :=
  ⟨state.clean.drop 1,state.values.2,state.world⟩

def run {env types ty} (defaultValue : Default env ty)
    (fuel : Nat) (state : Snapshot env types) :
    Solidity.Source.R (Solidity.Source.Out env.layout types types) × Snapshot env types :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => match n with
    | 0 => (.error .timeout,state)
    | k+1 =>
      Result.casesOn (motive := fun _ =>
        Solidity.Source.R (Solidity.Source.Out env.layout types types) × Snapshot env types)
        (RawDefaultDeclaration.run defaultValue k state)
        (fun next => let closed := drop next
                     (.ok (.normal closed.clean),closed))
        (fun halt previous => (.error halt,previous))








end Solidity.Yul.RawDefaultScope
