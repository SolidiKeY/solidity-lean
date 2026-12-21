import Solidity.Yul.RawLocalDeclaration

/-! Execute the existing Boolean declaration producer and close its temporary
scope. The complete enclosing raw snapshot is restored; clean Source projection
remains separate from ordinary dirty-local reads. -/
namespace Solidity.Yul.RawLocalScope
open RawLocalDeclaration


def dropBool {env types} (state : Snapshot env (.bool :: types)) : Snapshot env types :=
  ⟨state.clean.drop 1,state.values.2,state.world⟩

def run {env types} (fuel : Nat) (state : Snapshot env types) :
    Solidity.Source.R (Solidity.Source.Out env.layout types types) × Snapshot env types :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 => match n with
    | 0 => (.error .timeout,state)
    | k+1 =>
      BoolResult.casesOn (motive := fun _ =>
        Solidity.Source.R (Solidity.Source.Out env.layout types types) × Snapshot env types)
        (RawLocalDeclaration.run k state)
        (fun next => let closed := dropBool next
                     (.ok (.normal closed.clean),closed))
        (fun halt previous => (.error halt,previous))





end Solidity.Yul.RawLocalScope
