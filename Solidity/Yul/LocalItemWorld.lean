import Solidity.Yul.LocalDefaultUnchecked

/-! World preservation for pure local item execution, including dirty inputs and partial halts.
This observes the existing Source world; it defines no physical or world-effect semantics. -/
namespace Solidity.Yul.LocalItemWorld

def world {env out} (result : LocalBoolItems.Result env out) : Solidity.Source.St env :=
  LocalBoolItems.Result.casesOn (motive := fun _ => Solidity.Source.St env) result
    (fun next => next.2) (fun {_reached} _ next => next.2)







end Solidity.Yul.LocalItemWorld
