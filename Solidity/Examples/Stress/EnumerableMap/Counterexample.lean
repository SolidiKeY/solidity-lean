import Solidity.Examples.Stress.EnumerableMap
import Solidity.Calculus.Sum.Syntax

namespace Solidity.Examples.Stress.EnumerableMap.Counterexample

open MappingSum

/-- A subsequent `increase` can change the last explicit `set` value returned by `get`. -/
theorem increase_changes_last_set :
    let initial : State EnumerableMap [.val .uint] :=
      { State.init EnumerableMap with env := (⟨7, by decide⟩, ()) }
    (do
      let deployed ← (Prog.run initial sumCall[EnumerableMap]{ constructor }).toOption
      let entry : State EnumerableMap [] := { State.init EnumerableMap with
        storage := deployed.st.storage, tx := { msgSender := ⟨7, by decide⟩ } }
      let out ← (Prog.run entry (sol[EnumerableMap]{
        bool added = set(address(9), 3);
        uint256 raised = increase(address(9), 1);
        uint256 readBack = get(address(9));
      })).toOption
      pure out.st.env.1.val) = some 4 := by
  decide +kernel

/-- info: 'Solidity.Examples.Stress.EnumerableMap.Counterexample.increase_changes_last_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms increase_changes_last_set

end Solidity.Examples.Stress.EnumerableMap.Counterexample
