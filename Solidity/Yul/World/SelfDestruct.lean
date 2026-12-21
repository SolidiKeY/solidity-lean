import Solidity.Yul.World.LifecycleAdapter
/-! Compatibility facade over the existing Lifecycle.destructKnown preparation.
No new Source/world implementation or account reachability law is assumed.
Creation flags must be justified by the creation producer; this leaf does not
terminate a callee or classify its Option refusal as an EVM halt. Execution
rollback below does not restore lifecycle flags; the existing
Lifecycle.rollbackDestruction provides local snapshot rollback. Reachable
frame/physical/observation composition remains a producer obligation. -/
namespace Solidity.Yul.World
open Solidity.Source
open Solidity.Roadmap (Address Word Bytes)
variable {D : Layout} {L T : Address → SPath → STy}
/-- Local lifecycle leaf only: termination/world reachability remain external. -/
abbrev selfDestruct (entry : Lifecycle D L T) (static : Bool) (a beneficiary : Address) :
    Option (Lifecycle D L T) :=
  entry.destructKnown static a beneficiary
theorem selfDestruct_static (entry : Lifecycle D L T) (a beneficiary : Address) :
    selfDestruct entry true a beneficiary = none := rfl

theorem selfDestruct_rollback (entry out : Lifecycle D L T) (static : Bool) (a beneficiary : Address)
    (completed : selfDestruct entry static a beneficiary = some out)
    (receiver caller : Address) (value : Word) (input : Bytes) (frameStatic : Bool) :
    (entry.execution.enter receiver caller value input frameStatic).rollback out.execution = entry.execution :=
  destructKnown_rollback entry out static a beneficiary completed receiver caller value input frameStatic

theorem selfDestruct_finish_fresh (entry out : Lifecycle D L T) (static : Bool) (a beneficiary : Address)
    (completed : selfDestruct entry static a beneficiary = some out) (fresh : entry.created a = true) :
    out.finish.execution.world.accounts a = Account.empty (L a) :=
  destructKnown_fresh_finish entry out static a beneficiary completed fresh

end Solidity.Yul.World
