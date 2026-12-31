import Solidity.Yul.Views.NominalInventoryLaws
import Solidity.Yul.Views.NominalMemoryControls
import Solidity.Yul.Views.InventoryUnchanged

/-! One live nominal-array entry: only the nominal decoder accepts it, and an
undeclared name is rejected. Its writeback is checked in `NominalInventoryViewControls`. -/
namespace Solidity.Yul.Views.NominalInventory.Controls
open Solidity.Yul.Views

def words : Fin 2 → Roadmap.Word := fun i => if i.val=0 then ⟨2^256-1,by decide⟩ else 32767

def entry : MixedHeapEntry NominalMemory.Controls.placement :=
  ⟨0,NominalMemory.Controls.arrayTy,NominalMemory.Controls.data,rfl,
    .words _ _ (.array 2 NominalMemory.Controls.lengthOK (by decide) NominalMemory.Controls.values words
      (fun i => .scalar _ _ ((show ∀ j, (NominalMemory.Controls.values j).word=some (words j) from by decide) i)))⟩

/-- info: false -/
#guard_msgs in #eval (snapshot NominalMemory.Controls.placement NominalMemory.Controls.missing (some 0) NominalMemory.Controls.oldRaw 128).isSome
/-- info: false -/
#guard_msgs in #eval (decodeInventoryObject NominalMemory.Controls.placement [entry] NominalMemory.Controls.arrayTy NominalMemory.Controls.newRaw 128).isSome
/-- info: true -/
#guard_msgs in #eval (decode NominalMemory.Controls.placement [entry] NominalMemory.Controls.arrayTy NominalMemory.Controls.newRaw 128).isSome

end Solidity.Yul.Views.NominalInventory.Controls
