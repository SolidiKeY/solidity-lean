import Solidity.Goals.MachineSpecs
import Solidity.MachineSpec.Exact

/-! The goal `machineSpecs`: its status, and its translation half proved. The
lifetime half is the plan step `ms3-machine-lifetime-bridge`. -/

namespace Solidity.Examples.Goals.MachineSpecs

open Solidity.MachineSpec Solidity.Goals

/--
info: open Solidity.Goals.machineSpecs ← Solidity.MachineSpec.machine_specs plan ms3-machine-lifetime-bridge
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.machineSpecs

/-- The translation succeeds exactly on accepted clauses, and gives the clauses the goal spells out. -/
theorem machine_translation : machineTranslation := fun _ _ =>
  ⟨Machine.translate_isOk_iff, fun _ h => (Machine.translate_eq_ok_iff.1 h).2⟩

/-- The lifetime half is all that is left of the goal. -/
example (h : machineLifetime) : machineSpecs := ⟨machine_translation, h⟩

end Solidity.Examples.Goals.MachineSpecs
