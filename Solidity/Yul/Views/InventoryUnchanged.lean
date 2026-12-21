import Solidity.Yul.Views.InventorySnapshot

namespace Solidity.Yul.Views


theorem memoryShape_unique {D : Source.Layout} {τ : Source.STy} {d : Source.Data D τ} {a b : MemoryShape}
    (one : HasMemoryShape d a) (two : HasMemoryShape d b) : a = b := by
  cases one <;> cases two <;> rfl







end Solidity.Yul.Views
