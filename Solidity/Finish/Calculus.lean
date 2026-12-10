import Solidity.Goals.Verifier
import Solidity.Calculus.Sound

/-! The verifier finish line's first component, `calculusSound`, from the existing
soundness theorems (`Proves.sound`, `Proves.fmlValid`, `Stmt.sound`). -/

namespace Solidity.Finish

theorem calculus_sound : Solidity.Goals.calculusSound :=
  ⟨fun _ _ _ _ _ _ d => Proves.sound d, fun _ _ _ d => Proves.fmlValid d,
    fun _ => Stmt.sound⟩

end Solidity.Finish
