import Solidity.Goals.Verifier
import Solidity.Calculus.Sound

namespace Solidity.Finish

theorem calculus_sound : Solidity.Goals.calculusSound :=
  ⟨fun _ _ _ _ _ _ d => Proves.sound d, fun _ _ _ d => Proves.fmlValid d,
    fun _ => Stmt.sound⟩

end Solidity.Finish
