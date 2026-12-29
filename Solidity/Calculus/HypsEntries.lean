import Solidity.Calculus.Proves

/-! # Counting entries in a sequent context -/

namespace Solidity

/-- The number of entries in a sequent context. -/
def Hyps.entries {C : Contract} {Γ₀ : Ctx} : {Γ : Ctx} → Hyps C Γ₀ Γ → Nat
  | _, .nil => 0
  | _, .pre H _ | _, .upd H _ _ | _, .havoc H | _, .all H _ _ | _, .bind H _ _ _ | _, .anon H _
  | _, .allocAll H _ _ | _, .grow H => Hyps.entries H + 1

end Solidity
