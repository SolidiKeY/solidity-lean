import Solidity.Calculus.Assumptions

namespace Solidity.Examples.CallPatterns

private def transferPremises (standard feeFree : Prop) : List ProtocolPremise :=
  [⟨.standardERC20, standard⟩, ⟨.noFeeOnTransfer, feeFree⟩]

example (standard feeFree : Prop) :
    ProtocolProof (transferPremises standard feeFree) (standard ∧ feeFree) := by
  intro holds
  exact ⟨holds ⟨.standardERC20, standard⟩ (by simp [transferPremises]),
    holds ⟨.noFeeOnTransfer, feeFree⟩ (by simp [transferPremises])⟩

example (standard feeFree : Prop) :
    ProtocolPremise.reportKeys (transferPremises standard feeFree) = ["standardERC20", "noFeeOnTransfer"] :=
  rfl

example :
    ProtocolAssumption.allows [] [.standardERC20] [.standardERC20, .noFeeOnTransfer] = false :=
  by decide

example :
    ProtocolAssumption.allows [.balanceAccounting] [] [.standardERC20, .noFeeOnTransfer] = false :=
  by decide

example :
    ProtocolAssumption.allows [.standardERC20] [.noCallbackDuringCall]
      [.standardERC20, .noFeeOnTransfer] = true :=
  (ProtocolAssumption.allows_iff _ _ _).2 (by simp)

end Solidity.Examples.CallPatterns
