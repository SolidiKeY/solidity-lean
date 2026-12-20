import Solidity.Calculus.Assumptions
import Solidity.Calculus.CallPatterns.Value
import Solidity.Calculus.CallPatterns.ERC20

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

section ValueCall

open Solidity.CallPatterns

private def payment : ValueCall StandardExample [.val .bool] :=
  ⟨.here, .lit 9 rfl, .lit 5 rfl⟩

private def funded : State StandardExample [.val .bool] :=
  ({ State.ofStorage Storage.standardExample with selfBalance := ⟨10, rfl⟩ } : State StandardExample [])
    |>.push (t := .val .bool) false

private def unfunded : State StandardExample [.val .bool] :=
  { funded with selfBalance := ⟨3, rfl⟩ }

example : payment.stmt.runR funded =
    .ok ⟨(funded.pay ⟨9, rfl⟩ 5).setLocal .here (true : Bool), List.prefix_refl _⟩ :=
  payment.run funded

example : payment.stmt.runR unfunded =
    .ok ⟨unfunded.setLocal .here (false : Bool), List.prefix_refl _⟩ :=
  payment.run unfunded

example : (payment.result funded).st.selfBalance.1 = 5 ∧
    (Semantics.lookupBy (⟨9, rfl⟩ : PrimTy.uint.Denote) (payment.result funded).st.net).getD 0 = -5 :=
  ⟨rfl, rfl⟩

example : (payment.result unfunded).st.selfBalance.1 = 3 ∧
    (payment.result unfunded).st.net = unfunded.net :=
  ⟨rfl, rfl⟩

example (o) : ExecS (⟨fun _ => True, false⟩ : StateInv StandardExample) funded payment.stmt o →
    o.after .diamond (fun _ => True) :=
  payment.callbackDiamond (⟨fun _ => True, false⟩ : StateInv StandardExample) funded _ (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial) trivial o

example (J : StateInv StandardExample) :
    ProtocolPremise.reportKeys (payment.accountingPremises J funded) = ["balanceAccounting"] :=
  rfl

example (J : StateInv StandardExample) :
    ProtocolAssumption.allows [] [.balanceAccounting]
      ((payment.accountingPremises J funded).map ProtocolPremise.assumption) = false :=
  rfl

/-- Two SafeERC20 calls in one proof (`transferFrom` in, then `transfer` out)
rest on both calls' `standardERC20` premises. -/
example {C : Contract} {Γ : Ctx} (pull push : SafeCall C Γ) (σ : State C Γ) :
    ProtocolProof (pull.safePremises σ ++ push.safePremises σ)
      (pull.stmt.runR σ = pull.safeResult σ ∧ push.stmt.runR σ = push.safeResult σ) :=
  (pull.run_safe σ).and (push.run_safe σ)

#print axioms Solidity.CallPatterns.ValueCall.callbackAccounting
#print axioms Solidity.CallPatterns.SafeCall.run_safe
#print axioms Solidity.CallPatterns.SafeCall.callbackFree

end ValueCall

end Solidity.Examples.CallPatterns
