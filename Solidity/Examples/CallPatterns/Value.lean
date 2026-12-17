import Solidity.Calculus.CallPatterns.Value

namespace Solidity.Examples.CallPatterns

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

end Solidity.Examples.CallPatterns
