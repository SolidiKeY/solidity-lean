import Solidity.Solkey.Taclets.Payments

/-! `taclets/Payments.sol` derived by `⊢`: the functions `TestSuite.sol` also had reuse its
proofs (`Solidity/TestSuite/Derived6.lean`, `Derived14.lean`). -/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.Payments.transferToOwner.proved : ⊢ Solkey.Taclets.Payments.transferToOwner.problem := by sol_prove
theorem Solkey.Taclets.Payments.transferUnfoldReceiver.proved : ⊢ Solkey.Taclets.Payments.transferUnfoldReceiver.problem := by sol_prove
theorem Solkey.Taclets.Payments.transferUnfoldArgument.proved : ⊢ Solkey.Taclets.Payments.transferUnfoldArgument.problem := by sol_prove
theorem Solkey.Taclets.Payments.sendToOwner.proved : ⊢ Solkey.Taclets.Payments.sendToOwner.problem := by sol_prove
theorem Solkey.Taclets.Payments.sendUnfoldReceiver.proved : ⊢ Solkey.Taclets.Payments.sendUnfoldReceiver.problem := by sol_prove
theorem Solkey.Taclets.Payments.sendUnfoldArgument.proved : ⊢ Solkey.Taclets.Payments.sendUnfoldArgument.problem := by sol_prove
theorem Solkey.Taclets.Payments.transferUnfundedKeepsStorage.proved : ⊢ Solkey.Taclets.Payments.transferUnfundedKeepsStorage.problem := by sol_prove
theorem Solkey.Taclets.Payments.sendFailureIsNoRevert.proved : ⊢ Solkey.Taclets.Payments.sendFailureIsNoRevert.problem := by sol_prove
theorem Solkey.Taclets.Payments.callFailureIsNoRevert.proved : ⊢ Solkey.Taclets.Payments.callFailureIsNoRevert.problem := by sol_prove
theorem Solkey.Taclets.Payments.callUnfoldReceiver.proved : ⊢ Solkey.Taclets.Payments.callUnfoldReceiver.problem := by sol_prove
theorem Solkey.Taclets.Payments.unprovableValueCallKeepsStorage.proved : ⊢ Solkey.Taclets.Payments.unprovableValueCallKeepsStorage.problem := by sol_prove
theorem Solkey.Taclets.Payments.callToSender.proved : ⊢ Solkey.Taclets.Payments.callToSender.problem := by sol_prove
theorem Solkey.Taclets.Payments.tryCallCatchKeepsState.proved : ⊢ Solkey.Taclets.Payments.tryCallCatchKeepsState.problem := by sol_prove
theorem Solkey.Taclets.Payments.tryCallBindsReturnAndPanicCode.proved : ⊢ Solkey.Taclets.Payments.tryCallBindsReturnAndPanicCode.problem := by sol_prove
theorem Solkey.Taclets.Payments.tryCallUnmatchedFailureReverts.proved : ⊢ Solkey.Taclets.Payments.tryCallUnmatchedFailureReverts.problem := by sol_prove
theorem Solkey.Taclets.Payments.externalCallKeepsStorage.proved : ⊢ Solkey.Taclets.Payments.externalCallKeepsStorage.problem := by sol_prove
