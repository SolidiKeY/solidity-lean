import Solidity.Examples.Stress.ClonesFactory.Source
import Solidity.Examples.Stress.ClonesFactory.Deterministic
import Solidity.Examples.Stress.ClonesFactory.Clone
import Solidity.Examples.Stress.ClonesFactory.Initialize
import Solidity.Examples.Stress.ClonesFactory.Salt
import Solidity.Examples.Stress.ClonesFactory.Address
import Solidity.Examples.Stress.ClonesFactory.Blockers

/-!
# Stress test: ClonesFactory, an EIP-1167 factory with CREATE2

This file proves the functions of the unchanged contract that the import accepts, except
`predictDeterministicAddress` (`Address`, `Blockers`) and its helper `_initCode`: their `@custom:key`
clauses (`spec!{ … }`: what a normal return implies, and the frame of the `assignable` clause), and that
four of the owner's functions and `acceptOwnership` do return (`⟨ … ⟩`, the flags set to `true`; a payment may
fail, so not `withdrawFees`). In `ClonesFactory/`: `Source` (the import, its refusals), `Deterministic`,
`Clone`, `Initialize` (the functions that create clones), `Salt` (no reuse).
Every box here and there is KeY's: payments and calls to other contracts do not call back.
-/

namespace Solidity.Examples.Stress.ClonesFactory
local instance inClonesFactory : InContract := ⟨ClonesFactory⟩
open scoped Scoped

/-- `constructor`: the owner and fee are the arguments, every mapping is empty. -/
theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
/-- `transferOwnership`: owner only; nominates, and keeps everything else. -/
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
/-- `acceptOwnership`: nominee only; hands the ownership over, and keeps everything else. -/
theorem acceptOwnership_spec : ⊢ spec!{ acceptOwnership } := by sol_prove
/-- `setPaused`: owner only. -/
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove
/-- `setCreationFee`: owner only. -/
theorem setCreationFee_spec : ⊢ spec!{ setCreationFee } := by sol_prove
/-- `setImplementation`: owner only, not for `address(0)`; no other implementation's approval changes. -/
theorem setImplementation_spec : ⊢ spec!{ setImplementation } := by sol_prove
/-- `withdrawFees`: owner only, not to `address(0)`; keeps the storage (the balance it leaves: `Blockers.lean`). -/
theorem withdrawFees_spec : ⊢ spec!{ withdrawFees } := by sol_prove
/-- `isClone`: whether the account is a registered clone. -/
theorem isClone_spec : ⊢ spec!{ isClone } := by sol_prove
/-- `_checkRequest`: returns only for an approved implementation and the exact fee. -/
theorem checkRequest_spec : ⊢ spec!{ _checkRequest } := by sol_prove

/-! ## The caller the guard asks for does get through -/

theorem transferOwnership_returns : ⊢ dl!{ msg.sender == owner → ⟨ transferOwnership(o); ⟩ pendingOwner == o } := by sol_prove
theorem acceptOwnership_returns : ⊢ dl!{ msg.sender == pendingOwner ∧ owner == o → ⟨ acceptOwnership(); ⟩ owner == msg.sender } := by sol_prove
theorem setPaused_returns : ⊢ dl!{ msg.sender == owner ∧ paused == false → ⟨ setPaused(true); ⟩ paused == true } := by sol_prove
theorem setCreationFee_returns : ⊢ dl!{ msg.sender == owner → ⟨ setCreationFee(f); ⟩ creationFee == f } := by sol_prove
theorem setImplementation_returns : ⊢ dl!{ msg.sender == owner ∧ i != 0 → ⟨ setImplementation(i, true); ⟩ isImplementation[i] == true } := by sol_prove

open Solidity.Tools in
/-- Does the interpreter return from `f`, called by the owner once implementation `5` is approved? -/
def returnsApproved (f : String) (args : List RawExpr) : Bool :=
  match elabProgS ClonesFactoryCreated [.call (.name "setImplementation") [.num 5, .bool true], .call (.name f) args] with
  | .ok ⟨_, P⟩ => (Prog.run (freshState ClonesFactoryCreated) P).isOk
  | .error _ => false

-- The boxes over these functions are not vacuous: a request can be served, and a failed creation reverts.
#guard returnsApproved "clone" [.num 5, .num 9] && returnsApproved "cloneDeterministic" [.num 5, .num 7, .num 9] &&
  returnsApproved "cloneAndInitialize" [.num 5, .num 7, .num 9] && !returnsApproved "cloneDeterministic" [.num 5, .num 7, .num 0]

open Lean Elab Command in
/-- Every theorem of the stress test depends on the three standard axioms at most. -/
def auditedTheorems : CommandElabM Nat := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n c =>
    if (c matches .thmInfo _) && !n.isInternalDetail && (`Solidity.Examples.Stress.ClonesFactory).isPrefixOf n
    then acc.push n else acc
  for a in (((names.forM CollectAxioms.collect).run env).run {}).2.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "a theorem depends on {a}"
  return names.size

/-- info: 45 -/
#guard_msgs in #eval auditedTheorems
end Solidity.Examples.Stress.ClonesFactory
