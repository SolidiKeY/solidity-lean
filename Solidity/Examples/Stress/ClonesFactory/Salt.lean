import Solidity.Examples.Stress.ClonesFactory.Source

/-!
# Stress test, ClonesFactory: a salt cannot be reused

A used salt (`cloneOf[s] != 0`) makes `cloneDeterministic` and `cloneAndInitialize` revert, and it stays
used: by the `_keeps_salt` theorems here, by `clone_frame` (`Clone.lean`), and for the owner's functions,
`isClone` and `_checkRequest` by the `assignable` clauses proved in `ClonesFactory.lean`
(of the unchanged contract; these bodies are the same in both). Open:
`cloneBatch`, whose step `_deploy` rejects and keeps a used salt but whose loop is not proved, and the
frame of `predictDeterministicAddress`, a `view` function (`Blockers.lean`).
-/

namespace Solidity.Examples.Stress.ClonesFactory
local instance inSalt : InContract := ⟨ClonesFactoryCreated⟩
open scoped Scoped

theorem cloneDeterministic_rejects_used_salt : ⊢ dl!{
    cloneOf[s] != 0 → [ address r = cloneDeterministic(i, s, c); ] false } := by sol_prove
theorem cloneAndInitialize_rejects_used_salt : ⊢ dl!{
    cloneOf[s] != 0 → [ address r = cloneAndInitialize(i, s, c); ] false } := by sol_prove
/-- Two deployments with one salt never both return, whatever the implementations. -/
theorem cloneDeterministic_twice : ⊢ dl!{
    [ address r = cloneDeterministic(i, s, c); address q = cloneDeterministic(j, s, d); ] false } := by sol_prove
theorem cloneDeterministic_keeps_salt : ⊢ dl!{
    cloneOf[s] == v ∧ v != 0 → [ address r = cloneDeterministic(i, t, c); ] cloneOf[s] == v } := by sol_prove
/-- With the configuration kept. -/
theorem cloneAndInitialize_keeps_salt : ⊢ dl!{
    (cloneOf[t] == v ∧ v != 0 ∧ owner == o ∧ pendingOwner == p ∧ creationFee == f) → [ address r = cloneAndInitialize(i, s, c); ]
      (cloneOf[t] == v ∧ owner == o ∧ pendingOwner == p ∧ creationFee == f) } := by sol_prove
theorem cloneAndInitialize_keeps_other : ⊢ dl!{
    cloneOf[t] == v ∧ t != s → [ address r = cloneAndInitialize(i, s, c); ] cloneOf[t] == v } := by sol_prove
theorem deploy_keeps_salt : ⊢ dl!{
    cloneOf[t] == v ∧ v != 0 → [ address r = _deploy(i, s, c); ] cloneOf[t] == v } := by sol_prove
end Solidity.Examples.Stress.ClonesFactory
