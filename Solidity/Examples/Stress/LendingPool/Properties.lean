import Solidity.Examples.Stress.LendingPool.Import
import Solidity.Tools.Counterexample

/-!
# The lending pool: two contract-wide properties

* `deposits_covered`: in every state, what `totalShares` shares are worth is at most `cash + totalBorrows`.
  It is about the value the pool reports, `convertToAssets(totalShares)`, where that call returns: it reverts
  on overflow and where the reserves exceed cash plus borrows, and that no function leads there is not
  proved.  Nor is it proved that `totalShares` is the sum of `sharesOf`, or that `cash` is the pool's token balance.
* `healthy_not_liquidated`: a position `isHealthy` accepts cannot be liquidated, in a pool accrued in
  this block.  The argument does not extend to a pool not yet accrued, where `isHealthy` can accept a
  position that `accrue()` then makes unhealthy: `healthy_until_accrued`.
-/
namespace Solidity.Examples.Stress.LendingPool.Adapted
local instance propertiesContract : InContract := ⟨LendingPool⟩
open scoped Scoped

/-- The floor law of the share price: `s` of `s` shares are worth at most the `a` assets. -/
theorem share_floor {s a : Int} (hs : 0 ≤ s) (ha : 0 ≤ a) : (s * (a + 1)).tdiv (s + 1) ≤ a := by
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg hs (by omega))]
  refine Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul (by omega) ?_)
  rw [Int.mul_comm s, Int.mul_add]; omega

/-- The leaf `deposits_covered` leaves, evaluated in an arbitrary state. -/
def coveredLeaf : (P : Prop) ×'
    (P → ⊨ᶠ dl!{ [ uint v = convertToAssets(totalShares); ] v <= cash + totalBorrows }) := by
  apply PSigma.mk; intro p
  sol_symex
  show Fml.Valid _
  sol_close_unwrap_th
  intro σ
  sol_close_eval; revert σ; exact p

/-- `coveredLeaf` with its conditionals decided by the overflow checks. -/
def coveredFacts : (P : Prop) ×' (P → coveredLeaf.1) := by
  apply PSigma.mk; intro p σ
  sol_close_facts; sol_close_landed; revert σ; exact p

/-- The evaluated leaf, by the floor law. -/
theorem coveredFacts_holds : coveredFacts.1 := by
  intro σ
  intros
  refine Int.le_trans (share_floor ?_ ?_) (Int.sub_le_self _ ?_)
  · exact PrimTy.uint_nonneg _
  · assumption
  · exact PrimTy.uint_nonneg _

/-- **The deposits are covered**: where the conversion returns, `totalShares` shares are worth at most cash
plus borrows. -/
theorem deposits_covered :
    ⊨ᶠ dl!{ [ uint v = convertToAssets(totalShares); ] v <= cash + totalBorrows } :=
  coveredLeaf.2 (coveredFacts.2 coveredFacts_holds)

/-- **A healthy position cannot be liquidated**, the pool accrued in this block: where `isHealthy(b)` returns
`true`, a `liquidate(b, amount)` right after it does not return. -/
theorem healthy_not_liquidated : ⊢ dl!{ block.timestamp - lastAccrual == 0 →
    [ bool h = isHealthy(b); if (h) { uint s = liquidate(b, amount); } else { revert(); }; ] false } := by
  sol_prove

/-- An empty pool at time 1000. -/
def staleState : State LendingPool [] :=
  { State.ofStorage (Storage.init LendingPool) with tx := { timestamp := uintOfNat 1000 } }

/-- **Healthy only until interest is accrued**: a loan of 100 against 200 shares, last accrued a second ago, is
healthy to `isHealthy` and unhealthy after `accrue()`, which is the first thing `liquidate` does.  That
a liquidation of it then returns, the token paid, is not shown. -/
theorem healthy_until_accrued : ¬ (⊢ dl!{ [
    loans[b].principal = 100; loans[b].index = 1000000000000000000; borrowIndex = 1000000000000000000;
    ratePerSecond = 1000000000000000000; reserveFactor = 0; reserves = 0;
    collateralFactor = 500000000000000000; cash = 100; totalBorrows = 100; totalShares = 200;
    sharesOf[b] = 200; lastAccrual = 999;
    bool h = isHealthy(b); accrue(); bool k = isHealthy(b); ] (h == true → k == true) }) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel (dom := Tools.poolDom [])
    [(.user "b", .uint (uintOfNat 7))] staleState (by decide +kernel))

/--
info: 'Solidity.Examples.Stress.LendingPool.Adapted.deposits_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms deposits_covered
/--
info: 'Solidity.Examples.Stress.LendingPool.Adapted.healthy_not_liquidated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms healthy_not_liquidated
/--
info: 'Solidity.Examples.Stress.LendingPool.Adapted.healthy_until_accrued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms healthy_until_accrued

end Solidity.Examples.Stress.LendingPool.Adapted
