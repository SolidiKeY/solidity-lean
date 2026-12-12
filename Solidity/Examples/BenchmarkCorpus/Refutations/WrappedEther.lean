import Solidity.Examples.Benchmark.Defi.WrappedEther
import Solidity.Tools.Counterexample
import Solidity.Examples.BenchmarkCorpus.Refutations.IntegerOverflowMinimal

/-!
# Refutations: DeFi `WrappedEther.deposit` and `withdraw`

The `¬ ⊢ spec` theorem(s) of `Examples/Benchmark/Defi/WrappedEther.lean`, in that module's
namespace under the names the census reads.  They live here because the benchmark module is an
input of the editor corpus, frozen byte for byte (`vscode/test/perf/corpus-manifest.json`).
The counterexample store is that module's private one, restated.
-/
namespace Solidity.Examples.Benchmark.Defi.WrappedEther

attribute [local instance] instInContract
open scoped Scoped
open Swc.IntegerOverflowMinimal (binopFails not_holds_eq_binop not_holds_upd_modal)

/-- A typed but unreachable WETH store: zero supply, one account credited `b`. -/
private def inconsistentStore (b : Nat) : Storage WrappedEther :=
  .cons (.prim (uintOfNat 0))
    (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat b)) .nil)
      (.prim (uintOfNat 0))) .nil)

/-- `deposit()`, `totalSupply += msg.value; unchecked { balanceOf[msg.sender] += msg.value; }`,
against `ensures balanceOf[msg.sender] == \old(balanceOf[msg.sender]) + msg.value`: refuted
over arbitrary typed stores.  Account `1` holding `2^256 - 1` with supply `0` wraps a wei:
its balance becomes `0`, while the clause's `(2^256 - 1) + 1` does not return. -/
theorem deposit_refuted : ¬ (⊢ spec!{ deposit }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel []
    { State.ofStorage (inconsistentStore (2 ^ 256 - 1)) with
      tx := { msgSender := uintOfNat 1, msgValue := uintOfNat 1 } }
    (Fml.not_holds_imp_of_not_holds ?_ ?_))
  case refine_2 =>
    refine not_holds_upd_modal (binopFails (op := .add) (q := .uint) _ _ _ _)
      (fun _ h hh => not_holds_eq_binop h hh.1) ?_
    decide +kernel
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

/-- `withdraw(uint amount)`, `balanceOf[msg.sender] -= amount; unchecked { totalSupply -= amount; }`
then `msg.sender.transfer(amount)`, against `ensures totalSupply == \old(totalSupply) - amount`:
refuted over arbitrary typed stores.  Account `1` holding `1` with supply `0`, in a contract
funded `1`, burns a wei: the supply wraps to `2^256 - 1`, while the clause's `0 - 1` does not
return. -/
theorem withdraw_refuted : ¬ (⊢ spec!{ withdraw }) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel [(.user "amount", .uint (uintOfNat 1))]
    { State.ofStorage (inconsistentStore 1) with
      selfBalance := uintOfNat 1,
      tx := { msgSender := uintOfNat 1, selfAddress := uintOfNat 2 } }
    (Fml.not_holds_imp_of_not_holds ?_ ?_))
  case refine_2 =>
    refine not_holds_upd_modal (binopFails (op := .sub) (q := .uint) _ _ _ _)
      (fun _ h hh => not_holds_eq_binop h hh.2.1) ?_
    decide +kernel
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

end Solidity.Examples.Benchmark.Defi.WrappedEther
