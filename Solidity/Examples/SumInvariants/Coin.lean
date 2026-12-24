import Solidity.Examples.SumInvariants.Burnable
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.Benchmark.Coin

/-!
# Coin: `send` conserves `sum(balances)`, `mint` raises it by the amount

About the port `Benchmark/Coin.lean`, unchanged. Every sum here is the exact one, `MapSlot.sum`: a
mathematical integer over all word keys, not a residue modulo 2^256. Every statement about a run
is about a run that returns (`.ok`); that a run does return is claimed only for the concrete runs.
* `send_sum`: `send` keeps the sum for every sender and receiver; `send_self_returns` is a run in
  which they are the same address.
* `mint_sum`: `mint` raises the sum by exactly `amount`. No modulus is needed and no premise that
  the sum fits: the credit is a checked addition on one balance (`credit_sum`).
* `mint_minter`: `mint` returns only if `msg.sender` is the stored minter.
* `functions`, `constructor_sum`: besides `mint` the contract has only `send` and the constructor,
  and the constructor keeps the sum too.
* `sum_exceeds_word`: **the exact sum does not always fit in a `uint256`.** Each balance does, but
  the contract declares no supply whose checked addition would bound their sum: a deployment and
  two mints of 2^256 - 1 to two addresses return, with sum 2^257 - 2.
* Control: `Forgetful` is `Coin` with the debit of `send` left out. Its `send` raises the sum by
  `amount` (`forgetful_sum`), from 10 to 14 in `forgetful_changes`; `send_same_state` is the port's
  `send` from the same balances with the same arguments.
-/
namespace Solidity.Examples.SumInvariants.Coin
open Operations Accounting MappingSum Solidity.Examples.Benchmark.Coin
open Burnable (enter steps)
open FeeOnTransfer (Adds Adds.sum)

attribute [local irreducible] bsum

section General
variable {C : Contract} {m : MapSlot C} {s t : Storage C} {k v a : Word}
/-- A checked credit of one entry raises the exact sum by the amount. -/
theorem credit_sum (hc : compoundT .add .uint (readWord s (m.cell k)) a.val = some v)
    (hs : s.save (m.cell k) (.prim v) = some t) : m.sum t = m.sum s + a.val :=
  Adds.sum ⟨v, checked (x := readWord s (m.cell k) + a.val) hc, hs⟩
/-- `m` with the one entry `m[k] = v`, every other state variable at its default. -/
def single (m : MapSlot C) (k v : Word) : Storage C :=
  ((Storage.init C).save (m.cell k) (.prim v)).getD (Storage.init C)
theorem single_sum : m.sum (single m k v) = v.val := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1
    ((Storage.init C).save_ne_none_total (m.cell k) rfl (.prim v))
  have h0 := m.initial; have := m.le_sum (Storage.init C) k
  have := (bounds (Storage.init C) (m.cell k)).1
  unfold single; rw [ht, Option.getD_some, m.sum_save _ _ _ _ ht]; omega
end General

/-- `balances`. -/
abbrev bal : MapSlot Coin := ⟨"balances", rfl⟩
/-- `minter`. -/
abbrev minter : SRef Coin (.prim .uint) := .ofRoot "minter" rfl
/-- The caller's locals of a compiled call: the snapshot `old`, `amount`, `receiver`. -/
abbrev Locals : Ctx := [.old, .val .uint, .val .uint]
/-- `amount`. -/
abbrev amount {C : Contract} (σ : State C Locals) : Word := σ.env.2.1

local macro "enterCall " h:ident : tactic => `(tactic|
  (apply seq; refine enter fun e he τ $h => ?_; cases he))
/-- The body of `mint`: `m` says that the caller is the minter, `c` how the sum moves. -/
local macro "mintBody " m:ident c:ident : tactic => `(tactic|
  (apply seq; refine requireTrue fun hq => ?_
   obtain ⟨w, hw, ew⟩ := evalRoot (C := Coin) (name := "minter") rfl
   rw [evalEq rfl hw] at hq; have $m := (of_decide_eq_true (Except.ok.inj hq)).trans ew
   apply seq; apply mapOp; intro v t hc hs; have $c := credit_sum (m := bal) hc hs
   apply MappingSum.done; intro g))

/-! ## `send` and `mint`, for every state, caller and arguments -/

/-- `send` keeps the exact sum whenever it returns. Nothing is assumed about `receiver`, so this
covers `receiver == msg.sender`: the credit reads the balance that the debit left. -/
theorem send_sum {σ : State Coin Locals} {o} (hr : Prog.run σ sumCall[Coin]{ send } = .ok o) :
    bal.sum o.st.storage = bal.sum σ.storage := by
  refine steps (Q := fun u => bal.sum u.storage = bal.sum σ.storage) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  enterCall hτ; apply seq; apply MappingSum.require
  apply seq; apply mapOp; intro v t hc hs
  have h₁ : bal.sum t = _ := Adds.sum ⟨v, (checked hc).trans Int.sub_eq_add_neg, hs⟩
  apply seq; apply mapOp; intro w u hw hu; have h₂ := credit_sum (m := bal) hw hu
  apply MappingSum.done; intro g; apply MappingSum.done; subst hτ
  exact h₂.trans ((congrArg (· + _) h₁).trans (Int.neg_add_cancel_right _ _))

/-- What a returning `mint` has checked and done. -/
theorem mint_run {σ : State Coin Locals} {o} (hr : Prog.run σ sumCall[Coin]{ mint } = .ok o) :
    σ.tx.msgSender.val = readWord σ.storage minter ∧
      bal.sum o.st.storage = bal.sum σ.storage + (amount σ).val := by
  refine steps (Q := fun u => _ ∧ bal.sum u.storage = bal.sum σ.storage + _) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  enterCall hτ; mintBody hm hc; apply MappingSum.done; subst hτ; exact ⟨hm, hc⟩
/-- `mint` raises the exact sum, not only its residue, by exactly `amount` whenever it returns. -/
theorem mint_sum {σ : State Coin Locals} {o} (hr : Prog.run σ sumCall[Coin]{ mint } = .ok o) :
    bal.sum o.st.storage = bal.sum σ.storage + (amount σ).val := (mint_run hr).2
/-- `mint` returns only for the minter. -/
theorem mint_minter {σ : State Coin Locals} {o} (hr : Prog.run σ sumCall[Coin]{ mint } = .ok o) :
    σ.tx.msgSender.val = readWord σ.storage minter := (mint_run hr).1

/-! ## No function but `mint` raises the sum -/

/-- The functions of the contract. -/
theorem functions : Coin.funs.map (·.1) = ["mint", "send"] := by decide
/-- The constructor writes `minter`, and `h` says that this keeps the sum. -/
local macro "ctorBody " h:ident : tactic => `(tactic|
  (apply seq; refine assignVal fun r v t hr hv hs => ?_; cases hr
   have $h := MapSlot.frame bal (by exact (by decide : "minter" ≠ "balances")) hs
   apply MappingSum.done; intro g))
/-- The constructor keeps the sum, from any storage. -/
theorem constructor_sum {σ : State Coin []} {o} (hr : Prog.run σ ctorCore = .ok o) :
    bal.sum o.st.storage = bal.sum σ.storage := by
  refine steps (Q := fun u => bal.sum u.storage = bal.sum σ.storage) ?_ hr
  unfold ctorCore; simp only [Prog.runC, Stmt.runC]
  enterCall hτ; ctorBody hk; apply MappingSum.done; subst hτ; exact hk

/-! ## The exact sum can exceed a word -/

/-- The largest word. -/
def top : Word := ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, rfl⟩
theorem top_val : top.val = Semantics.uintBound - 1 := by decide +kernel
local instance : InContract := ⟨Coin⟩
open scoped Scoped
/-- `7` deploys and mints the largest word to itself and to `9`. -/
def twoMints := (sol{ constructor();
  mint(7, 115792089237316195423570985008687907853269984665640564039457584007913129639935);
  mint(9, 115792089237316195423570985008687907853269984665640564039457584007913129639935); } :
  Prog Coin [] _)
/-- The explicit state: minter 7, and 2^256 - 1 coins each at 7 and at 9. -/
def fullStorage : Storage Coin :=
  .cons (.prim ⟨7, rfl⟩) (.cons (.map (.cons ⟨7, rfl⟩ (.prim top) (.cons ⟨9, rfl⟩ (.prim top) .nil))
    (.prim ⟨0, rfl⟩)) .nil)
/-- The deployment returns, in the explicit state. -/
theorem twoMints_storage :
    (Contract.deployT Coin twoMints tx).toOption.map (·.storage.beq fullStorage) = some true := by
  decide +kernel
/-- `constructor(); mint(7, top); mint(9, top);` adds 2^257 - 2 to the sum whenever it returns. -/
theorem twoMints_sum {σ : State Coin []} {o} (hr : Prog.run σ twoMints = .ok o) :
    bal.sum o.st.storage = bal.sum σ.storage + 2 * (Semantics.uintBound - 1) := by
  refine steps (Q := fun u => bal.sum u.storage = _) ?_ hr
  unfold twoMints; simp only [Prog.runC, Stmt.runC]
  enterCall h₁; ctorBody k₁; enterCall h₂; mintBody m₂ k₂; enterCall h₃; mintBody m₃ k₃
  apply MappingSum.done; subst h₃ h₂ h₁
  refine k₃.trans ((congrArg (· + _) (k₂.trans (congrArg (· + _) k₁))).trans
    (?_ : bal.sum σ.storage + top.val + top.val = _))
  rw [top_val]; generalize bal.sum σ.storage = a; generalize Semantics.uintBound = b; omega
/-- **Refuted: the exact sum need not fit in a `uint256`.** Two mints after the deployment return
in `fullStorage`, where each balance is a word and the sum is 2^257 - 2. -/
theorem sum_exceeds_word : ∃ σ, Contract.deployT Coin twoMints tx = .ok σ ∧
    σ.storage = fullStorage ∧ bal.sum fullStorage = 2 * (Semantics.uintBound - 1) ∧
    ¬ bal.sum fullStorage < Semantics.uintBound := by
  have hb := twoMints_storage
  cases hd : Contract.deployT Coin twoMints tx with
  | error => rw [hd] at hb; cases hb
  | ok σ =>
    rw [hd] at hb; have hσ := SFields.eq_of_beq _ _ (Option.some.inj hb)
    obtain ⟨o, hr, ho⟩ := tbind_ok_inv (show Prog.run (State.deploy Coin tx) twoMints >>= _ = _ from hd)
    cases ho
    have h : bal.sum fullStorage = 2 * (Semantics.uintBound - 1) := by
      rw [← hσ, twoMints_sum hr]
      exact (congrArg (· + _) bal.initial).trans (Int.zero_add _)
    exact ⟨_, rfl, hσ, h, by unfold Semantics.uintBound at h ⊢; omega⟩

/-! ## Concrete calls, and the control -/

/-- A word literal. -/
local macro "w!" n:num : term => `((⟨$n, rfl⟩ : Word))
/-- `7` calls with `receiver` and 4 where `m[7] = 10` is the only entry. -/
def tenAtSeven {C : Contract} (m : MapSlot C) (receiver : Word) : State C Locals :=
  { State.init C with
    storage := single m (w! 7) (w! 10), tx := tx
    env := (single m (w! 7) (w! 10), w! 4, receiver, ()) }
/-- The port's `send(receiver, 4)` returns with the sum 10 it started from. -/
theorem send_returns {r : Word}
    (h : (Prog.run (tenAtSeven bal r) sumCall[Coin]{ send }).isOk = true) :
    ∃ o, Prog.run (tenAtSeven bal r) sumCall[Coin]{ send } = .ok o ∧
      bal.sum (tenAtSeven bal r).storage = 10 ∧ bal.sum o.st.storage = 10 := by
  cases hr : Prog.run (tenAtSeven bal r) sumCall[Coin]{ send } with
  | error => rw [hr] at h; cases h
  | ok o => exact ⟨o, rfl, single_sum, (send_sum hr).trans single_sum⟩
/-- Sender and receiver are both 7. -/
theorem send_self_returns :
    ∃ o, Prog.run (tenAtSeven bal tx.msgSender) sumCall[Coin]{ send } = .ok o ∧
      bal.sum (tenAtSeven bal tx.msgSender).storage = 10 ∧ bal.sum o.st.storage = 10 :=
  send_returns (by decide +kernel)
/-- 7 sends to 9. -/
theorem send_same_state :
    ∃ o, Prog.run (tenAtSeven bal (w! 9)) sumCall[Coin]{ send } = .ok o ∧
      bal.sum (tenAtSeven bal (w! 9)).storage = 10 ∧ bal.sum o.st.storage = 10 :=
  send_returns (by decide +kernel)

/-- `Coin` without `balances[msg.sender] -= amount;` in `send`. -/
def Forgetful : Contract := contract!{
  address minter;
  mapping(address => uint) balances;
  constructor() {
    minter = msg.sender;
  }
  requires amount >= 0;
  ensures \old(minter) == msg.sender && minter == \old(minter);
  ensures balances[receiver] == \old(balances[receiver]) + amount;
  ensures \forall address a; a != receiver -> balances[a] == \old(balances[a]);
  function mint(address receiver, uint amount) {
    require(msg.sender == minter);
    balances[receiver] += amount;
  }
  requires amount >= 0;
  ensures \old(balances[msg.sender]) >= amount;
  ensures msg.sender != receiver -> balances[msg.sender] == \old(balances[msg.sender]) - amount && balances[receiver] == \old(balances[receiver]) + amount;
  ensures msg.sender == receiver -> balances[msg.sender] == \old(balances[msg.sender]);
  ensures \forall address a; a != msg.sender && a != receiver -> balances[a] == \old(balances[a]);
  function send(address receiver, uint amount) {
    require(amount <= balances[msg.sender]);
    balances[receiver] += amount;
  }
}
/-- `balances` of the control. -/
abbrev forgetfulBal : MapSlot Forgetful := ⟨"balances", rfl⟩
/-- The control's `send` raises the sum by `amount` whenever it returns. -/
theorem forgetful_sum {σ : State Forgetful Locals} {o}
    (hr : Prog.run σ sumCall[Forgetful]{ send } = .ok o) :
    forgetfulBal.sum o.st.storage = forgetfulBal.sum σ.storage + (amount σ).val := by
  refine steps (Q := fun u => forgetfulBal.sum u.storage = forgetfulBal.sum σ.storage + _) ?_ hr
  simp only [Prog.runC, Stmt.runC]
  enterCall hτ; apply seq; apply MappingSum.require
  apply seq; apply mapOp; intro v t hc hs; have hc := credit_sum (m := forgetfulBal) hc hs
  apply MappingSum.done; intro g; apply MappingSum.done; subst hτ; exact hc
/-- 7 sends 4 of its 10 to 9 without a debit: the sum goes from 10 to 14. -/
theorem forgetful_changes :
    ∃ o, Prog.run (tenAtSeven forgetfulBal (w! 9)) sumCall[Forgetful]{ send } = .ok o ∧
      forgetfulBal.sum (tenAtSeven forgetfulBal (w! 9)).storage = 10 ∧
      forgetfulBal.sum o.st.storage = 14 := by
  have h : (Prog.run (tenAtSeven forgetfulBal (w! 9)) sumCall[Forgetful]{ send }).isOk = true := by
    decide +kernel
  cases hr : Prog.run (tenAtSeven forgetfulBal (w! 9)) sumCall[Forgetful]{ send } with
  | error => rw [hr] at h; cases h
  | ok o => exact ⟨o, rfl, single_sum, (forgetful_sum hr).trans (congrArg (· + 4) single_sum)⟩

/-- The results, for one pin. -/
def results := And.intro @send_sum <| And.intro @mint_sum <| And.intro @mint_minter <|
  And.intro functions <| And.intro @constructor_sum <| And.intro sum_exceeds_word <|
  And.intro send_self_returns <| And.intro send_same_state <|
  And.intro @forgetful_sum forgetful_changes
/--
info: 'Solidity.Examples.SumInvariants.Coin.results' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms results
end Solidity.Examples.SumInvariants.Coin
