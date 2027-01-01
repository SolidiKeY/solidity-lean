import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.SolkeyBench.Fund
import Solidity.Examples.SumInvariants.ERC721Ownership
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.TotalSpecs.Fund

/-!
# Fund: a withdrawal keeps the shares covered, and its net clause is decided

`Solvent`: `sum(shares)` is at most the contract's own balance. The sum is `MapSlot.sum`, the port
`Benchmark/SolkeyBench/Fund.lean` is unchanged. `withdraw` is the only function of the contract and
none raises a share, so the invariant is a statement about the states `withdraw` starts from: no
theorem here says how a positive share comes about.

`Examples/TotalSpecs/Fund.lean` has the effect of a call on the shares and the ledger
(`withdraw_shares`, `withdraw_debit`) and when it returns (`withdraw_returns_iff`). New here are the
sum, the balance, the invariant and callbacks.

* `withdraw_paid`: what every successful `withdraw` did (`Paid`); `withdraw_keeps`: it keeps
  `Solvent`.
* `balance_covers`, `withdraw_succeeds_iff`: under `Solvent` the balance covers every share, and
  `withdraw` commits exactly when the caller accepts the payment.
* **The net clause**, `net(msg.sender) == \old(net(msg.sender)) - \old(shares[msg.sender])`:
  `net_clause_iff` says that a successful run meets it exactly if the caller is not the contract or
  its share is zero, since a payment to oneself books nothing (`State.pay`). The two cases are
  `withdraw_debit` and `withdraw_self` of `Examples/TotalSpecs/Fund.lean`, where `withdraw_not_valid`
  refutes the port's `withdraw_obligation`. `selfCall_net`: the clause fails in a solvent state too.
* `withdraw_unpaid`: without `Solvent`, a share that cannot be paid.

**Callbacks.** In `Prog.run` the receiver of a transfer runs no code. In `ExecP J`, with `J.pay`
set, it may leave any storage, ledger and balance satisfying `J`. The premise
`callee : CalleeLeaves J K` of `withdraw_callback` says `J` is exactly `K`; it is used at the
transfer only, where `K` is owed when control leaves and assumed when it returns.
`callee_needed`: with a `J` that says nothing, `withdraw` can end insolvent.
-/

namespace Solidity.Examples.SumInvariants.Fund
open MappingSum Operations
open MappingSum.Runs (netAt net_pay)
open PaymentConditions (RecipientAccepts canPay_iff)
open Solidity.Examples.Benchmark.SolkeyBench.Fund
open TotalSpecs.Fund (shares withdraw_returns_iff withdraw_reverts withdraw_debit withdraw_self)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
variable {Γ Δ : Ctx} {σ : State Fund Γ}
/-- **The invariant**: the contract's balance covers all shares together. -/
def Solvent {Γ : Ctx} (σ : State Fund Γ) : Prop := shares.sum σ.storage ≤ σ.selfBalance.val
/-- `shares[msg.sender]`. -/
abbrev share (σ : State Fund Γ) : Word := TotalSpecs.Fund.share σ.storage σ.tx.msgSender
/-- `withdraw();`, after the specification's two snapshots. -/
abbrev withdrawal := sumCall[Fund]{ withdraw }

/-! ## What a committed call did -/
/-- What `withdraw` did from `σ` to `t`: the caller's share falls to 0 and the sum by that share,
every other share stays, and the balance and the caller's ledger entry fall by the share, unless
the caller is the contract. -/
structure Paid (σ : State Fund Γ) (t : State Fund Δ) : Prop where
  funded : (share σ).val ≤ σ.selfBalance.val
  entry : readWord t.storage (shares.cell σ.tx.msgSender) = 0
  others : ∀ k, k ≠ σ.tx.msgSender →
    readWord t.storage (shares.cell k) = readWord σ.storage (shares.cell k)
  sum : shares.sum t.storage = shares.sum σ.storage - (share σ).val
  balance : t.selfBalance.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - (share σ).val
  net : netAt t σ.tx.msgSender = if σ.tx.msgSender = σ.tx.selfAddress then netAt σ σ.tx.msgSender
    else netAt σ σ.tx.msgSender - (share σ).val
/-- `Paid` does not read the locals. -/
theorem Paid.withEnv {t : State Fund Δ} {Ξ : Ctx} (h : Paid σ t) (e : TEnv Fund t.H Ξ) :
    Paid σ (t.withEnv e) := ⟨h.funded, h.entry, h.others, h.sum, h.balance, h.net⟩
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
/-- `withdraw` in both readings: `J` is owed of the state after the payment. -/
theorem withdraw_steps (J) (σ : State Fund _)
    (exit : ∀ {Δ} (t : State Fund Δ), Paid σ t → J.at t) : AfterC J σ withdrawal J.at := by
  apply AfterC.callVoid; intro a ha; cases ha
  step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  refine AfterC.transfer (transferPaid fun addr amt hr ha hp => exit _ ?_)
    fun t hj => .nil fun e => .nil hj
  cases hr; cases ha; have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  exact ⟨hf, read_save hs, fun k hk => ERC721Ownership.read_key (Ne.symm hk) hs,
    (shares.sum_save _ _ _ _ hs).trans (Int.add_zero _), pay_balance hf, net_pay _ _⟩
/-- Every successful `withdraw`: the caller's share is cleared, `sum(shares)` falls by it, and every
other share stays. The balance falls by it too, unless the contract calls itself. -/
theorem withdraw_paid {σ : State Fund _} {o} (run : Prog.run σ withdrawal = .ok o) :
    Paid σ o.st :=
  Paid.withEnv ((withdraw_steps ⟨fun t => Paid σ t, true⟩ σ fun _ h => h.withEnv (Ξ := []) ()).run o run :
    Paid σ (o.st.withEnv (Δ := []) ())) o.st.env
theorem Paid.solvent {t : State Fund Δ} (h : Paid σ t) (hs : Solvent σ) : Solvent t := by
  unfold Solvent at *; have := PrimTy.uint_nonneg (share σ)
  rw [h.sum, h.balance]; split <;> omega
/-- **Every successful `withdraw` keeps the invariant**, also when the contract calls itself. -/
theorem withdraw_keeps : KeepsState Solvent withdrawal :=
  fun _ _ h run => (withdraw_paid run).solvent h

/-! ## Withdrawals are covered -/
/-- **Under the invariant the balance covers every single share.** -/
theorem balance_covers (h : Solvent σ) (k : Word) :
    readWord σ.storage (shares.cell k) ≤ σ.selfBalance.val :=
  Int.le_trans (shares.le_sum _ k) h
/-- **`withdraw` does not fail for lack of funds**: under the invariant it commits exactly when the
caller accepts the payment, and otherwise reverts without data. -/
theorem withdraw_succeeds_iff {σ : State Fund _} (h : Solvent σ) :
    ((∃ o, Prog.run σ withdrawal = .ok o) ↔ RecipientAccepts σ σ.tx.msgSender (share σ)) ∧
    ((¬ ∃ o, Prog.run σ withdrawal = .ok o) → Prog.run σ withdrawal = .error .revert) := by
  have e := (withdraw_returns_iff σ).trans (and_iff_right (balance_covers h σ.tx.msgSender))
  exact ⟨e, fun hn => withdraw_reverts (mt (withdraw_returns_iff σ).2 hn)⟩

/-! ## The net clause -/
/-- The port's net clause of a run from `σ` to `t`. -/
def NetClause (σ : State Fund Γ) (t : State Fund Δ) : Prop :=
  netAt t σ.tx.msgSender = netAt σ σ.tx.msgSender - readWord σ.storage (shares.cell σ.tx.msgSender)
/-- When the net clause holds of a successful run. -/
theorem net_clause_iff {σ : State Fund _} {o} (run : Prog.run σ withdrawal = .ok o) :
    NetClause σ o.st ↔ (σ.tx.msgSender = σ.tx.selfAddress →
      readWord σ.storage (shares.cell σ.tx.msgSender) = 0) := by
  by_cases e : σ.tx.msgSender = σ.tx.selfAddress
  · have h : netAt o.st σ.tx.msgSender = netAt σ σ.tx.msgSender := by
      unfold netAt; rw [withdraw_self run e]
    unfold NetClause; rw [h]; exact ⟨fun h _ => by omega, fun h => by rw [h e]; omega⟩
  · exact ⟨fun _ h => (e h).elim, fun _ => (withdraw_debit run e).1⟩

/-! ## With callbacks -/
/-- **The premise on the callee**: `J` says exactly `K` of the state. `→` is what the callee
guarantees when it returns; `←` makes `K` owed when control leaves. `MappingSum.CalleeKeeps` speaks
of the storage alone; this one also of the balance and the ledger. -/
def CalleeLeaves (J : StateInv Fund) (K : State Fund [] → Prop) : Prop := ∀ g, J.holds g ↔ K g
/-- Every run of `withdraw` that commits ends with any `K` that the payment establishes and the
callee keeps, and none leaves with `J` broken (`callee`: used at the transfer, after the share is
cleared and the payment made). -/
theorem withdraw_callback {J : StateInv Fund} {K : State Fund [] → Prop} {σ : State Fund _}
    (callee : CalleeLeaves J K) (paid : ∀ g : State Fund [], Paid σ g → K g) :
    AfterC J σ withdrawal fun t => K (t.withEnv (Δ := []) ()) :=
  (withdraw_steps J σ fun _ p => (callee _).2 (paid _ (p.withEnv (Ξ := []) ()))).mono fun _ => (callee _).1
/-- A `withdraw` that commits keeps the invariant if the callee does. -/
theorem withdraw_keeps_callback {J : StateInv Fund} (callee : CalleeLeaves J Solvent)
    {σ : State Fund _} (h : Solvent σ) : AfterC J σ withdrawal Solvent :=
  withdraw_callback callee fun _ p => p.solvent h
/-- A `withdraw` that commits has the effects `Paid`, the net entry too, if the callee leaves them:
here `callee` fixes the sum, the balance and every share, so it speaks of a callee that moves
none of them. -/
theorem withdraw_paid_callback {J : StateInv Fund} {σ : State Fund _}
    (callee : CalleeLeaves J (Paid σ)) : AfterC J σ withdrawal fun t => Paid σ (t.withEnv (Δ := []) ()) :=
  withdraw_callback callee fun _ p => p

/-! ## Controls -/
/-- `7` holds the only share, `5`. -/
def book : Storage Fund :=
  ((Storage.init Fund).save (shares.cell ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)).getD (Storage.init Fund)
theorem book_sum : shares.sum book = 5 := by
  obtain ⟨t, ht⟩ := Storage.save_of_find
    (shares.find_entry (Storage.init Fund) ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)
  have h₀ := shares.le_sum (Storage.init Fund) ⟨7, rfl⟩
  have h₁ := (bounds (Storage.init Fund) (shares.cell ⟨7, rfl⟩)).1
  have h := shares.sum_save _ _ _ _ ht; rw [shares.initial] at h h₀
  unfold book; rw [ht]; refine h.trans ?_; show 0 - _ + (5 : Int) = 5; omega
theorem book_share : readWord book (shares.cell ⟨7, rfl⟩) = 5 := by decide +kernel
/-- `7` calls `withdraw()`; the contract is at `self` and holds `balance`. -/
def calling (self balance : Word) : State Fund [.oldNet, .old] :=
  { storage := book, H := [], heap := Heap.empty, env := ([], book, ()), selfBalance := balance,
    tx := { msgSender := ⟨7, rfl⟩, selfAddress := self } }
theorem calling_solvent (self : Word) : Solvent (calling self ⟨5, rfl⟩) := Int.le_of_eq book_sum
/-- **The invariant is needed**: `7` holds the share `5` and would accept it, the contract holds
`3`, and the withdrawal reverts. -/
theorem withdraw_unpaid : let σ := calling ⟨9, rfl⟩ ⟨3, rfl⟩
    ¬ Solvent σ ∧ readWord σ.storage (shares.cell σ.tx.msgSender) = 5 ∧
    RecipientAccepts σ σ.tx.msgSender (share σ) ∧
    Prog.run σ withdrawal = .error .revert := by
  have low : ¬ (5 : Int) ≤ 3 := by decide
  refine ⟨fun h => low (book_share ▸ balance_covers h ⟨7, rfl⟩), book_share, rfl, ?_⟩
  exact withdraw_reverts fun h => low (book_share ▸ h.1)
/-- **The net clause fails for the contract calling itself**: the contract, at `7`, is solvent and
withdraws its own share `5`. The share is cleared, but the ledger entry stays. -/
theorem selfCall_net : let σ := calling ⟨7, rfl⟩ ⟨5, rfl⟩
    Solvent σ ∧ ∃ o, Prog.run σ withdrawal = .ok o ∧ Solvent o.st ∧ ¬ NetClause σ o.st := by
  have h := calling_solvent ⟨7, rfl⟩
  obtain ⟨o, run⟩ := (withdraw_succeeds_iff h).1.2 rfl
  refine ⟨h, o, run, withdraw_keeps _ _ h run, fun hn => ?_⟩
  exact absurd (book_share.symm.trans ((net_clause_iff run).1 hn rfl)) (by decide)
/-- **The premise on the callee is needed**: where `J` says nothing, the callee of a withdrawal
from a solvent state may leave the share `5` and no balance. The state it leaves is any typed one;
that some contract's code can bring it about is not claimed. -/
theorem callee_needed : ∃ (J : StateInv Fund) (σ : State Fund _), Solvent σ ∧
    ¬ AfterC J σ withdrawal Solvent := by
  let J : StateInv Fund := ⟨fun _ => True, true⟩
  let σ := calling ⟨9, rfl⟩ ⟨5, rfl⟩
  refine ⟨J, σ, calling_solvent _, Reaches.refutes (Q := fun t => ¬ Solvent t) ?_ fun _ h => h⟩
  have pay {Γ} {τ : State Fund Γ} {r a} (h : (TRun.transfer r a τ).isOk = true) :
      Reaches J τ (.cons (.transfer r a) .nil) fun t =>
        ∀ e, ¬ Solvent (t.withEnv (Δ := [.oldNet, .old]) e) := by
    cases e : TRun.transfer r a τ with
    | error => rw [e] at h; cases h
    | ok o =>
      exact .cons (.transferResume (st := book) (nt := []) (sb := ⟨0, rfl⟩) rfl e trivial trivial)
        (.nil fun _ h => absurd (book_sum ▸ h : (5 : Int) ≤ 0) (by decide))
  refine Withdrawal.reaches_call (args := .nil) (a := ()) rfl ?_
  refine .after rfl (R := fun _ => True) (fun _ _ => trivial) (by decide +kernel) fun _ => ?_
  refine .after rfl (R := fun _ => True) (fun _ _ => trivial) (by decide +kernel) fun _ => ?_
  exact pay (by decide +kernel)

/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @withdraw_paid; have := @withdraw_keeps; have := @balance_covers
  have := @withdraw_succeeds_iff; have := @net_clause_iff
  have := @withdraw_callback; have := @withdraw_keeps_callback; have := @withdraw_paid_callback
  have := withdraw_unpaid; have := selfCall_net
  have := callee_needed; trivial
/-- info: 'Solidity.Examples.SumInvariants.Fund.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.Fund
