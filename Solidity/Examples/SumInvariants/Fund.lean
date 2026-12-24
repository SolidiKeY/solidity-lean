import Solidity.Examples.Benchmark.SolkeyBench.Fund
import Solidity.Examples.SumInvariants.ERC721Ownership
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Tools.Counterexample

/-!
# Fund: a withdrawal keeps the shares covered, and its net clause is decided

`Solvent`: `sum(shares)` is at most the contract's own balance. The sum is `MapSlot.sum`, the port
`Benchmark/SolkeyBench/Fund.lean` is unchanged. `withdraw` is the only function of the contract and
none raises a share, so the invariant is a statement about the states `withdraw` starts from: no
theorem here says how a positive share comes about.

* `withdraw_paid`: what every successful `withdraw` did (`Paid`); `withdraw_keeps`: it keeps
  `Solvent`.
* `balance_covers`, `withdraw_succeeds_iff`: under `Solvent` the balance covers every share, and
  `withdraw` commits exactly when the caller accepts the payment.
* **The net clause**, `net(msg.sender) == \old(net(msg.sender)) - \old(shares[msg.sender])`:
  `net_clause` proves it of every successful run whose caller is not the contract. A payment to
  oneself books nothing (`State.pay`), so for the contract calling itself it holds only of a zero
  share (`net_clause_iff`); `selfCall_net` is a solvent state where it fails, and
  `obligation_not_valid` refutes the port's `withdraw_obligation` in that state.
* `withdraw_unpaid`: without `Solvent`, a share that cannot be paid.

**Callbacks.** In `Prog.run` the receiver of a transfer runs no code. In `ExecP J`, with `J.pay`
set, it may leave any storage, ledger and balance satisfying `J`. The premise
`callee : CalleeKeeps J K` of `withdraw_callback` says `J` is exactly `K`; it is used at the
transfer only, where `K` is owed when control leaves and assumed when it returns.
`callee_needed`: with a `J` that says nothing, `withdraw` can end insolvent.
-/

namespace Solidity.Examples.SumInvariants.Fund
open MappingSum Operations
open MappingSum.Runs (netAt net_pay)
open Solidity.Examples.Benchmark.SolkeyBench.Fund
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- `shares`. -/ abbrev shares : MapSlot Fund := ⟨"shares", rfl⟩
variable {Γ Δ : Ctx} {σ : State Fund Γ}
/-- **The invariant**: the contract's balance covers all shares together. -/
def Solvent {Γ : Ctx} (σ : State Fund Γ) : Prop := shares.sum σ.storage ≤ σ.selfBalance.val
/-- `shares[msg.sender]`. -/
abbrev share (σ : State Fund Γ) : Word := shares.entry σ.storage σ.tx.msgSender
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
/-- Every successful `withdraw`: the caller's share is paid out and cleared, `sum(shares)` falls by
it, and every other share stays. -/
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
/-- `withdraw` commits exactly when the balance covers the caller's share and the caller accepts it
(`State.canPay`); otherwise it reverts without data. -/
theorem withdraw_ends (σ : State Fund _) :
    Ends σ (Prog.runC withdrawal) (σ.canPay σ.tx.msgSender (share σ)) := by
  let τ := (σ.withEnv (Δ := []) ()).push (t := .val .uint) (share σ)
  obtain ⟨t, ht⟩ := Storage.save_of_find (shares.find_entry σ.storage σ.tx.msgSender)
    (.prim ⟨0, rfl⟩)
  refine Ends.last (Ends.callVoid rfl (Ends.seq (o := ⟨τ, List.prefix_refl _⟩) ?_ (Ends.seq
    (o := ⟨τ.withStorage t, List.prefix_refl _⟩) ?_
    (Ends.last (Ends.transfer (σ := τ.withStorage t) (addr := σ.tx.msgSender) (amt := share σ)
      rfl rfl)))))
  · show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  · show (TRes.ofOpt (σ.storage.save (shares.cell σ.tx.msgSender) (.prim ⟨0, rfl⟩)) >>= _) = _
    rw [ht]; rfl
/-- The caller takes its share: the outcome table has no failure for this payment. -/
def Accepts (σ : State Fund Γ) : Prop :=
  ∀ r, Semantics.lookupBy (sendKey σ.tx.msgSender (share σ)) σ.tx.ext = some r → ∃ d, r = .ok d
/-- **`withdraw` does not fail for lack of funds**: under the invariant it commits exactly when the
caller accepts the payment, and otherwise reverts without data. -/
theorem withdraw_succeeds_iff {σ : State Fund _} (h : Solvent σ) :
    ((∃ o, Prog.run σ withdrawal = .ok o) ↔ Accepts σ) ∧
    ((¬ ∃ o, Prog.run σ withdrawal = .ok o) → Prog.run σ withdrawal = .error .revert) := by
  unfold Prog.run; rw [Prog.runR_eq]
  refine ⟨(withdraw_ends σ).iff.1.trans ?_, (withdraw_ends σ).iff.2⟩
  have hf : (share σ).val ≤ σ.selfBalance.val := balance_covers h _
  unfold State.canPay Accepts; rw [decide_eq_true hf, Bool.true_and]
  cases Semantics.lookupBy (sendKey σ.tx.msgSender (share σ)) σ.tx.ext with
  | none => exact ⟨fun _ _ h => Option.noConfusion h, fun _ => rfl⟩
  | some r => cases r <;> simp

/-! ## The net clause -/
/-- The port's net clause of a run from `σ` to `t`. -/
def NetClause (σ : State Fund Γ) (t : State Fund Δ) : Prop :=
  netAt t σ.tx.msgSender = netAt σ σ.tx.msgSender - readWord σ.storage (shares.cell σ.tx.msgSender)
/-- When the net clause holds of a successful run. -/
theorem net_clause_iff {σ : State Fund _} {o} (run : Prog.run σ withdrawal = .ok o) :
    NetClause σ o.st ↔ (σ.tx.msgSender = σ.tx.selfAddress →
      readWord σ.storage (shares.cell σ.tx.msgSender) = 0) := by
  have h := (withdraw_paid run).net
  change _ = if _ then _ else _ - readWord σ.storage (shares.cell σ.tx.msgSender) at h
  unfold NetClause; rw [h]; split
  · rename_i e; exact ⟨fun h _ => by omega, fun h => by rw [h e]; omega⟩
  · rename_i e; exact ⟨fun _ h => (e h).elim, fun _ => rfl⟩
/-- **The net clause holds for a caller other than the contract.** -/
theorem net_clause {σ : State Fund _} {o} (other : σ.tx.msgSender ≠ σ.tx.selfAddress)
    (run : Prog.run σ withdrawal = .ok o) : NetClause σ o.st :=
  (net_clause_iff run).2 fun e => (other e).elim

/-! ## With callbacks -/
/-- **The premise on the callee**: `J` says exactly `K` of the state. `→` is what the callee
guarantees when it returns; `←` makes `K` owed when control leaves. -/
def CalleeKeeps (J : StateInv Fund) (K : State Fund [] → Prop) : Prop := ∀ g, J.holds g ↔ K g
/-- `withdraw` ends with any `K` that the payment establishes and the callee keeps (`callee`: used
at the transfer, after the share is cleared and the payment made). -/
theorem withdraw_callback {J : StateInv Fund} {K : State Fund [] → Prop} {σ : State Fund _}
    (callee : CalleeKeeps J K) (paid : ∀ g : State Fund [], Paid σ g → K g) :
    AfterC J σ withdrawal fun t => K (t.withEnv (Δ := []) ()) :=
  (withdraw_steps J σ fun _ p => (callee _).2 (paid _ (p.withEnv (Ξ := []) ()))).mono fun _ => (callee _).1
/-- `withdraw` keeps the invariant if the callee does. -/
theorem withdraw_keeps_callback {J : StateInv Fund} (callee : CalleeKeeps J Solvent)
    {σ : State Fund _} (h : Solvent σ) : AfterC J σ withdrawal Solvent :=
  withdraw_callback callee fun _ p => p.solvent h
/-- `withdraw` ends with the effects `Paid`, the net entry among them, if the callee leaves them:
here `callee` fixes the sum, the balance and every share, so it speaks of a callee that moves
none of them. -/
theorem withdraw_paid_callback {J : StateInv Fund} {σ : State Fund _}
    (callee : CalleeKeeps J (Paid σ)) : AfterC J σ withdrawal fun t => Paid σ (t.withEnv (Δ := []) ()) :=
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
theorem calling_accepts (self balance : Word) : Accepts (calling self balance) :=
  fun _ h => Option.noConfusion (h : none = some _)
theorem calling_solvent (self : Word) : Solvent (calling self ⟨5, rfl⟩) := Int.le_of_eq book_sum
/-- **The invariant is needed**: `7` holds the share `5` and would accept it, the contract holds
`3`, and the withdrawal reverts. -/
theorem withdraw_unpaid : let σ := calling ⟨9, rfl⟩ ⟨3, rfl⟩
    ¬ Solvent σ ∧ readWord σ.storage (shares.cell σ.tx.msgSender) = 5 ∧ Accepts σ ∧
    Prog.run σ withdrawal = .error .revert := by
  have low : ¬ (5 : Int) ≤ 3 := by decide
  refine ⟨fun h => low (book_share ▸ balance_covers h ⟨7, rfl⟩), book_share, calling_accepts _ _, ?_⟩
  unfold Prog.run; rw [Prog.runR_eq]; refine (withdraw_ends _).iff.2 fun h => ?_
  have := of_decide_eq_true (Bool.and_eq_true_iff.1 ((withdraw_ends _).iff.1.1 h)).1
  exact low (book_share ▸ this)
/-- **The net clause fails for the contract calling itself**: the contract, at `7`, is solvent and
withdraws its own share `5`. The share is cleared, but the ledger entry stays. -/
theorem selfCall_net : let σ := calling ⟨7, rfl⟩ ⟨5, rfl⟩
    Solvent σ ∧ ∃ o, Prog.run σ withdrawal = .ok o ∧ Solvent o.st ∧ ¬ NetClause σ o.st := by
  have h := calling_solvent ⟨7, rfl⟩
  obtain ⟨o, run⟩ := (withdraw_succeeds_iff h).1.2 (calling_accepts _ _)
  refine ⟨h, o, run, withdraw_keeps _ _ h run, fun hn => ?_⟩
  exact absurd (book_share.symm.trans ((net_clause_iff run).1 hn rfl)) (by decide)
/-- **The port's `withdraw_obligation` is not valid**: the same call refutes it. -/
theorem obligation_not_valid : ¬ Fml.Valid withdraw_obligation := by
  unfold withdraw_obligation
  let σ : State Fund [] := (calling ⟨7, rfl⟩ ⟨5, rfl⟩).withEnv ()
  refine fun valid => (Fml.not_holds_imp_of_eval3 (σ := σ) (Tools.poolDom []) ?_
    (by decide +kernel)) (valid σ)
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro
  intro a
  have h := shares.find_entry book a
  refine (holds_eq_of_eval (p := .bool) (y := true) ?_ rfl).mpr rfl
  show Option.bind ((book.find (shares.cell a)).bind fun v => some v.view) _ = _
  rw [h]
  exact congrArg some (decide_eq_true (PrimTy.uint_nonneg _))
/-- **The premise on the callee is needed**: where `J` says nothing, the callee of a withdrawal
from a solvent state may leave the share `5` and no balance. The state it leaves is any typed one;
that some contract's code can bring it about is not claimed. -/
theorem callee_needed : ∃ (J : StateInv Fund) (σ : State Fund _), Solvent σ ∧
    ¬ AfterC J σ withdrawal Solvent := by
  let J : StateInv Fund := ⟨fun _ => True, true⟩
  let σ := calling ⟨9, rfl⟩ ⟨5, rfl⟩
  refine ⟨J, σ, calling_solvent _, Reaches.refutes (Q := fun t => ¬ Solvent t) ?_ fun _ h => h⟩
  have enter {Γf f} {body : Prog Fund ([] ++ []) Γf}
      (h : Reaches J (σ.withEnv (Δ := []) ()) body fun t => ¬ Solvent t) :
      Reaches J σ (.cons (.call f .nil (.rets .nil) body) .nil) fun t => ¬ Solvent t :=
    let ⟨_, hb, hq⟩ := h
    ⟨_, .cons (.callBody (args := .nil) (ret := .rets .nil) (a := ()) rfl hb) .nil, fun hs => hq hs⟩
  have pay {Γ} {τ : State Fund Γ} {r a} (h : (TRun.transfer r a τ).isOk = true) :
      Reaches J τ (.cons (.transfer r a) .nil) fun t => ¬ Solvent t := by
    cases e : TRun.transfer r a τ with
    | error => rw [e] at h; cases h
    | ok o =>
      exact .cons (.transferResume (st := book) (nt := []) (sb := ⟨0, rfl⟩) rfl e trivial trivial)
        (.nil fun h => absurd (book_sum ▸ h : (5 : Int) ≤ 0) (by decide))
  refine enter ?_
  refine .after rfl (R := fun _ => True) (fun _ _ => trivial) (by decide +kernel) fun _ => ?_
  refine .after rfl (R := fun _ => True) (fun _ _ => trivial) (by decide +kernel) fun _ => ?_
  exact pay (by decide +kernel)

/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @withdraw_paid; have := @withdraw_keeps; have := @balance_covers
  have := @withdraw_succeeds_iff; have := @net_clause_iff; have := @net_clause
  have := @withdraw_callback; have := @withdraw_keeps_callback; have := @withdraw_paid_callback
  have := withdraw_unpaid; have := selfCall_net; have := obligation_not_valid
  have := callee_needed; trivial
/-- info: 'Solidity.Examples.SumInvariants.Fund.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.Fund
