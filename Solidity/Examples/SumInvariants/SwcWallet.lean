import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.Benchmark.Swc.WalletOk
import Solidity.Examples.Benchmark.Swc.WalletRefundNoSub

/-!
# SWC-105 wallet: solvency separates the fixed refund from the vulnerable one

`Solvent`: `sum(balances)` is at most the contract's own Ether. It is an inequality because Ether
can reach a contract without `deposit`. The ports `Benchmark/Swc/WalletOk.lean` (fixed) and
`Benchmark/Swc/WalletRefundNoSub.lean` (vulnerable) are unchanged and the sum is `MapSlot.sum`.
The theorems are about one call each; no reachability over sequences of calls is defined here.

* Fixed wallet: the initial storage satisfies it (`initial_solvent`), and the constructor,
  `deposit`, `withdraw` and `refund` keep it (`constructor_keeps`, `deposit_keeps`,
  `withdraw_keeps`, `refund_keeps`). Under it the funds cover each balance (`funds_cover`).
* **`migrateTo` does not keep it**: it sends all funds away and leaves the balances. From a solvent
  state it keeps the invariant exactly when `to` is the contract itself or nothing is recorded
  (`migrateTo_solvent_iff`); `migrateTo_breaks` is a run that breaks it.
* Vulnerable wallet: a refund keeps the invariant exactly when the contract refunds itself or the
  surplus covers the entry paid but not cleared (`leak_solvent_iff`); `leak_breaks` is a run that
  breaks it, and `fixed_refund_keeps` the fixed refund from the same storage, funds and caller.

**When `msg.value` is credited.** On entry, not in the body: `World.enter` adds it to the balance
(`World.enter_ok`), and `deposit` only records it (`deposit_exact`). `deposit_keeps` goes from the
world before the payment to the world after the call.

**The caller is the contract itself.** `World.enter` credits every sender alike, so `deposit_keeps`
needs no premise on the sender; `World.accepts` excludes this one (`accepted_sender`). A payment
to oneself moves no Ether (`State.pay`), so a self-call would run the body without the credit.
`deposit_solvent_iff` is the exact premise however the body is entered, and `selfCall_breaks`
enters it uncredited. `withdraw` and `refund` by the contract itself do not raise the sum and
leave the balance (`withdraw_paid`, `refund_paid`), so they keep the invariant too.

**Callbacks.** All theorems but the `_callback` ones and their controls are about `Prog.run`, which
takes a transfer's callee to change nothing. In `ExecP J`, with `J.pay` set, the callee may leave
any storage and balance satisfying `J`. `withdraw` and `refund` pay before they write, so `J` cannot
be `Solvent`: it can fail when control leaves (`exit_violates`). The premise `callee` of
`withdraw_keeps_callback` and `refund_keeps_callback` says that `J` is exactly solvency up to the
debit still to be written. It is used at the transfer only: owed when control leaves, assumed when
it returns. **This is not reentrancy safety**: a callee that calls `refund` again for the same
caller breaks the premise of `refund_keeps_callback` (`reentry_breaks_premise`). That the 2300 gas
of `transfer` prevent such a call is not modelled here.
-/

namespace Solidity.Examples.SumInvariants.SwcWallet
open MappingSum Lifetime Operations Solidity.Examples.Benchmark.Swc
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- `wallet_01_ok.sol`. -/ abbrev Fixed : Contract := WalletOk.Wallet
/-- `wallet_02_refund_nosub.sol`. -/ abbrev Leaky : Contract := WalletRefundNoSub.Wallet
/-- `balances` of the fixed wallet. -/ abbrev balances : MapSlot Fixed := ⟨"balances", rfl⟩
/-- `balances` of the vulnerable wallet. -/ abbrev leaky : MapSlot Leaky := ⟨"balances", rfl⟩
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {m : MapSlot C}
/-- **The invariant**, of a running state: `sum(balances)` is at most the contract's Ether. -/
def Solvent (m : MapSlot C) {Γ : Ctx} (σ : State C Γ) : Prop := m.sum σ.storage ≤ σ.selfBalance.val
/-- **The invariant**, between transactions. -/
def WorldSolvent (s : World Fixed) : Prop := balances.sum s.storage ≤ s.balance.val
/-- `balances[msg.sender]`. -/
abbrev own (m : MapSlot C) {Γ : Ctx} (σ : State C Γ) : Int :=
  readWord σ.storage (m.cell σ.tx.msgSender)
/-- `amount` of `withdraw(amount);`. -/ abbrev amount (σ : State Fixed [.old, .val .uint]) : Word :=
  (Simple.local (.there .here)).evalT σ
/-- `to` of `migrateTo(to);`. -/ abbrev target (σ : State Fixed [.val .uint]) : Word :=
  (Simple.local .here).evalT σ

/-! ## What a committed call did -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
theorem sum_nonneg (s : Storage C) : 0 ≤ m.sum s :=
  Int.le_trans (bounds s (m.cell ⟨0, rfl⟩)).1 (m.le_sum s _)
/-- The state `t` when `σ` has paid `a` to `k`, and has written nothing. The balance stays when `k`
is the contract itself. -/
structure Paid (σ : State C Γ) (k : Word) (a : Int) (t : State C Δ) : Prop where
  storage : t.storage = σ.storage
  tx : t.tx = σ.tx
  balance : t.selfBalance.val =
    if k = σ.tx.selfAddress then σ.selfBalance.val else σ.selfBalance.val - a
/-- A transfer, keeping the locals: `J` is owed after the payment, and is all that is known of
storage, ledger and balance when control returns. -/
theorem transferHavoc {J : StateInv C} {r a : Val C Γ .uint} {P : Prog C Γ Δ}
    {Q : State C Δ → Prop} (h : ∀ k v, r.evalT σ = .ok k → a.evalT σ = .ok v →
      (∀ t : State C Γ, Paid σ k v.val t → J.at t) ∧
      ∀ st nt sb, J.at (σ.havoc st nt sb) → AfterC J (σ.havoc st nt sb) P Q) :
    AfterC J σ (.cons (.transfer r a) P) Q := by
  have pays : After σ (TRun.transfer r a) fun t => J.at t ∧
      (∀ st nt sb, J.at (t.havoc st nt sb) → AfterC J (t.havoc st nt sb) P Q) := by
    refine transferPaid fun k v hk hv hp => ⟨(h k v hk hv).1 _ ?_, (h k v hk hv).2⟩
    have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
    exact ⟨rfl, rfl, pay_balance hf⟩
  apply AfterC.cons; intro o he
  cases he with
  | det =>
    show Commits _ (COut.ofRes (TRun.transfer r a σ))
    cases hr : TRun.transfer r a σ with
    | error => trivial
    | ok o => exact (pays o hr).2 o.st.storage o.st.net o.st.selfBalance (pays o hr).1
  | transferHalt => trivial
  | transferViolated _ hr hj => exact hj (pays _ hr).1
  | transferResume _ hr _ hj => exact (pays _ hr).2 _ _ _ hj
/-- The constructor writes `creator` only. -/
theorem constructor_exact (J) (σ : State Fixed _) :
    AfterC J σ sumCall[Fixed]{ «constructor» } fun t =>
      t.selfBalance = σ.selfBalance ∧ balances.sum t.storage = balances.sum σ.storage := by
  apply AfterC.callVoid; intro a _
  step assignVal; intro r v t hr _ hs; cases hr
  apply AfterC.nil; intro e; apply AfterC.nil; exact ⟨rfl, balances.frame (by decide) hs⟩
/-- `deposit` records `msg.value` and leaves the balance alone. -/
theorem deposit_exact (J) (σ : State Fixed _) :
    AfterC J σ sumCall[Fixed]{ deposit } fun t =>
      t.selfBalance = σ.selfBalance ∧
      balances.sum t.storage = balances.sum σ.storage + σ.tx.msgValue.val := by
  apply AfterC.callVoid; intro a _; step requireTrue; intro _
  step mapOp; intro v t hc hs
  apply AfterC.nil; intro e; apply AfterC.nil
  refine ⟨rfl, (balances.sum_save _ _ _ _ hs).trans ?_⟩
  rw [Accounting.checked hc]
  show balances.sum σ.storage - ?x + (?x + σ.tx.msgValue.val) = _; omega
/-- After control returned in `g`, the rest of the call lowered the sum by `a` and paid nothing. -/
def Debited (J : StateInv Fixed) (a : State Fixed [] → Int) (t : State Fixed Δ) : Prop :=
  ∃ g : State Fixed [], J.holds g ∧ t.selfBalance = g.selfBalance ∧
    balances.sum t.storage = balances.sum g.storage - a g
/-- `withdraw` in both readings: `J` is owed of the state after the payment, and the debit is of
the state in which control returns. -/
theorem withdraw_steps (J) (σ : State Fixed _) (exit : ∀ {Δ} (t : State Fixed Δ),
      Paid σ σ.tx.msgSender (amount σ).val t → J.at t) :
    AfterC J σ sumCall[Fixed]{ withdraw } (Debited J fun _ => (amount σ).val) := by
  apply AfterC.callVoid; intro a ha; cases ha; step requireTrue; intro _
  apply transferHavoc; intro k v hk hv; cases hk; cases hv
  refine ⟨fun t p => exit t ⟨p.1, p.2, p.3⟩, fun st nt sb hj => ?_⟩
  step mapOp; intro v t hc hs
  apply AfterC.nil; intro e; apply AfterC.nil
  refine ⟨_, hj, rfl, (balances.sum_save _ _ _ _ hs).trans ?_⟩
  rw [Accounting.checked hc]
  show balances.sum st - ?x + (?x - (amount σ).val) = balances.sum st - (amount σ).val; omega
/-- `refund` in both readings: it clears what `balances[msg.sender]` holds when control returns. -/
theorem refund_steps (J) (σ : State Fixed _) (exit : ∀ {Δ} (t : State Fixed Δ),
      Paid σ σ.tx.msgSender (own balances σ) t → J.at t) :
    AfterC J σ sumCall[Fixed]{ refund } (Debited J (own balances)) := by
  apply AfterC.callVoid; intro a ha; cases ha
  apply transferHavoc; intro k v hk hv; cases hk; rw [MapSlot.evalEntry] at hv; cases hv
  refine ⟨fun t p => exit t ⟨p.1, p.2, p.3⟩, fun st nt sb hj => ?_⟩
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  apply AfterC.nil; intro e; apply AfterC.nil
  exact ⟨_, hj, rfl, (balances.sum_save _ _ _ _ hs).trans (Int.add_zero _)⟩

/-! ## The fixed wallet, call by call -/
private abbrev top : StateInv C := ⟨fun _ => True, true⟩
theorem WorldSolvent.ofState {σ : State Fixed Γ} :
    WorldSolvent (World.ofState σ) ↔ Solvent balances σ := by
  unfold WorldSolvent World.ofState Solvent; rw [Storage.resetTransient_none _ rfl]
/-- The initial storage records nothing, so any balance covers it. -/
theorem initial_solvent {σ : State Fixed Γ} (h : σ.storage = Storage.init Fixed) :
    Solvent balances σ := by
  unfold Solvent; rw [h, balances.initial]; exact PrimTy.uint_nonneg _
theorem constructor_keeps : KeepsState (Solvent balances) sumCall[Fixed]{ «constructor» } := by
  intro σ o h run; obtain ⟨hb, hs⟩ := (constructor_exact top σ).run o run
  unfold Solvent; rw [hb, hs]; exact h
/-- **A deployment establishes the invariant.** -/
theorem constructor_establishes {tx : TTx} {e o} (run : Prog.run
      ((State.deploy Fixed tx).withEnv e) sumCall[Fixed]{ «constructor» } = .ok o) :
    WorldSolvent (World.ofState o.st) :=
  WorldSolvent.ofState.2 (constructor_keeps _ _ (initial_solvent rfl) run)
/-- **The exact premise of `deposit`**: when the body starts, the balance covers the recorded
balances and `msg.value`. -/
theorem deposit_solvent_iff {σ : State Fixed _} {o}
    (run : Prog.run σ sumCall[Fixed]{ deposit } = .ok o) :
    Solvent balances o.st ↔ balances.sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  obtain ⟨hb, hs⟩ := (deposit_exact top σ).run o run; unfold Solvent; rw [hb, hs]
/-- **`deposit` keeps the invariant**, from the world before the payment, which `World.enter`
credits, to the world after the call. -/
theorem deposit_keeps {s t : World Fixed} {tx : TTx} (hs : WorldSolvent s)
    (run : Transacts s tx sumCall[Fixed]{ deposit } t) : WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, h₃, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 ((deposit_solvent_iff hr).2 ?_)
  show balances.sum (Storage.resetTransient s.storage) + tx.msgValue.val ≤ b.val
  rw [Storage.resetTransient_none _ rfl]; unfold WorldSolvent at hs; omega
/-- A committed `withdraw` lowers the sum and the balance by `amount`; the balance stays when the
contract pays itself. -/
theorem withdraw_paid {σ : State Fixed _} {o}
    (run : Prog.run σ sumCall[Fixed]{ withdraw } = .ok o) :
    balances.sum o.st.storage = balances.sum σ.storage - (amount σ).val ∧
    o.st.selfBalance.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
      else σ.selfBalance.val - (amount σ).val := by
  obtain ⟨g, p, hb, hs⟩ := (withdraw_steps ⟨fun t => Paid σ _ _ t, true⟩ σ
    fun _ p => ⟨p.1, p.2, p.3⟩).run o run
  rw [hb, hs, p.storage]; exact ⟨rfl, p.balance⟩
/-- A committed `refund` lowers the sum and the balance by the caller's entry; the balance stays
when the contract pays itself. -/
theorem refund_paid {σ : State Fixed _} {o} (run : Prog.run σ sumCall[Fixed]{ refund } = .ok o) :
    balances.sum o.st.storage = balances.sum σ.storage - own balances σ ∧
    o.st.selfBalance.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
      else σ.selfBalance.val - own balances σ := by
  obtain ⟨g, p, hb, hs⟩ := (refund_steps ⟨fun t => Paid σ _ _ t, true⟩ σ
    fun _ p => ⟨p.1, p.2, p.3⟩).run o run
  rw [hb, hs]; unfold own; rw [p.storage, p.tx]; exact ⟨rfl, p.balance⟩
/-- What keeps `Solvent` keeps it from world to world: a credit only adds Ether. With
`withdraw_keeps` and `refund_keeps` it gives those two calls between transactions. -/
theorem keeps_world {P : Prog Fixed Γ Δ} (h : KeepsState (Solvent balances) P) {s t : World Fixed}
    {tx : TTx} (hs : WorldSolvent s) (run : Transacts s tx P t) : WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, h₃, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 (h _ _ ?_ hr)
  show balances.sum (Storage.resetTransient s.storage) ≤ b.val
  rw [Storage.resetTransient_none _ rfl]; have := PrimTy.uint_nonneg tx.msgValue
  unfold WorldSolvent at hs; omega
/-- **Every successful `withdraw` keeps the invariant**, whoever calls. -/
theorem withdraw_keeps : KeepsState (Solvent balances) sumCall[Fixed]{ withdraw } := by
  intro σ o h run; obtain ⟨hs, hb⟩ := withdraw_paid run
  have := PrimTy.uint_nonneg (amount σ)
  unfold Solvent at *; rw [hs, hb]; split <;> omega
/-- **Every successful `refund` keeps the invariant**, whoever calls. -/
theorem refund_keeps : KeepsState (Solvent balances) sumCall[Fixed]{ refund } := by
  intro σ o h run; obtain ⟨hs, hb⟩ := refund_paid run
  have : 0 ≤ own balances σ := (bounds _ _).1
  unfold Solvent at *; rw [hs, hb]; split <;> omega
/-- **Under the invariant the funds cover each recorded balance.** -/
theorem funds_cover {σ : State Fixed Γ} (h : Solvent balances σ) (k : Word) :
    readWord σ.storage (balances.cell k) ≤ σ.selfBalance.val :=
  Int.le_trans (balances.le_sum _ k) h

/-! ## `migrateTo` -/
/-- `migrateTo` writes no storage, and leaves no Ether unless `to` is the contract itself. -/
theorem migrateTo_paid {σ : State Fixed _} {o}
    (run : Prog.run σ sumCall[Fixed]{ migrateTo } = .ok o) : o.st.storage = σ.storage ∧
      o.st.selfBalance.val = if target σ = σ.tx.selfAddress then σ.selfBalance.val else 0 := by
  have h : AfterC ⟨fun t => Paid σ (target σ) σ.selfBalance.val t, true⟩ σ
      sumCall[Fixed]{ migrateTo } fun t => Paid σ (target σ) σ.selfBalance.val t := by
    apply AfterC.callVoid; intro a ha; cases ha; step requireTrue; intro _
    apply transferHavoc; intro k v hk hv; cases hk; cases hv
    exact ⟨fun t p => ⟨p.1, p.2, p.3⟩, fun st nt sb p =>
      .nil fun _ => .nil ⟨p.1, p.2, p.3⟩⟩
  have p := h.run o run; refine ⟨p.storage, p.balance.trans ?_⟩; rw [Int.sub_self]
/-- **`migrateTo` does not keep the invariant.** It sends all funds away and leaves the balances;
from a solvent state the invariant survives exactly when `to` is the contract itself, which keeps
its Ether, or when no balance is recorded. -/
theorem migrateTo_solvent_iff {σ : State Fixed _} {o} (h : Solvent balances σ)
    (run : Prog.run σ sumCall[Fixed]{ migrateTo } = .ok o) :
    Solvent balances o.st ↔ target σ = σ.tx.selfAddress ∨ balances.sum σ.storage = 0 := by
  obtain ⟨hs, hb⟩ := migrateTo_paid run; have := sum_nonneg (m := balances) σ.storage
  unfold Solvent at *; rw [hs, hb]; split
  · rename_i e; exact ⟨fun _ => .inl e, fun _ => h⟩
  · rename_i e; exact ⟨fun h => .inr (by omega), fun h => by have := h.resolve_left e; omega⟩

/-! ## The vulnerable refund -/
/-- The vulnerable `refund` pays the caller's entry and leaves it recorded. -/
theorem leak_paid {σ : State Leaky _} {o} (run : Prog.run σ sumCall[Leaky]{ refund } = .ok o) :
    Paid σ σ.tx.msgSender (own leaky σ) o.st := by
  have h : AfterC ⟨fun t => Paid σ σ.tx.msgSender (own leaky σ) t, true⟩ σ
      sumCall[Leaky]{ refund } fun t => Paid σ σ.tx.msgSender (own leaky σ) t := by
    apply AfterC.callVoid; intro a ha; cases ha
    apply transferHavoc; intro k v hk hv; cases hk; rw [MapSlot.evalEntry] at hv; cases hv
    exact ⟨fun t p => ⟨p.1, p.2, p.3⟩, fun st nt sb p =>
      .nil fun _ => .nil ⟨p.1, p.2, p.3⟩⟩
  exact h.run o run
/-- From a solvent state the vulnerable `refund` keeps the invariant exactly when the contract
refunds itself, or holds the caller's entry on top of all recorded balances. -/
theorem leak_solvent_iff {σ : State Leaky _} {o} (h : Solvent leaky σ)
    (run : Prog.run σ sumCall[Leaky]{ refund } = .ok o) : Solvent leaky o.st ↔
      σ.tx.msgSender = σ.tx.selfAddress ∨
        leaky.sum σ.storage + own leaky σ ≤ σ.selfBalance.val := by
  have p := leak_paid run; unfold Solvent at *; rw [p.storage, p.balance]; split
  · rename_i e; exact ⟨fun _ => .inl e, fun _ => h⟩
  · rename_i e; exact ⟨fun h => .inr (by omega), fun h => by have := h.resolve_left e; omega⟩

/-! ## With callbacks -/
/-- Solvency up to a debit of `a` still to be written. -/
def SolventUpTo (a : State Fixed [] → Int) (g : State Fixed []) : Prop :=
  balances.sum g.storage - a g ≤ g.selfBalance.val
/-- **The premise on the callee**: `J` holds exactly in the states solvent up to `a`. `→` is what
the callee guarantees when it returns; `←` makes it owed when control leaves. -/
def CalleeKeepsUpTo (J : StateInv Fixed) (a : State Fixed [] → Int) : Prop :=
  ∀ g, J.holds g ↔ SolventUpTo a g
theorem Debited.solvent {J : StateInv Fixed} {a} (callee : CalleeKeepsUpTo J a) {t : State Fixed Δ}
    (h : Debited J a t) : Solvent balances t := by
  obtain ⟨g, hj, hb, hs⟩ := h; unfold Solvent; rw [hb, hs]; exact (callee g).1 hj
/-- `withdraw` keeps the invariant if the callee keeps it up to `amount` (`callee`: used at the
transfer, after the payment and before the debit). -/
theorem withdraw_keeps_callback {J : StateInv Fixed} {σ : State Fixed _}
    (callee : CalleeKeepsUpTo J fun _ => (amount σ).val) (h : Solvent balances σ) :
    AfterC J σ sumCall[Fixed]{ withdraw } (Solvent balances) := by
  refine (withdraw_steps J σ fun t p => (callee _).2 ?_).mono fun _ => Debited.solvent callee
  show balances.sum t.storage - (amount σ).val ≤ t.selfBalance.val
  have := PrimTy.uint_nonneg (amount σ)
  unfold Solvent at h; rw [p.storage, p.balance]; split <;> omega
/-- `refund` keeps the invariant if the callee keeps it up to the entry `balances[msg.sender]`,
read in the state it leaves (`callee`: used at the transfer, after the payment and before the
entry is cleared). A callee that re-enters `refund` for the same caller can break the premise:
`reentry_breaks_premise`. -/
theorem refund_keeps_callback {J : StateInv Fixed} (callee : CalleeKeepsUpTo J (own balances))
    {σ : State Fixed _} (h : Solvent balances σ) :
    AfterC J σ sumCall[Fixed]{ refund } (Solvent balances) := by
  refine (refund_steps J σ fun t p => (callee _).2 ?_).mono fun _ => Debited.solvent callee
  have e : own balances t = own balances σ := by unfold own; rw [p.storage, p.tx]
  have : 0 ≤ own balances σ := (bounds _ _).1
  show balances.sum t.storage - own balances t ≤ t.selfBalance.val
  unfold Solvent at h; rw [e, p.storage, p.balance]; split <;> omega

/-! ## Runs -/
/-- `s` with `5` recorded for `k`. -/
def credit (m : MapSlot C) (s : Storage C) (k : Word) : Storage C :=
  (s.save (m.cell k) (.prim ⟨5, rfl⟩)).getD s
theorem credit_sum {s : Storage C} {k : Word} (h : readWord s (m.cell k) = 0) :
    m.sum (credit m s k) = m.sum s + 5 := by
  obtain ⟨t, ht⟩ := Storage.save_of_find (m.find_entry s k) (.prim ⟨5, rfl⟩)
  unfold credit; rw [ht]; refine (m.sum_save _ _ _ _ ht).trans ?_
  rw [h, Int.sub_zero]
/-- `5` recorded for `1`, and nothing else; the creator is `0`. -/
def book (m : MapSlot C) : Storage C := credit m (Storage.init C) ⟨1, rfl⟩
theorem book_sum : m.sum (book m) = 5 := by
  have h₀ := m.le_sum (Storage.init C) ⟨1, rfl⟩
  have h₁ := (bounds (Storage.init C) (m.cell ⟨1, rfl⟩)).1
  rw [m.initial] at h₀
  unfold book; rw [credit_sum (Int.le_antisymm h₀ h₁), m.initial]; rfl
/-- `sender` calls the contract at `9`, which holds the recorded `5` and no more. -/
def tight (m : MapSlot C) (sender : Word) (env : TEnv C [] Γ) (value : Word := ⟨0, rfl⟩) :
    State C Γ :=
  { storage := book m, H := [], heap := Heap.empty, env, selfBalance := ⟨5, rfl⟩,
    tx := { msgSender := sender, selfAddress := ⟨9, rfl⟩, msgValue := value } }
theorem tight_solvent {k v : Word} {env : TEnv C [] Γ} : Solvent m (tight m k env v) :=
  Int.le_of_eq book_sum
/-- `1` calls the vulnerable `refund`. -/ def leakCall : State Leaky [] := tight leaky ⟨1, rfl⟩ ()
/-- `1` calls the fixed `refund`. -/ def refundCall : State Fixed [] := tight balances ⟨1, rfl⟩ ()
/-- The creator `0` calls `migrateTo(7)`. -/ def moveCall : State Fixed [.val .uint] :=
  tight balances ⟨0, rfl⟩ (⟨7, rfl⟩, ())
/-- The contract at `9` calls its own `deposit` with all it holds, `5`, and gets no credit. -/
def selfCall : State Fixed [.old] := tight balances ⟨9, rfl⟩ (book balances, ()) ⟨5, rfl⟩
theorem commits {ε α : Type} {x : Except ε α} (h : x.isOk = true) : ∃ o, x = .ok o := by
  cases x with | error => cases h | ok o => exact ⟨o, rfl⟩
/-- **One vulnerable refund breaks the invariant**: `1` gets its `5`, and they stay recorded. -/
theorem leak_breaks : Solvent leaky leakCall ∧
    ∃ o, Prog.run leakCall sumCall[Leaky]{ refund } = .ok o ∧
      ¬ Solvent leaky o.st := by
  obtain ⟨o, hr⟩ := commits (x := Prog.run leakCall sumCall[Leaky]{ refund })
    (by decide +kernel)
  refine ⟨tight_solvent, o, hr, fun h => ?_⟩
  have h := ((leak_solvent_iff tight_solvent hr).1 h).resolve_left (by decide)
  have e : own leaky leakCall = 5 := by decide +kernel
  change leaky.sum (book leaky) + own leaky leakCall ≤ 5 at h
  rw [e, book_sum] at h; exact absurd h (by decide)
/-- The fixed refund from the same storage, funds and caller commits and keeps the invariant. -/
theorem fixed_refund_keeps :
    ∃ o, Prog.run refundCall sumCall[Fixed]{ refund } = .ok o ∧
      Solvent balances o.st := by
  obtain ⟨o, hr⟩ := commits (x := Prog.run refundCall sumCall[Fixed]{ refund })
    (by decide +kernel)
  exact ⟨o, hr, refund_keeps _ _ tight_solvent hr⟩
/-- With callbacks and `J := Solvent`, that call is `violated`: `Solvent` fails when control
leaves. So the callback theorems cannot take it as the callee's invariant. -/
theorem exit_violates :
    ExecP ⟨Solvent balances, true⟩ refundCall sumCall[Fixed]{ refund } .violated := by
  obtain ⟨o, hr⟩ := commits (x := TRun.transfer (.simple (.env .msgSender rfl))
    (.read (.index .map (.loc (.root "balances" rfl)) (.simple (.env .msgSender rfl)))) refundCall)
    (by decide +kernel)
  refine .violated ?_
  refine ExecS.callBody (σ := refundCall) (args := .nil) (ret := .rets .nil) (o := .violated)
    (a := (show TEnv Fixed _ [] from ())) rfl (.violated (.transferViolated rfl hr ?_))
  refine transferPaid (R := fun t => ¬ Solvent balances t) (fun k v hk hv hp => ?_) o hr
  have hb := pay_balance (addr := k) (of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1)
  cases hk; rw [MapSlot.evalEntry] at hv; cases hv
  have e : own balances refundCall = 5 := by decide +kernel
  intro h; replace h := Int.le_trans h (Int.le_of_eq hb)
  change balances.sum (book balances) ≤ 5 - own balances refundCall at h
  rw [e, book_sum] at h; exact absurd h (by decide)
/-- `5` recorded for each of `1` and `2`, and `5` held: a `refund` by `1` has paid its `5` of `10`
and not yet cleared the entry. -/
def paused : State Fixed [] :=
  { refundCall with storage := credit balances (book balances) ⟨2, rfl⟩ }
/-- **Re-entry breaks the callee's premise**: at the pause the state is solvent up to the entry; a
second `refund` by `1` commits and leaves one that is not. -/
theorem reentry_breaks_premise : SolventUpTo (own balances) paused ∧
    ∃ o, Prog.run paused sumCall[Fixed]{ refund } = .ok o ∧
      ¬ SolventUpTo (own balances) o.st := by
  obtain ⟨o, hr⟩ := commits (x := Prog.run paused sumCall[Fixed]{ refund }) (by decide +kernel)
  have e : own balances paused = 5 := by decide +kernel
  have hs : balances.sum paused.storage = 5 + 5 :=
    (credit_sum (by decide +kernel)).trans (by rw [book_sum])
  have z : (Prog.run paused sumCall[Fixed]{ refund }).toOption.map (fun o => own balances o.st) =
    some 0 := by decide +kernel
  rw [hr] at z; have z : own balances o.st = 0 := Option.some.inj z
  obtain ⟨h₁, h₂⟩ := refund_paid hr
  rw [if_neg (by decide)] at h₂
  have hb : paused.selfBalance.val = 5 := rfl
  unfold SolventUpTo; refine ⟨?_, o, hr, ?_⟩ <;> omega
/-- **`migrateTo` breaks the invariant**: the creator `0` sends the `5` recorded for `1` to `7`. -/
theorem migrateTo_breaks : Solvent balances moveCall ∧
    ∃ o, Prog.run moveCall sumCall[Fixed]{ migrateTo } = .ok o ∧
      ¬ Solvent balances o.st := by
  obtain ⟨o, hr⟩ := commits (x := Prog.run moveCall
    sumCall[Fixed]{ migrateTo }) (by decide +kernel)
  refine ⟨tight_solvent, o, hr, fun h => ?_⟩
  have h := ((migrateTo_solvent_iff tight_solvent hr).1 h).resolve_left (by decide)
  change balances.sum (book balances) = 0 at h; rw [book_sum] at h; exact absurd h (by decide)
/-- Uncredited, the contract's own `deposit` breaks the invariant. -/
theorem selfCall_breaks : selfCall.tx.msgSender = selfCall.tx.selfAddress ∧
    Solvent balances selfCall ∧
    ∃ o, Prog.run selfCall sumCall[Fixed]{ deposit } = .ok o ∧ ¬ Solvent balances o.st := by
  obtain ⟨o, hr⟩ := commits (x := Prog.run selfCall sumCall[Fixed]{ deposit }) (by decide +kernel)
  refine ⟨rfl, tight_solvent, o, hr, fun h => ?_⟩
  have h : balances.sum (book balances) + 5 ≤ 5 := (deposit_solvent_iff hr).1 h
  rw [book_sum] at h; exact absurd h (by decide)

/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @initial_solvent; have := @constructor_keeps; have := @constructor_establishes
  have := @deposit_solvent_iff; have := @deposit_keeps; have := @withdraw_paid
  have := @withdraw_keeps; have := @refund_paid; have := @refund_keeps; have := @funds_cover
  have := @migrateTo_paid; have := @migrateTo_solvent_iff; have := @leak_paid
  have := @leak_solvent_iff; have := @withdraw_keeps_callback; have := @refund_keeps_callback
  have := leak_breaks; have := fixed_refund_keeps; have := exit_violates
  have := migrateTo_breaks; have := selfCall_breaks; have := @keeps_world
  have := reentry_breaks_premise; trivial
/-- info: 'Solidity.Examples.SumInvariants.SwcWallet.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.SwcWallet
