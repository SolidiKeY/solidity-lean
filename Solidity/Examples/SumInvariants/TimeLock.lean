import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.Benchmark.SolkeyMisc.TimeLock

/-!
# TimeLock: the contract's Ether covers all locked credits, and locks do not change them

`Solvent`: the exact sum of `balances` (`MapSlot.sum`) is at most the contract's own balance. The
port `Benchmark/SolkeyMisc/TimeLock.lean` is unchanged. The theorems on calls are about one committed call each
(`Prog.run`, where a transfer's callee runs no code); no reachability over sequences is defined.

* `deposit_exact`, `increase_exact`, `withdraw_exact`: what a call that returns did to the
  credits and the funds.
* `deposit_solvent_iff` gives the exact balance requirement at entry to the body.
  A paid deposit from another account preserves solvency (`deposit_other`). A committed
  self-deposit leaves the contract solvent exactly when its pre-payment balance covers
  the old credits plus `msg.value` (`deposit_self`). The example `deposit_self_breaks`
  starts solvent and lacks that extra coverage.
* `withdraw_keeps` proves that a committed withdrawal preserves solvency for any caller.
  For another account the surplus of funds over credits stays the same (`withdraw_other`).
  For the contract itself no Ether moves and the surplus grows by the cleared credit
  (`withdraw_self`).
* `increase_exact` shows that `increaseLockTime` changes neither credits nor funds nor the
  ledger. Its argument changes the sum of `lockTime` (`increase_locks`). Solvency sums
  only `balances`.
* `world_keeps` proves solvency for all three calls under `Transacts`. This relation uses
  `World.enter`, which credits `msg.value` for every sender.
* `spares_others`: no function lowers another account's credit (nor raises it: the `_exact`
  theorems); `functions` lists the functions of the contract.
* `clears_other_breaks`: the control, a `withdraw` that clears the credit of a second address. On a
  store where the port's `withdraw` commits (`withdraw_commits`) it lowers another account's credit
  and breaks the invariant.
-/

namespace Solidity.Examples.SumInvariants.TimeLock
-- Check each declaration before elaborating the next to limit peak memory.
set_option Elab.async false

open MappingSum Lifetime Operations Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
open FeeOnTransfer (Adds read_root)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

/-! ## The invariant, of any contract with such a mapping -/
section General
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {m : MapSlot C}
/-- **Solvency**: the entries of `m` sum to at most the contract's own balance. -/
def Solvent (m : MapSlot C) (σ : State C Γ) : Prop := m.sum σ.storage ≤ σ.selfBalance.val
/-- A committed run of `P` lowers no entry of `m` but the caller's. -/
def Spares (m : MapSlot C) (P : Prog C Γ Δ) : Prop :=
  ∀ (σ : State C Γ) (o : Out C σ.H Δ), Prog.run σ P = .ok o → ∀ k, k ≠ σ.tx.msgSender →
    readWord σ.storage (m.cell k) ≤ readWord o.st.storage (m.cell k)
/-- `>` on two `uint` operands that evaluate. -/
theorem gt_of_true {a b : Val C Γ .uint} {x y : Word} {ha hq} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) (h : (.binop .gt ha hq a b : Val C Γ .bool).evalT σ = .ok true) :
    y.val < x.val := by
  have e : (.binop .gt ha hq a b : Val C Γ .bool).evalT σ =
      .ok (decide (y.val < x.val) : Bool) := by
    show (a.evalT σ >>= _) = _; rw [hx]
    show (b.evalT σ >>= _) = _; rw [hy]; rfl
  rw [e] at h; exact of_decide_eq_true (Except.ok.inj h)
/-- No payment calls back. -/
abbrev plain : StateInv C := ⟨fun _ => True, false⟩
end General

/-- `balances`, the credits. -/ abbrev credits : MapSlot TimeLock := ⟨"balances", rfl⟩
/-- `lockTime`, also of `uint` values. -/ abbrev locks : MapSlot TimeLock := ⟨"lockTime", rfl⟩
/-- `timeNow`. -/ abbrev now : SRef TimeLock (.prim .uint) := .ofRoot "timeNow" rfl
/-- `balances[k]`. -/
abbrev credit (s : Storage TimeLock) (k : Word) : Int := readWord s (credits.cell k)
/-- `deposit();`. -/ abbrev depositCall := sumCall[TimeLock]{ deposit }
/-- `increaseLockTime(_secondsToIncrease);`. -/
abbrev increaseCall := sumCall[TimeLock]{ increaseLockTime }
/-- `withdraw();`. -/ abbrev withdrawCall := sumCall[TimeLock]{ withdraw }
/-- The functions that the theorems below cover are all that the contract has. -/
theorem functions : TimeLock.funs.map (·.1) = ["deposit", "increaseLockTime", "withdraw"] := rfl

/-! ## What a call that returns did -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
/-- `deposit` adds `msg.value` to the caller's credit and leaves the balance alone. -/
theorem deposit_exact {σ : State TimeLock _} {o} (run : Prog.run σ depositCall = .ok o) :
    o.st.selfBalance = σ.selfBalance ∧
    credits.sum o.st.storage = credits.sum σ.storage + σ.tx.msgValue.val ∧
    ∀ k, credit o.st.storage k =
      credit σ.storage k + if k = σ.tx.msgSender then σ.tx.msgValue.val else 0 := by
  refine AfterC.run (J := plain) (Q := fun t => t.selfBalance = σ.selfBalance ∧
    credits.sum t.storage = credits.sum σ.storage + σ.tx.msgValue.val ∧ ∀ k, credit t.storage k =
      credit σ.storage k + if k = σ.tx.msgSender then σ.tx.msgValue.val else 0) ?_ o run
  apply AfterC.callVoid; intro a ha
  step mapOp; intro v t hc hs
  step assignVal; intro r w u hr _ hu; cases hr
  apply AfterC.nil; intro e; apply AfterC.nil
  have hv := Accounting.checked (x := credit σ.storage σ.tx.msgSender + σ.tx.msgValue.val) hc
  have h : Adds credits σ.storage σ.tx.msgSender σ.tx.msgValue.val t := ⟨v, hv, hs⟩
  refine ⟨rfl, (credits.frame (show "lockTime" ≠ "balances" by decide) hu).trans h.sum, fun k => ?_⟩
  refine (read_root (show "lockTime" ≠ "balances" by decide) hu).trans ?_
  split
  · subst k; exact (read_save hs).trans hv
  · rw [Int.add_zero]; exact h.other ‹_›
/-- **`increaseLockTime` changes neither the credits nor the funds**, nor the ledger. It adds its
argument to the caller's lock. -/
theorem increase_exact {σ : State TimeLock _} {o} (run : Prog.run σ increaseCall = .ok o) :
    o.st.selfBalance = σ.selfBalance ∧ o.st.net = σ.net ∧
    credits.sum o.st.storage = credits.sum σ.storage ∧
    (∀ k, credit o.st.storage k = credit σ.storage k) ∧
    Adds locks σ.storage σ.tx.msgSender σ.env.2.1.val o.st.storage := by
  refine AfterC.run (J := plain) (Q := fun t => t.selfBalance = σ.selfBalance ∧ t.net = σ.net ∧
    credits.sum t.storage = credits.sum σ.storage ∧
    (∀ k, credit t.storage k = credit σ.storage k) ∧
    Adds locks σ.storage σ.tx.msgSender σ.env.2.1.val t.storage) ?_ o run
  apply AfterC.callVoid; intro a ha; cases ha
  step mapOp; intro v t hc hs
  apply AfterC.nil; intro e; apply AfterC.nil
  exact ⟨rfl, rfl, credits.frame (show "lockTime" ≠ "balances" by decide) hs,
    fun k => read_root (show "lockTime" ≠ "balances" by decide) hs, v, Accounting.checked hc, hs⟩
/-- The sum of `lockTime` does move, by the argument. -/
theorem increase_locks {σ : State TimeLock _} {o} (run : Prog.run σ increaseCall = .ok o) :
    locks.sum o.st.storage = locks.sum σ.storage + σ.env.2.1.val :=
  (increase_exact run).2.2.2.2.sum
/-- What a `withdraw` that returns did from `σ` to `t`. -/
structure Withdrew {Γ Δ : Ctx} (σ : State TimeLock Γ) (t : State TimeLock Δ) : Prop where
  /-- The caller had a credit, -/
  positive : 0 < credit σ.storage σ.tx.msgSender
  /-- the caller's lock had passed, -/
  unlocked : readWord σ.storage (locks.cell σ.tx.msgSender) < readWord σ.storage now
  /-- and the contract held the credit. -/
  funded : credit σ.storage σ.tx.msgSender ≤ σ.selfBalance.val
  /-- The caller's credit is cleared, -/
  cleared : credit t.storage σ.tx.msgSender = 0
  /-- the others stay, -/
  others : ∀ k, k ≠ σ.tx.msgSender → credit t.storage k = credit σ.storage k
  /-- **the sum falls by exactly the caller's old credit**, -/
  sum : credits.sum t.storage = credits.sum σ.storage - credit σ.storage σ.tx.msgSender
  /-- and so does the balance, unless the contract pays itself. -/
  funds : t.selfBalance.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - credit σ.storage σ.tx.msgSender
/-- **A `withdraw` that returns** lowers the sum by exactly the caller's old credit, and returns
only after the caller's lock has passed. -/
theorem withdraw_exact {σ : State TimeLock _} {o} (run : Prog.run σ withdrawCall = .ok o) :
    Withdrew σ o.st := by
  refine AfterC.run (J := plain) (Q := Withdrew σ) ?_ o run
  apply AfterC.callVoid; intro a ha
  step requireTrue; intro h₁; replace h₁ := gt_of_true (MapSlot.evalEntry _ _) rfl h₁
  step requireTrue; intro h₂
  obtain ⟨n, hn, en⟩ := evalRoot (C := TimeLock) (σ := σ.withEnv a) (name := "timeNow") rfl
  replace h₂ := gt_of_true hn (MapSlot.evalEntry _ _) h₂; rw [en] at h₂
  step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  step transferPaid; intro addr amt hr ha hp; cases hr; cases ha
  apply AfterC.nil; intro e; apply AfterC.nil
  have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  have h : Adds credits σ.storage σ.tx.msgSender (-credit σ.storage σ.tx.msgSender) t :=
    ⟨_, (Int.add_right_neg _).symm, hs⟩
  exact ⟨h₁, h₂, hf, read_save hs, fun k hk => h.other hk, h.sum, pay_balance hf⟩

/-! ## Solvency, call by call -/
/-- The invariant holds at deployment. -/
theorem initially {tx : TTx} : Solvent credits (State.deploy TimeLock tx) :=
  Int.le_trans (Int.le_of_eq credits.initial) (PrimTy.uint_nonneg _)
/-- **The funds cover every single credit.** -/
theorem covers {Γ : Ctx} {σ : State TimeLock Γ} (h : Solvent credits σ) (k : Word) :
    credit σ.storage k ≤ σ.selfBalance.val := Int.le_trans (credits.le_sum _ k) h
/-- The body starts with the funds that `msg.value` leaves of the funds `b` before the payment:
a payment by the contract to itself moves no Ether. This is the credit of
`ContractWorld.World.enter`; `Lifetime.World.enter` has no such case. -/
def Entered {Γ : Ctx} (σ : State TimeLock Γ) (b : Word) : Prop :=
  σ.selfBalance.val = if σ.tx.msgSender = σ.tx.selfAddress then b.val else b.val + σ.tx.msgValue.val
section Deposit
variable {σ : State TimeLock [.old]} {o : Out TimeLock σ.H [.old]} {b : Word}
/-- **The exact premise of `deposit`**: when the body starts, the balance covers the credits and
`msg.value`. -/
theorem deposit_solvent_iff (run : Prog.run σ depositCall = .ok o) :
    Solvent credits o.st ↔ credits.sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  obtain ⟨hb, hs, _⟩ := deposit_exact run; unfold Solvent; rw [hb, hs]
/-- **`deposit` from another account keeps the invariant**: the payment raised the funds `b`. -/
theorem deposit_other (ne : σ.tx.msgSender ≠ σ.tx.selfAddress) (paid : Entered σ b)
    (h : credits.sum σ.storage ≤ b.val) (run : Prog.run σ depositCall = .ok o) :
    Solvent credits o.st := by
  unfold Entered at paid; rw [if_neg ne] at paid; exact (deposit_solvent_iff run).2 (by omega)
/-- **`deposit` from the contract itself** moves no Ether but records a credit: it keeps the
invariant exactly when the funds `b` covered the credits and `msg.value` already. -/
theorem deposit_self (self : σ.tx.msgSender = σ.tx.selfAddress) (paid : Entered σ b)
    (run : Prog.run σ depositCall = .ok o) :
    Solvent credits o.st ↔ credits.sum σ.storage + σ.tx.msgValue.val ≤ b.val := by
  unfold Entered at paid; rw [if_pos self] at paid; exact paid ▸ deposit_solvent_iff run
end Deposit
/-- `increaseLockTime` keeps the invariant. -/
theorem increase_keeps : KeepsState (Solvent credits) increaseCall := fun σ o h run => by
  obtain ⟨hb, _, hs, _⟩ := increase_exact run; unfold Solvent; rw [hb, hs]; exact h
section Withdraw
variable {σ : State TimeLock [.oldNet, .old]} {o : Out TimeLock σ.H [.oldNet, .old]}
/-- **`withdraw` by another account**: funds and credits fall alike, so the surplus stays. -/
theorem withdraw_other (ne : σ.tx.msgSender ≠ σ.tx.selfAddress)
    (run : Prog.run σ withdrawCall = .ok o) :
    o.st.selfBalance.val - credits.sum o.st.storage =
      σ.selfBalance.val - credits.sum σ.storage := by
  have w := withdraw_exact run; have := w.funds; have := w.sum; rw [if_neg ne] at *; omega
/-- **`withdraw` by the contract itself**: the funds stay, so the surplus grows by the credit. -/
theorem withdraw_self (self : σ.tx.msgSender = σ.tx.selfAddress)
    (run : Prog.run σ withdrawCall = .ok o) :
    o.st.selfBalance.val - credits.sum o.st.storage =
      σ.selfBalance.val - credits.sum σ.storage + credit σ.storage σ.tx.msgSender := by
  have w := withdraw_exact run; have := w.funds; have := w.sum; rw [if_pos self] at *; omega
end Withdraw
/-- **`withdraw` keeps the invariant** whoever calls. -/
theorem withdraw_keeps : KeepsState (Solvent credits) withdrawCall := fun σ o h run => by
  have := (withdraw_exact run).positive; unfold Solvent at *
  by_cases e : σ.tx.msgSender = σ.tx.selfAddress
  · have := withdraw_self e run; omega
  · have := withdraw_other e run; omega
/-- The invariant between transactions. -/
def WorldSolvent (s : World TimeLock) : Prop := credits.sum s.storage ≤ s.balance.val
/-- What a body that keeps the invariant after the credit of `msg.value` does to a world. -/
theorem transacts {Γ Δ : Ctx} {P : Prog TimeLock Γ Δ}
    (h : ∀ (σ : State TimeLock Γ) (o : Out TimeLock σ.H Δ), Prog.run σ P = .ok o →
      credits.sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val → Solvent credits o.st)
    {s t : World TimeLock} {tx : TTx} (hs : WorldSolvent s) (run : Transacts s tx P t) :
    WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, hb, rfl⟩ := World.enter_ok he
  have := h _ o hr (by
    show credits.sum (Storage.resetTransient s.storage) + tx.msgValue.val ≤ b.val
    rw [Storage.resetTransient_none _ rfl]; unfold WorldSolvent at hs; omega)
  show credits.sum (Storage.resetTransient o.st.storage) ≤ _
  rw [Storage.resetTransient_none _ rfl]; exact this
/-- All three calls preserve solvency under `Transacts`, which requires successful
`World.enter` and execution. Entry credits `msg.value` for every sender.
`World.accepts` is a separate predicate that excludes self-calls (`accepted_sender`). -/
theorem world_keeps {s t : World TimeLock} {tx : TTx} (hs : WorldSolvent s) :
    (Transacts s tx depositCall t → WorldSolvent t) ∧
    (Transacts s tx increaseCall t → WorldSolvent t) ∧
    (Transacts s tx withdrawCall t → WorldSolvent t) := by
  refine ⟨transacts (fun _ _ r => (deposit_solvent_iff r).2) hs,
    transacts (fun σ _ r h => increase_keeps _ _ ?_ r) hs,
    transacts (fun σ _ r h => withdraw_keeps _ _ ?_ r) hs⟩ <;>
  · have := PrimTy.uint_nonneg σ.tx.msgValue; unfold Solvent; omega

/-! ## Nobody lowers another account's credit -/
/-- **No function lets an account lower another account's credit** (`functions`: these are all). -/
theorem spares_others : Spares credits depositCall ∧ Spares credits increaseCall ∧
    Spares credits withdrawCall := by
  refine ⟨fun σ o r k hk => ?_, fun σ o r k _ => Int.le_of_eq ((increase_exact r).2.2.2.1 k).symm,
    fun σ o r k hk => Int.le_of_eq ((withdraw_exact r).others k hk).symm⟩
  have := (deposit_exact r).2.2 k; rw [if_neg hk, Int.add_zero] at this; exact Int.le_of_eq this.symm

/-! ## Controls -/
/-- The port's state variables and its `withdraw` alone, which takes an account `other` and clears
the credit of `other` instead of the caller's. -/
def ClearsOther : Contract := contract!{
  mapping(address => uint256) public balances;
  mapping(address => uint256) public lockTime;
  uint256 timeNow;
  function withdraw(address other) public {
    require(balances[msg.sender] > 0);
    require(timeNow > lockTime[msg.sender]);
    uint256 amount = balances[msg.sender];
    balances[other] = 0;
    msg.sender.transfer(amount);
  }
}
/-- Its `balances`. -/ abbrev badCredits : MapSlot ClearsOther := ⟨"balances", rfl⟩
/-- `1` is credited `5` and `2` is credited `3`, at time `1`; no lock is set. -/
def book {C : Contract} (m : MapSlot C) (now : SRef C (.prim .uint)) : Storage C :=
  (((Storage.init C).save (m.cell ⟨1, rfl⟩) (.prim ⟨5, rfl⟩)).bind fun s =>
    (s.save (m.cell ⟨2, rfl⟩) (.prim ⟨3, rfl⟩)).bind (·.save now (.prim ⟨1, rfl⟩))).getD
      (Storage.init C)
theorem two_ne_one : (⟨2, rfl⟩ : Word) ≠ ⟨1, rfl⟩ :=
  fun e => absurd (congrArg Subtype.val e) (by decide)
/-- The entries of `book` sum to `8`. -/
theorem book_sum {C : Contract} {m : MapSlot C} {now : SRef C (.prim .uint)}
    (hn : now.root ≠ m.name) (ht : now.path.total = true) : m.sum (book m now) = 8 := by
  obtain ⟨s, h₁⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total
    (Storage.init C) (m.cell ⟨1, rfl⟩) rfl (.prim ⟨5, rfl⟩))
  obtain ⟨t, h₂⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total
    s (m.cell ⟨2, rfl⟩) rfl (.prim ⟨3, rfl⟩))
  obtain ⟨u, h₃⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total t now ht (.prim ⟨1, rfl⟩))
  have zero (k) : readWord (Storage.init C) (m.cell k) = 0 := by
    have := m.le_sum (Storage.init C) k; have := (bounds (Storage.init C) (m.cell k)).1
    rw [m.initial] at *; omega
  have a₁ : Adds m (Storage.init C) ⟨1, rfl⟩ 5 s := ⟨_, by rw [zero]; rfl, h₁⟩
  have a₂ : Adds m s ⟨2, rfl⟩ 3 t := ⟨_, by rw [a₁.other two_ne_one, zero]; rfl, h₂⟩
  unfold book
  rw [h₁, Option.bind_some, h₂, Option.bind_some, h₃, Option.getD_some, m.frame hn h₃, a₂.sum,
    a₁.sum, m.initial]; rfl
/-- `sender` calls the contract at `self`, which holds `8`, on a given store. -/
def call {C : Contract} {Γ : Ctx} (s : Storage C) (env : TEnv C [] Γ) (sender self value : Word) :
    State C Γ :=
  { storage := s, H := [], heap := Heap.empty, env, selfBalance := ⟨8, rfl⟩,
    tx := { msgSender := sender, selfAddress := self, msgValue := value } }
/-- The port's store. -/ abbrev good : Storage TimeLock := book credits now
/-- `1` withdraws from the port at `self`. -/ abbrev leaving (self : Word) :=
  call (Γ := [.oldNet, .old]) good ([], good, ()) ⟨1, rfl⟩ self ⟨0, rfl⟩
/-- The port's `withdraw` commits in the control's state, for another caller and for itself. -/
theorem withdraw_commits (self : Word) (h : self = ⟨9, rfl⟩ ∨ self = ⟨1, rfl⟩) :
    Solvent credits (leaving self) ∧ ∃ o, Prog.run (leaving self) withdrawCall = .ok o := by
  refine ⟨Int.le_of_eq (book_sum (by decide) rfl), ?_⟩
  have ok : (Prog.run (leaving self) withdrawCall).isOk = true := by
    rcases h with rfl | rfl <;> decide +kernel
  cases hr : Prog.run (leaving self) withdrawCall with
  | error => rw [hr] at ok; cases ok
  | ok o => exact ⟨o, rfl⟩
/-- The contract at `1` calls its own `deposit` with `5`; no Ether arrives.
A constructed entry state: no code of the port makes this call. -/
abbrev selfPay := call (Γ := [.old]) good (good, ()) ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨5, rfl⟩
/-- **The contract paying itself**: funded and committed, it breaks the invariant. -/
theorem deposit_self_breaks : Entered selfPay ⟨8, rfl⟩ ∧ Solvent credits selfPay ∧
    ∃ o, Prog.run selfPay depositCall = .ok o ∧ ¬ Solvent credits o.st := by
  refine ⟨rfl, Int.le_of_eq (book_sum (by decide) rfl), ?_⟩
  have ok : (Prog.run selfPay depositCall).isOk = true := by decide +kernel
  cases hr : Prog.run selfPay depositCall with
  | error => rw [hr] at ok; cases ok
  | ok o =>
    refine ⟨o, rfl, fun h => ?_⟩
    have : credits.sum good + 5 ≤ 8 := (deposit_solvent_iff hr).1 h
    rw [book_sum (by decide) rfl] at this; exact absurd this (by decide)
/-- The control's store. -/
abbrev bad : Storage ClearsOther := book badCredits (.ofRoot "timeNow" rfl)
/-- The control's call. -/ abbrev clearing := sumCall[ClearsOther]{ withdraw }
/-- `1` calls `withdraw(2)` on the control at `9`. -/ abbrev robbing :=
  call (Γ := [.val .uint]) bad (⟨2, rfl⟩, ()) ⟨1, rfl⟩ ⟨9, rfl⟩ ⟨0, rfl⟩
/-- **Control**: `withdraw(2)` by `1` commits, pays `5` of the `8` held and clears the `3` of `2`.
The invariant held and does not any more: `1` still has its `5`. Another account's credit fell. -/
theorem clears_other_breaks : Solvent badCredits robbing ∧
    readWord bad (badCredits.cell ⟨2, rfl⟩) = 3 ∧
    (∃ o, Prog.run robbing clearing = .ok o ∧ readWord o.st.storage (badCredits.cell ⟨1, rfl⟩) = 5 ∧
      readWord o.st.storage (badCredits.cell ⟨2, rfl⟩) = 0 ∧ o.st.selfBalance.val = 3 ∧
      ¬ Solvent badCredits o.st) ∧
    ¬ Spares badCredits clearing := by
  have ok : (match Prog.run robbing clearing with
    | .ok o => decide (readWord o.st.storage (badCredits.cell ⟨1, rfl⟩) = 5 ∧
        readWord o.st.storage (badCredits.cell ⟨2, rfl⟩) = 0 ∧ o.st.selfBalance.val = 3)
    | .error _ => false) = true := by decide +kernel
  have was : readWord bad (badCredits.cell ⟨2, rfl⟩) = 3 := by decide +kernel
  refine ⟨Int.le_of_eq (book_sum (by decide) rfl), was, ?_⟩
  cases hr : Prog.run robbing clearing with
  | error => rw [hr] at ok; cases ok
  | ok o =>
    rw [hr] at ok; obtain ⟨h₁, h₂, h₃⟩ := of_decide_eq_true ok
    refine ⟨⟨o, rfl, h₁, h₂, h₃, fun h => ?_⟩, fun h => ?_⟩
    · have := badCredits.le_sum o.st.storage ⟨1, rfl⟩; unfold Solvent at h; omega
    · have : readWord bad _ ≤ _ := h _ o hr ⟨2, rfl⟩ two_ne_one
      rw [was, h₂] at this; exact absurd this (by decide)

/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := functions; have := @initially; have := @covers; have := @deposit_exact
  have := @deposit_solvent_iff; have := @increase_keeps; have := @deposit_other
  have := @deposit_self; have := @deposit_self_breaks; have := @increase_exact
  have := @increase_locks; have := @withdraw_exact; have := @withdraw_other; have := @withdraw_self
  have := @withdraw_keeps; have := @world_keeps; have := spares_others; have := withdraw_commits
  have := clears_other_breaks; trivial
/-- info: 'Solidity.Examples.SumInvariants.TimeLock.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.TimeLock
