import Solidity.Examples.Benchmark.Defi.Escrow
import Solidity.Examples.SumInvariants.RefundEscrow

/-!
# Escrow: the contract's Ether covers all recorded deposits

`Solvent`: `sum(deposits)` is at most the contract's own balance, whatever the rest of the state
(no phase guards it, unlike in `RefundEscrow`). It is an inequality because Ether can arrive
without a deposit: a `selfdestruct` or a block reward pays a contract without running its code.
A withdrawal to the contract itself also leaves a surplus (`Paid.balance`). The port
`Benchmark/Defi/Escrow.lean` is unchanged, the sum is `MapSlot.sum`, and the lemmas about any
contract are those of `SumInvariants/RefundEscrow.lean`. The theorems are about one call each;
no reachability over sequences of calls is defined here.

**When `msg.value` is credited.** On entry, not in the body: `World.enter` adds it to the balance
(`World.enter_ok`), and `deposit` only records it (`deposit_exact`). `deposit_keeps` goes from the
world before the payment to the world after the call; `deposit_solvent_iff` is the exact premise
of the body alone, the balance at its start covering the old deposits and `msg.value`.

**The caller is the contract itself.** `World.enter` credits every sender alike, so
`deposit_keeps` needs no premise on the sender. A self-call moves no Ether, so that credit would
be wrong for one; `World.accepts` excludes it (`accepted_sender`). `selfCall_breaks` runs the body
without the credit: the premise of `deposit_solvent_iff` fails, and so does the invariant.

**Callbacks.** `Prog.run`, which the `_keeps` theorems are about, takes a transfer's callee to
change nothing. In `ExecP J`, with `J.pay` set, it may leave any storage and balance satisfying
`J`. The premise `callee : CalleeKeeps J` of `withdraw_keeps_callback` says that `J` is exactly
`Solvent`. It is used at the transfer in `withdraw` only: `Solvent` is owed when control leaves,
after the entry is cleared and the payment made, and assumed when control returns.
-/

namespace Solidity.Examples.SumInvariants.Escrow
open MappingSum Lifetime Operations Solidity.Examples.Benchmark.Defi.Escrow
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- `deposits`. -/ abbrev deposits : MapSlot Escrow := ⟨"deposits", rfl⟩
/-- `owner`. -/ abbrev owner : SRef Escrow (.prim .uint) := .ofRoot "owner" rfl
variable {Γ : Ctx} {σ : State Escrow Γ}
/-- **The invariant**, of a running state: the balance covers the recorded deposits. -/
def Solvent {Γ : Ctx} (σ : State Escrow Γ) : Prop := deposits.sum σ.storage ≤ σ.selfBalance.val
/-- **The invariant**, between transactions. -/
def WorldSolvent (s : World Escrow) : Prop := deposits.sum s.storage ≤ s.balance.val
/-- `withdraw(payee);`. -/ abbrev withdrawal := sumCall[Escrow]{ withdraw }
/-- Its `payee`. -/ abbrev payee (σ : State Escrow [.oldNet, .old, .val .uint]) : Word :=
  (Simple.local (.there (.there .here))).evalT σ

/-! ## What a committed call did -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
/-- The constructor writes `owner` only. -/
theorem constructor_exact (J) (σ : State Escrow _) :
    AfterC J σ sumCall[Escrow]{ «constructor» } fun t =>
      t.selfBalance = σ.selfBalance ∧ deposits.sum t.storage = deposits.sum σ.storage := by
  apply AfterC.callVoid; intro a ha
  step assignVal; intro r v t hr _ hs; cases hr
  apply AfterC.nil; intro e; apply AfterC.nil
  exact ⟨rfl, deposits.frame (by decide) hs⟩
/-- `deposit` records `msg.value` and leaves the balance alone. -/
theorem deposit_exact (J) (σ : State Escrow _) :
    AfterC J σ sumCall[Escrow]{ deposit } fun t => t.selfBalance = σ.selfBalance ∧
      deposits.sum t.storage = deposits.sum σ.storage + σ.tx.msgValue.val := by
  apply AfterC.callVoid; intro a ha; step requireTrue; intro _
  step mapOp; intro v t hc hs
  apply AfterC.nil; intro e; apply AfterC.nil
  refine ⟨rfl, (deposits.sum_save _ _ _ _ hs).trans ?_⟩
  rw [Accounting.checked hc]
  show deposits.sum σ.storage - ?x + (?x + σ.tx.msgValue.val) = _; omega
/-- What `withdraw(k)` did when control leaves it, to the storage `t` and the balance `b`: the
entry falls by the payment to 0, and so does the balance, which stays when `k` is the contract. -/
structure Paid (σ : State Escrow Γ) (k : Word) (t : Storage Escrow) (b : Word) : Prop where
  funded : readWord σ.storage (deposits.cell k) ≤ σ.selfBalance.val
  entry : readWord t (deposits.cell k) = 0
  sum : deposits.sum t = deposits.sum σ.storage - readWord σ.storage (deposits.cell k)
  balance : b.val = if k = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - readWord σ.storage (deposits.cell k)
/-- `withdraw` with or without callbacks: `J` is owed of the state after the payment. -/
theorem withdraw_steps (J) (σ : State Escrow _)
    (exit : ∀ {Δ} (t : State Escrow Δ), Paid σ (payee σ) t.storage t.selfBalance → J.at t) :
    AfterC J σ withdrawal J.at := by
  apply AfterC.callVoid; intro a ha; cases ha; step requireTrue; intro _
  step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  refine AfterC.transfer (transferPaid fun addr amt hr ha hp => exit _ ?_)
    fun t hj => .nil fun e => .nil hj
  cases hr; cases ha; have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
  exact ⟨hf, read_save hs, (deposits.sum_save _ _ _ _ hs).trans (Int.add_zero _), pay_balance hf⟩

/-! ## The invariant, call by call -/
private abbrev top : StateInv Escrow := ⟨fun _ => True, true⟩
/-- No state variable is transient. -/
theorem storage_enter (s : Storage Escrow) : Storage.resetTransient s = s :=
  Storage.resetTransient_none s rfl
theorem WorldSolvent.ofState : WorldSolvent (World.ofState σ) ↔ Solvent σ := by
  unfold WorldSolvent World.ofState Solvent; rw [storage_enter]
/-- The initial storage records nothing, so any balance covers it. -/
theorem initial_solvent (h : σ.storage = Storage.init Escrow) : Solvent σ := by
  unfold Solvent; rw [h, deposits.initial]; exact PrimTy.uint_nonneg _
/-- **The constructor keeps the invariant.** -/
theorem constructor_keeps : KeepsState Solvent sumCall[Escrow]{ «constructor» } := by
  intro σ o h run; obtain ⟨hb, hs⟩ := (constructor_exact top σ).run o run
  unfold Solvent; rw [hb, hs]; exact h
/-- So a deployment establishes it. -/
theorem constructor_establishes {tx : TTx} {e o} (run : Prog.run
      ((State.deploy Escrow tx).withEnv e) sumCall[Escrow]{ «constructor» } = .ok o) :
    WorldSolvent (World.ofState o.st) :=
  WorldSolvent.ofState.2 (constructor_keeps _ _ (initial_solvent rfl) run)
/-- What keeps `Solvent` keeps it from world to world: a credit only adds Ether. -/
theorem keeps_world {Δ : Ctx} {P : Prog Escrow Γ Δ} (h : KeepsState Solvent P)
    {s t : World Escrow} {tx : TTx} (hs : WorldSolvent s) (run : Transacts s tx P t) :
    WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, h₃, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 (h _ _ ?_ hr)
  show deposits.sum (Storage.resetTransient s.storage) ≤ b.val
  rw [storage_enter]; have := PrimTy.uint_nonneg tx.msgValue; unfold WorldSolvent at hs; omega
/-- **The exact premise of `deposit`**: when the body starts, the balance covers the recorded
deposits and `msg.value`. -/
theorem deposit_solvent_iff {σ : State Escrow _} {o}
    (run : Prog.run σ sumCall[Escrow]{ deposit } = .ok o) :
    Solvent o.st ↔ deposits.sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  obtain ⟨hb, hs⟩ := (deposit_exact top σ).run o run
  unfold Solvent; rw [hb, hs]
/-- **`deposit` keeps the invariant**, from the world before the payment, which `World.enter`
credits, to the world after the call. -/
theorem deposit_keeps {s t : World Escrow} {tx : TTx} (hs : WorldSolvent s)
    (run : Transacts s tx sumCall[Escrow]{ deposit } t) : WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, h₃, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 ((deposit_solvent_iff hr).2 ?_)
  show deposits.sum (Storage.resetTransient s.storage) + tx.msgValue.val ≤ b.val
  rw [storage_enter]; unfold WorldSolvent at hs; omega
theorem Paid.solvent {k b : Word} {t : Storage Escrow} (h : Paid σ k t b) (hs : Solvent σ) :
    deposits.sum t ≤ b.val := by
  have := (bounds σ.storage (deposits.cell k)).1; unfold Solvent at hs
  rw [h.sum, h.balance]; split <;> omega
/-- Every successful `withdraw`: the payee's entry becomes 0, and the balance falls by what it
was, or stays when `payee` is the contract. -/
theorem withdraw_paid {σ : State Escrow _} {o} (run : Prog.run σ withdrawal = .ok o) :
    Paid σ (payee σ) o.st.storage o.st.selfBalance :=
  (withdraw_steps ⟨fun t => Paid σ _ t.storage t.selfBalance, true⟩ σ fun _ h => h).run o run
/-- **Every successful `withdraw` keeps the invariant.** -/
theorem withdraw_keeps : KeepsState Solvent withdrawal :=
  fun _ _ h run => (withdraw_paid run).solvent h
/-- The same from the world before the transaction to the world after it. -/
theorem withdraw_keeps_world {s t : World Escrow} {tx : TTx} (hs : WorldSolvent s)
    (run : Transacts s tx withdrawal t) : WorldSolvent t := keeps_world withdraw_keeps hs run

/-! ## Withdrawals are covered -/
/-- **The balance covers every single deposit.** -/
theorem balance_covers (h : Solvent σ) (k : Word) :
    readWord σ.storage (deposits.cell k) ≤ σ.selfBalance.val := Int.le_trans (deposits.le_sum _ k) h
/-- The callee takes the payment: `State.canPay` but for the funds. -/
def accepts (σ : State Escrow Γ) (k amt : Word) : Bool :=
  match Semantics.lookupBy (sendKey k amt) σ.tx.ext with
  | none | some (.ok _) => true
  | some _ => false
/-- `withdraw` commits exactly when the owner calls, the balance covers the entry and the callee
accepts; otherwise it reverts without data. -/
theorem withdraw_ends (σ : State Escrow _) : let p := deposits.entry σ.storage (payee σ)
    Ends σ (Prog.runC withdrawal) (decide (σ.tx.msgSender.val = readWord σ.storage owner) &&
      (decide (p.val ≤ σ.selfBalance.val) && accepts σ (payee σ) p)) := by
  intro p
  let τ := (σ.withEnv (Δ := [.val .uint]) (payee σ, ())).push (t := .val .uint) p
  obtain ⟨w, hw, e⟩ := evalRoot (σ := σ.withEnv (Δ := [.val .uint]) (payee σ, ()))
    (C := Escrow) (name := "owner") rfl
  obtain ⟨t, ht⟩ := Storage.save_of_find (deposits.find_entry σ.storage (payee σ))
    (.prim ⟨0, rfl⟩)
  have h := evalEq (a := .simple (.env .msgSender rfl)) (ha := rfl) (hq := rfl) rfl hw
  rw [e] at h
  refine Ends.last (Ends.callVoid rfl (Ends.require h
    (Ends.seq (o := ⟨τ, List.prefix_refl _⟩) ?_ (Ends.seq
      (o := ⟨τ.withStorage t, List.prefix_refl _⟩) ?_
      (Ends.last (Ends.transfer (σ := τ.withStorage t) (addr := payee σ) (amt := p) rfl rfl))))))
  · show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  · show (TRes.ofOpt (σ.storage.save (deposits.cell (payee σ)) (.prim ⟨0, rfl⟩)) >>= _) = _
    rw [ht]; rfl
/-- **An owner's `withdraw` does not fail for lack of funds**: under the invariant the body commits
exactly when the owner calls and the callee accepts the payment, and otherwise reverts without
data. This is about `Prog.run`: before the body, `World.enter` can refuse a transaction whose
credit overflows the balance, and `System.run` one with value. -/
theorem withdraw_succeeds_iff {σ : State Escrow _} (h : Solvent σ) :
    ((∃ o, Prog.run σ withdrawal = .ok o) ↔ σ.tx.msgSender.val = readWord σ.storage owner ∧
        accepts σ (payee σ) (deposits.entry σ.storage (payee σ)) = true) ∧
    ((¬ ∃ o, Prog.run σ withdrawal = .ok o) → Prog.run σ withdrawal = .error .revert) := by
  unfold Prog.run; rw [Prog.runR_eq]
  refine ⟨(withdraw_ends σ).iff.1.trans ?_, (withdraw_ends σ).iff.2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, balance_covers h _, c⟩⟩

/-! ## With callbacks -/
/-- **The premise on the callee**: `J` says exactly `Solvent` of the state. `→` is what the callee
guarantees when it returns; `←` makes `Solvent` owed when control leaves. -/
def CalleeKeeps (J : StateInv Escrow) : Prop := ∀ g, J.holds g ↔ Solvent g
/-- `withdraw` keeps the invariant if the callee does (`callee`: used at the transfer, after the
entry is cleared and the payment made). -/
theorem withdraw_keeps_callback {J : StateInv Escrow} (callee : CalleeKeeps J)
    {σ : State Escrow _} (h : Solvent σ) : AfterC J σ withdrawal Solvent :=
  (withdraw_steps J σ fun _ p => (callee _).2 (p.solvent h)).mono fun _ => (callee _).1

/-! ## Controls -/
/-- Owned by `o`, with `5` recorded for `7`. -/
def book (o : Word) : Storage Escrow :=
  let s := ((Storage.init Escrow).save (deposits.cell ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)).getD (.init _)
  (s.save owner (.prim o)).getD s
theorem book_sum (o : Word) : deposits.sum (book o) = 5 := by
  obtain ⟨t, ht⟩ := Storage.save_of_find
    (deposits.find_entry (Storage.init Escrow) ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)
  have h₀ := deposits.le_sum (Storage.init Escrow) ⟨7, rfl⟩
  have h₁ := (bounds (Storage.init Escrow) (deposits.cell ⟨7, rfl⟩)).1
  have h := deposits.sum_save _ _ _ _ ht; rw [deposits.initial] at h h₀
  have h₅ : deposits.sum t = 5 := by refine h.trans ?_; show 0 - _ + (5 : Int) = 5; omega
  unfold book; rw [ht]; dsimp only [Option.getD_some]
  cases e : t.save owner (.prim o) with
  | none => exact h₅
  | some u => exact (deposits.frame (by decide) e).trans h₅
/-- `1` calls `withdraw(7)` on its escrow at `9`, which holds `balance`. -/
def withdrawing (balance : Word) : State Escrow [.oldNet, .old, .val .uint] :=
  { storage := book ⟨1, rfl⟩, H := [], heap := Heap.empty, env := ([], book ⟨1, rfl⟩, ⟨7, rfl⟩, ()),
    selfBalance := balance, tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩ } }
theorem book_reads : readWord (book ⟨1, rfl⟩) owner = 1 ∧
    readWord (book ⟨1, rfl⟩) (deposits.cell ⟨7, rfl⟩) = 5 := by decide +kernel
/-- **The invariant is needed**: `5` is recorded, the contract holds `3`, and the owner's withdrawal
to a callee that accepts it reverts. -/
theorem withdraw_unpaid : let σ := withdrawing ⟨3, rfl⟩
    σ.tx.msgSender.val = readWord σ.storage owner ∧
    readWord σ.storage (deposits.cell (payee σ)) = 5 ∧ σ.selfBalance.val = 3 ∧
    accepts σ (payee σ) (deposits.entry σ.storage (payee σ)) = true ∧
    ¬ Solvent σ ∧ Prog.run σ withdrawal = .error .revert := by
  refine ⟨book_reads.1.symm, book_reads.2, rfl, rfl, fun h => ?_, ?_⟩
  · exact absurd (book_reads.2 ▸ balance_covers h _ : (5 : Int) ≤ 3) (by decide)
  · unfold Prog.run; rw [Prog.runR_eq]; refine (withdraw_ends _).iff.2 fun ⟨o, hr⟩ => ?_
    have run : Prog.run _ withdrawal = .ok o := by unfold Prog.run; rw [Prog.runR_eq]; exact hr
    exact absurd (book_reads.2 ▸ (withdraw_paid run).funded : (5 : Int) ≤ 3) (by decide)
/-- With `5` held, the invariant holds and the same withdrawal commits. -/
theorem withdraw_commits : Solvent (withdrawing ⟨5, rfl⟩) ∧
    ∃ o, Prog.run (withdrawing ⟨5, rfl⟩) withdrawal = .ok o :=
  have h : Solvent (withdrawing ⟨5, rfl⟩) := Int.le_of_eq (book_sum _)
  ⟨h, (withdraw_succeeds_iff h).1.2 ⟨book_reads.1.symm, rfl⟩⟩
/-- An escrow at `9` that owns itself calls its own `deposit(7)` with all it holds, `5`, and gets
no credit. -/
def selfCall : State Escrow [.old, .val .uint] :=
  { storage := book ⟨9, rfl⟩, H := [], heap := Heap.empty, env := (book ⟨9, rfl⟩, ⟨7, rfl⟩, ()),
    selfBalance := ⟨5, rfl⟩,
    tx := { msgSender := ⟨9, rfl⟩, selfAddress := ⟨9, rfl⟩, msgValue := ⟨5, rfl⟩ } }
/-- Uncredited, `deposit` breaks the invariant. -/ theorem selfCall_breaks : Solvent selfCall ∧
    ∃ o, Prog.run selfCall sumCall[Escrow]{ deposit } = .ok o ∧ ¬ Solvent o.st := by
  have ok : (Prog.run selfCall sumCall[Escrow]{ deposit }).isOk = true := by decide +kernel
  refine ⟨Int.le_of_eq (book_sum _), ?_⟩
  cases hr : Prog.run selfCall sumCall[Escrow]{ deposit } with
  | error => rw [hr] at ok; cases ok
  | ok o =>
    refine ⟨o, rfl, fun h => ?_⟩
    have : deposits.sum (book ⟨9, rfl⟩) + 5 ≤ 5 := (deposit_solvent_iff hr).1 h
    rw [book_sum] at this; exact absurd this (by decide)
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @initial_solvent; have := @constructor_keeps; have := @constructor_establishes
  have := @deposit_solvent_iff; have := @deposit_keeps; have := @withdraw_paid
  have := @withdraw_keeps; have := @withdraw_keeps_world
  have := @balance_covers; have := @withdraw_succeeds_iff
  have := @withdraw_keeps_callback; have := withdraw_unpaid; have := withdraw_commits
  have := selfCall_breaks; trivial
/-- info: 'Solidity.Examples.SumInvariants.Escrow.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.Escrow
