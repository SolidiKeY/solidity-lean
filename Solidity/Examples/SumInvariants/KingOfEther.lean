import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.SumInvariants.Vault
import Solidity.Examples.Benchmark.SolkeyGames.KingOfEther

/-!
# KingOfEther: the contract's Ether covers all credits and the current stake

`Solvent`: `sum(balances) + balance`, what the contract owes, is at most its own Ether
(`State.selfBalance`; `balance` is the state variable, the current king's stake). It is an
inequality, not an equality, because Ether can arrive without a claim (a `selfdestruct` or a block
reward pays the contract without running its code). The port
`Benchmark/SolkeyGames/KingOfEther.lean` is unchanged and the sum is `MapSlot.sum`. The theorems
are about one call each; no reachability over sequences of calls is defined here.

**When `msg.value` is credited.** On entry, not in the body: `World.enter` adds it to the contract's
Ether (`World.enter_ok`). The body only records it: the old stake moves into the old king's credit
and `msg.value` is the new stake, so what is owed grows by exactly `msg.value` (`claim_exact`).
`claimThrone_keeps` goes from the world before the payment to the world after the call.

**The caller is the contract itself.** `World.enter` credits every sender alike, so
`claimThrone_keeps` needs no premise on the sender; `World.accepts` excludes this one
(`accepted_sender`). A payment to oneself moves no Ether, so a body entered by a self-call would
run without the credit: `claimThrone_solvent_iff` is the exact premise of any run that commits,
however it is entered, and `selfClaim_breaks` is a self-call that breaks the invariant.
`withdraw` needs no such premise: paying itself, the contract clears the credit and keeps its Ether
(`withdraw_self`).

**Callbacks.** `withdraw` pays by a low-level call. `Prog.run`, which the `_keeps` theorems are
about, takes its callee to change nothing. In `ExecP J` the callee may leave any storage and
balance satisfying `J`. The premise `callee` of `withdraw_keeps_callback` says that `J` is exactly
`Solvent`. It is used at the payment only: `Solvent` is owed when control leaves, the credit cleared
and the payment made, and is assumed when control returns. If the callee guarantees nothing, a
`withdraw` can end insolvent (`callee_needed`).
-/

namespace Solidity.MappingSum
open PaymentConditions
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ}

/-! ## Any contract -/
/-- What a `uint` state variable holds, as a word. -/
def rootEntry (s : Storage C) (p : SRef C (.prim .uint)) : Word :=
  ⟨readWord s p, decide_eq_true (bounds s p)⟩
/-- A read of a `uint` state variable gives its word. -/
theorem evalRootEntry {name : Name} (hp : C.rootType name = some (.prim .uint)) :
    (Val.read (Loc.root name hp) : Val C Γ .uint).evalT σ =
      .ok (rootEntry σ.storage (.ofRoot name hp)) := by
  obtain ⟨v, hv, e⟩ := evalRoot (σ := σ) hp
  rw [hv]; exact congrArg Except.ok (Subtype.ext e)
/-- `!=` on two `uint` operands that evaluate. -/
theorem evalNe {a b : Val C Γ .uint} {x y : Word} {ha hq} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (.binop .neB ha hq a b : Val C Γ .bool).evalT σ = .ok (!decide (x.val = y.val) : Bool) := by
  show (a.evalT σ >>= _) = _; rw [hx]
  show (b.evalT σ >>= _) = _; rw [hy]; rfl
/-- A low-level value call: if it is funded and accepted, `J` is owed after the payment and is all
that is known when control returns; it may also fail, and then nothing is paid. -/
theorem AfterC.valueCall {J : StateInv C} {pv : Idx Γ (.val .bool)} {r a : Simple C Γ .uint}
    {P : Prog C Γ Δ} {Q : State C Δ → Prop}
    (fails : AfterC J (σ.setLocal pv (false : Bool)) P Q)
    (pays : σ.canPay (r.evalT σ) (a.evalT σ) = true → J.at (σ.pay (r.evalT σ) (a.evalT σ).1) ∧
      ∀ t : State C Γ, J.at t → AfterC J (t.setLocal pv (true : Bool)) P Q) :
    AfterC J σ (.cons (.send pv (.simple r) (.simple a) true) P) Q := by
  apply AfterC.cons; intro o he
  have := (send_callback_iff J true (Bool.or_true _) σ pv r a (AfterC J · P Q)).2
    ⟨fails, fun h => ⟨(pays h).1, fun _ _ _ hj => (pays h).2 _ hj⟩⟩ o he
  cases o <;> first | exact this | trivial
/-- A call without results, reached: the dual of `AfterC.callVoid`. -/
theorem Reaches.callVoid {J : StateInv C} {Q : State C Δ → Prop} {ps Γf : Ctx} {f : Name}
    {args : Args C Γ ps} {a : TEnv C σ.H ps} {body : Prog C ([] ++ ps) Γf} {P : Prog C Γ Δ}
    (ha : args.evalT σ = .ok a) (h : Reaches J (σ.withEnv a) body fun t =>
      ∀ e, Reaches J (t.withEnv e) P Q) :
    Reaches J σ (.cons (.call f args (.rets .nil) body) P) Q := by
  obtain ⟨_, hb, hq⟩ := h
  exact Reaches.cons (ExecS.callBody (f := f) (ret := .rets .nil) ha hb) (hq _)
end Solidity.MappingSum

namespace Solidity.Examples.SumInvariants.KingOfEther
open MappingSum Lifetime Operations PaymentConditions
open Solidity.Examples.Benchmark.SolkeyGames.KingOfEther (KingOfEther)
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
/-- `balances`, the credits. -/ abbrev credits : MapSlot KingOfEther := ⟨"balances", rfl⟩
/-- `balance`, the current stake. -/
abbrev stake : SRef KingOfEther (.prim .uint) := .ofRoot "balance" rfl
/-- `king`. -/ abbrev king : SRef KingOfEther (.prim .uint) := .ofRoot "king" rfl
/-- What the contract owes: all credits and the current stake. -/
def owed (s : Storage KingOfEther) : Int := credits.sum s + readWord s stake
variable {Γ : Ctx} {σ : State KingOfEther Γ}
/-- **The invariant**, of a running state: the contract's own Ether covers what it owes. -/
def Solvent {Γ : Ctx} (σ : State KingOfEther Γ) : Prop := owed σ.storage ≤ σ.selfBalance.val
/-- **The invariant**, between transactions. -/
def WorldSolvent (s : World KingOfEther) : Prop := owed s.storage ≤ s.balance.val
/-- `claimThrone();`. -/ abbrev claim := sumCall[KingOfEther]{ claimThrone }
/-- `withdraw();`. -/ abbrev withdrawal := sumCall[KingOfEther]{ withdraw }

/-! ## What a committed call did -/
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
/-- What `claimThrone` did, from `σ` to the storage `t` and the balance `b`. -/
structure Claimed (σ : State KingOfEther Γ) (t : Storage KingOfEther) (b : Word) : Prop where
  /-- The old stake moves into the old king's credit. -/
  credit : readWord t (credits.cell (rootEntry σ.storage king)) =
    readWord σ.storage (credits.cell (rootEntry σ.storage king)) + readWord σ.storage stake
  sum : credits.sum t = credits.sum σ.storage + readWord σ.storage stake
  /-- The new stake is `msg.value`. -/
  stake : readWord t stake = σ.tx.msgValue.val
  king : readWord t king = σ.tx.msgSender.val
  /-- The body does not touch the contract's Ether. -/
  balance : b = σ.selfBalance
theorem claim_exact (J) (σ : State KingOfEther _) :
    AfterC J σ claim fun t => Claimed σ t.storage t.selfBalance := by
  apply AfterC.callVoid; intro a ha
  step requireTrue; intro _
  step declVal; intro b hb; rw [evalRootEntry] at hb; cases hb
  step declVal; intro k hk; rw [evalRootEntry] at hk; cases hk
  step mapOp; intro v t hc hs
  step assignVal; intro r w u hr hw hu; cases hr; cases hw
  step assignVal; intro r w x hr hw hx; cases hr; cases hw
  apply AfterC.nil; intro e; apply AfterC.nil
  have hv := Accounting.checked (x := readWord σ.storage (credits.cell (rootEntry σ.storage king)) +
    readWord σ.storage stake) hc
  refine ⟨?_, ?_, ?_, read_save hx, rfl⟩
  · exact (Vault.read_off (show "king" ≠ "balances" by decide) hx).trans
      ((Vault.read_off (show "balance" ≠ "balances" by decide) hu).trans ((read_save hs).trans hv))
  · refine (credits.frame (by decide) hx).trans ((credits.frame (by decide) hu).trans
      ((credits.sum_save _ _ _ _ hs).trans ?_))
    rw [hv]
    show credits.sum σ.storage - ?x + (?x + readWord σ.storage stake) = _; omega
  · exact (Vault.read_off (by decide) hx).trans (read_save hu)
/-- What `withdraw` by `k` did when control leaves it, to the storage `t` and the balance `b`: the
credit is cleared, and the balance falls by it, or stays when `k` is the contract. -/
structure Paid (σ : State KingOfEther Γ) (k : Word) (t : Storage KingOfEther) (b : Word) :
    Prop where
  funded : readWord σ.storage (credits.cell k) ≤ σ.selfBalance.val
  credit : readWord t (credits.cell k) = 0
  sum : credits.sum t = credits.sum σ.storage - readWord σ.storage (credits.cell k)
  stake : readWord t stake = readWord σ.storage stake
  balance : b.val = if k = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - readWord σ.storage (credits.cell k)
/-- `withdraw` in both readings: `J` is owed of the state after the payment. -/
theorem withdraw_steps (J) (σ : State KingOfEther _)
    (exit : ∀ {Δ} (t : State KingOfEther Δ),
      Paid σ σ.tx.msgSender t.storage t.selfBalance → J.at t) :
    AfterC J σ withdrawal J.at := by
  apply AfterC.callVoid; intro a ha
  step requireTrue; intro _
  step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  step decl; intro _
  apply AfterC.valueCall
  · step requireTrue; intro h; cases h
  · refine fun hp => ⟨exit _ ?_, fun t hj => ?_⟩
    · have hf := ((canPay_iff _ _ _).1 hp).1
      exact ⟨hf, read_save hs, (credits.sum_save _ _ _ _ hs).trans (Int.add_zero _),
        Vault.read_off (show "balances" ≠ "balance" by decide) hs, pay_balance hf⟩
    · step requireTrue; intro _; exact .nil fun _ => .nil hj

/-! ## The invariant, call by call -/
private abbrev top : StateInv KingOfEther := ⟨fun _ => True, true⟩
/-- **The initial storage is solvent**, whatever Ether the contract has. -/
theorem initial (h : σ.storage = Storage.init KingOfEther) : Solvent σ := by
  unfold Solvent owed; rw [h, credits.initial, Vault.initial_read _ rfl]
  exact PrimTy.uint_nonneg _
theorem WorldSolvent.ofState : WorldSolvent (World.ofState σ) ↔ Solvent σ := by
  unfold WorldSolvent World.ofState Solvent; rw [Storage.resetTransient_none _ rfl]
/-- **The exact premise of `claimThrone`**: when the body starts, the contract's Ether covers what
it owes and `msg.value`. -/
theorem claimThrone_solvent_iff {σ : State KingOfEther _} {o} (run : Prog.run σ claim = .ok o) :
    Solvent o.st ↔ owed σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  have h := (claim_exact top σ).run o run
  unfold Solvent owed; rw [h.sum, h.stake, h.balance]
/-- **`claimThrone` keeps the invariant**, from the world before the payment, which `World.enter`
credits, to the world after the call. -/
theorem claimThrone_keeps {s t : World KingOfEther} {tx : TTx} (hs : WorldSolvent s)
    (run : Transacts s tx claim t) : WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, hb, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 ((claimThrone_solvent_iff hr).2 ?_)
  show owed (Storage.resetTransient s.storage) + tx.msgValue.val ≤ b.val
  rw [Storage.resetTransient_none _ rfl]; unfold WorldSolvent at hs; omega
theorem Paid.solvent {k b : Word} {t : Storage KingOfEther} (h : Paid σ k t b) (hs : Solvent σ) :
    owed t ≤ b.val := by
  unfold Solvent owed at *; have := (bounds σ.storage (credits.cell k)).1
  rw [h.sum, h.stake, h.balance]; split <;> omega
/-- What every successful `withdraw` did. -/
theorem withdraw_paid {σ : State KingOfEther _} {o} (run : Prog.run σ withdrawal = .ok o) :
    Paid σ σ.tx.msgSender o.st.storage o.st.selfBalance :=
  (withdraw_steps ⟨fun t => Paid σ σ.tx.msgSender t.storage t.selfBalance, true⟩ σ
    fun _ h => h).run o run
/-- **Every successful `withdraw` keeps the invariant**, whoever calls and whatever the credit. -/
theorem withdraw_keeps : KeepsState Solvent withdrawal :=
  fun _ _ h run => (withdraw_paid run).solvent h
/-- `withdraw` from world to world: a credit on entry only adds Ether. -/
theorem withdraw_keeps_world {s t : World KingOfEther} {tx : TTx} (hs : WorldSolvent s)
    (run : Transacts s tx withdrawal t) : WorldSolvent t := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := run; obtain ⟨b, hb, rfl⟩ := World.enter_ok he
  refine WorldSolvent.ofState.2 (withdraw_keeps _ _ ?_ hr)
  show owed (Storage.resetTransient s.storage) ≤ b.val
  have := PrimTy.uint_nonneg tx.msgValue
  rw [Storage.resetTransient_none _ rfl]; unfold WorldSolvent at hs; omega
/-- A zero credit: nothing owed changes, and no Ether moves. -/
theorem withdraw_zero {σ : State KingOfEther _} {o} (run : Prog.run σ withdrawal = .ok o)
    (zero : readWord σ.storage (credits.cell σ.tx.msgSender) = 0) :
    owed o.st.storage = owed σ.storage ∧ o.st.selfBalance = σ.selfBalance := by
  have h := withdraw_paid run
  refine ⟨by unfold owed; rw [h.sum, h.stake, zero, Int.sub_zero], Subtype.ext ?_⟩
  rw [h.balance, zero, Int.sub_zero, ite_self]
/-- The contract pays itself: its credit is no longer owed, and its Ether stays. -/
theorem withdraw_self {σ : State KingOfEther _} {o} (run : Prog.run σ withdrawal = .ok o)
    (self : σ.tx.msgSender = σ.tx.selfAddress) :
    owed o.st.storage = owed σ.storage - readWord σ.storage (credits.cell σ.tx.msgSender) ∧
      o.st.selfBalance = σ.selfBalance := by
  have h := withdraw_paid run
  refine ⟨by unfold owed; rw [h.sum, h.stake]; omega, Subtype.ext ?_⟩
  rw [h.balance, if_pos self]

/-! ## Credits are covered -/
/-- **The contract's Ether covers every single credit.** -/
theorem funds_cover (h : Solvent σ) (k : Word) :
    readWord σ.storage (credits.cell k) ≤ σ.selfBalance.val := by
  have := credits.le_sum σ.storage k; have := (bounds σ.storage stake).1
  unfold Solvent owed at h; omega
/-- `withdraw` commits exactly when the caller is not the king and the payment of the credit is
funded and accepted; otherwise it reverts without data. -/
theorem withdraw_ends (σ : State KingOfEther _) : Ends σ (Prog.runC withdrawal)
    (!decide (σ.tx.msgSender.val = readWord σ.storage king) &&
      σ.canPay σ.tx.msgSender (credits.entry σ.storage σ.tx.msgSender)) := by
  let p := credits.entry σ.storage σ.tx.msgSender
  let τ := (σ.withEnv (Δ := []) ()).push (t := .val .uint) p
  obtain ⟨t, ht⟩ := Storage.save_of_find (credits.find_entry σ.storage σ.tx.msgSender)
    (.prim ⟨0, rfl⟩)
  let υ := (τ.withStorage t).push (t := .val .bool) false
  refine Ends.last (Ends.callVoid rfl (Ends.require (evalNe rfl (evalRootEntry _))
    (Ends.seq (o := ⟨τ, List.prefix_refl _⟩) ?_
    (Ends.seq (o := ⟨τ.withStorage t, List.prefix_refl _⟩) ?_
      (Ends.seq (o := ⟨υ, List.prefix_refl _⟩) rfl
        (Ends.seq (o := sendT υ .here σ.tx.msgSender p) rfl ?_))))))
  · show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  · show (TRes.ofOpt (σ.storage.save (credits.cell σ.tx.msgSender) (.prim ⟨0, rfl⟩)) >>= _) = _
    rw [ht]; rfl
  · have := Ends.require (σ := (sendT υ .here σ.tx.msgSender p).st)
      (v := .simple (.local .here)) (next := TRun.nil) (c := true) rfl rfl
    rwa [Bool.and_true] at this
/-- **`withdraw` does not fail for lack of funds**: under the invariant it commits exactly when the
caller is not the king and the callee accepts the payment, and otherwise reverts without data. This
is about the body in `Prog.run`; with callbacks, the callee may refuse on its own account. -/
theorem withdraw_succeeds_iff {σ : State KingOfEther _} (h : Solvent σ) :
    ((∃ o, Prog.run σ withdrawal = .ok o) ↔ σ.tx.msgSender.val ≠ readWord σ.storage king ∧
      RecipientAccepts σ σ.tx.msgSender (credits.entry σ.storage σ.tx.msgSender)) ∧
    ((¬ ∃ o, Prog.run σ withdrawal = .ok o) → Prog.run σ withdrawal = .error .revert) := by
  unfold Prog.run; rw [Prog.runR_eq]
  refine ⟨(withdraw_ends σ).iff.1.trans ?_, (withdraw_ends σ).iff.2⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, canPay_iff]
  exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, funds_cover h _, b⟩⟩

/-! ## With callbacks -/
/-- `withdraw` keeps the invariant if the callee does. `callee` is used at the payment, after the
credit is cleared: `←` makes `Solvent` owed when control leaves, `→` is what the callee guarantees
when it returns. -/
theorem withdraw_keeps_callback {J : StateInv KingOfEther} (callee : ∀ g, J.holds g ↔ Solvent g)
    {σ : State KingOfEther _} (h : Solvent σ) : AfterC J σ withdrawal Solvent :=
  (withdraw_steps J σ fun _ p => (callee _).2 (p.solvent h)).mono fun _ => (callee _).1

/-! ## Controls -/
/-- `5` is recorded for `7`; the king is `0` and the stake `0`. -/
def book : Storage KingOfEther :=
  ((Storage.init KingOfEther).save (credits.cell ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)).getD (Storage.init _)
theorem book_reads : readWord book king = 0 ∧ readWord book stake = 0 ∧
    readWord book (credits.cell ⟨7, rfl⟩) = 5 ∧ readWord book (credits.cell ⟨8, rfl⟩) = 0 := by
  decide +kernel
theorem book_owed : owed book = 5 := by
  obtain ⟨t, ht⟩ := Storage.save_of_find
    (credits.find_entry (Storage.init KingOfEther) ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)
  have e : book = t := by unfold book; rw [ht]; rfl
  have h := credits.sum_save _ _ _ _ ht
  rw [credits.initial, Vault.initial_read _ rfl] at h
  unfold owed; rw [book_reads.2.1, e, h]; rfl
/-- `sender` calls the contract at `self`, which has `funds`, with `value`; the body starts. -/
def calling (sender self funds value : Word) : State KingOfEther [.oldNet, .old] :=
  { storage := book, H := [], heap := Heap.empty, env := ([], book, ()), selfBalance := funds,
    tx := { msgSender := sender, selfAddress := self, msgValue := value } }
theorem calling_solvent (sender self value : Word) :
    Solvent (calling sender self ⟨5, rfl⟩ value) := Int.le_of_eq book_owed
/-- **The invariant is needed**: `5` is recorded for `7`, the contract has `3`, and the withdrawal
by `7`, who accepts it, reverts. -/
theorem withdraw_unpaid : let σ := calling ⟨7, rfl⟩ ⟨9, rfl⟩ ⟨3, rfl⟩ ⟨0, rfl⟩
    readWord σ.storage (credits.cell σ.tx.msgSender) = 5 ∧ σ.selfBalance.val = 3 ∧
    RecipientAccepts σ σ.tx.msgSender (credits.entry σ.storage σ.tx.msgSender) ∧
    ¬ Solvent σ ∧ Prog.run σ withdrawal = .error .revert := by
  refine ⟨book_reads.2.2.1, rfl, rfl, fun h => ?_, ?_⟩
  · exact absurd (book_owed ▸ h : (5 : Int) ≤ 3) (by decide)
  · unfold Prog.run; rw [Prog.runR_eq]; refine (withdraw_ends _).iff.2 fun h => ?_
    have := (withdraw_ends _).iff.1.1 h
    simp only [Bool.and_eq_true, canPay_iff] at this
    exact absurd (book_reads.2.2.1 ▸ this.2.1 : (5 : Int) ≤ 3) (by decide)
/-- With `5`, `withdraw` commits: for `7`, for `8` with a zero credit, and for `7` when `7` is the
contract itself. -/
theorem withdraw_commits :
    (∃ o, Prog.run (calling ⟨7, rfl⟩ ⟨9, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩) withdrawal = .ok o) ∧
    (∃ o, Prog.run (calling ⟨8, rfl⟩ ⟨9, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩) withdrawal = .ok o) ∧
    (∃ o, Prog.run (calling ⟨7, rfl⟩ ⟨7, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩) withdrawal = .ok o) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine (withdraw_succeeds_iff (calling_solvent _ _ _)).1.2 ⟨?_, rfl⟩ <;>
    exact fun h => absurd (h.trans book_reads.1) (by decide)
theorem drained {t : State KingOfEther Γ} (h : owed t.storage = 5 ∧ t.selfBalance.val = 0) :
    ¬ Solvent t := by unfold Solvent; omega
/-- **The premise on the callee is needed**: `7` withdraws from a solvent state, and a callee that
guarantees nothing brings the credit back and leaves no Ether. -/
theorem callee_needed : let σ := calling ⟨7, rfl⟩ ⟨9, rfl⟩ ⟨5, rfl⟩ ⟨0, rfl⟩
    Solvent σ ∧ Reaches ⟨fun _ => True, true⟩ σ withdrawal fun t => ¬ Solvent t := by
  intro σ; refine ⟨calling_solvent _ _ _, ?_⟩
  refine .callVoid rfl ?_
  iterate 4
    refine .after (R := fun _ => True) rfl (fun _ _ => trivial) (by decide +kernel) fun _ => ?_
  refine .cons (.sendResume (st := book) (nt := []) (sb := ⟨0, rfl⟩) rfl
    ((PaymentWitness.transfer_run ..).trans (if_pos (by decide +kernel))) trivial trivial) ?_
  refine .after (R := fun t => owed t.storage = 5 ∧ t.selfBalance.val = 0) rfl
    (MappingSum.require ⟨book_owed, rfl⟩) rfl fun h => .nil fun _ => .nil (drained h)
/-- The contract at `9` claims its own throne with all it has, `5`, and gets no credit: the
invariant breaks. -/
theorem selfClaim_breaks : let σ := calling ⟨9, rfl⟩ ⟨9, rfl⟩ ⟨5, rfl⟩ ⟨5, rfl⟩
    Solvent σ ∧ ∃ o, Prog.run σ claim = .ok o ∧ ¬ Solvent o.st := by
  intro σ
  have ok : (Prog.run σ claim).isOk = true := by decide +kernel
  refine ⟨calling_solvent _ _ _, ?_⟩
  cases hr : Prog.run σ claim with
  | error => rw [hr] at ok; cases ok
  | ok o =>
    refine ⟨o, rfl, fun h => ?_⟩
    have : owed book + 5 ≤ 5 := (claimThrone_solvent_iff hr).1 h
    rw [book_owed] at this; exact absurd this (by decide)
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @initial; have := @claim_exact; have := @claimThrone_solvent_iff
  have := @claimThrone_keeps; have := @withdraw_paid; have := @withdraw_keeps
  have := @withdraw_keeps_world; have := @withdraw_zero; have := @withdraw_self
  have := @funds_cover; have := @withdraw_succeeds_iff; have := @withdraw_keeps_callback
  have := withdraw_unpaid; have := withdraw_commits; have := callee_needed
  have := selfClaim_breaks; trivial
/-- info: 'Solidity.Examples.SumInvariants.KingOfEther.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.KingOfEther
