import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.Patterns.Mutex
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the mutex-guarded Ether store

`deposit` and `withdraw` of `Benchmark/Patterns/Mutex.lean`, unchanged, by `TotalSpec`: where
`requires` holds the body returns with `ensures` and the frame, otherwise it reverts.

**When the value call fails.** `payable(msg.sender).call{value: bal}("")` never halts: it sets
`sent` to `State.canPay`, which is false exactly when `bal` exceeds the contract's funds or the
call environment records a refusal by the recipient (`callReturns_iff`; no record means
acceptance). `require(sent)` then reverts. No term reads the recipient's answer, so the condition
is written as the source's own call (`callReturns`).

**How `withdraw` is proved.** The calculus owes both outcomes of a value call, so it cannot show
that `withdraw` returns. It proves what holds after a return (`withdraw_state`, `withdraw_ledger`,
`withdraw_frame`); that `withdraw` returns exactly where `requires` holds, and reverts elsewhere,
is proved on the run (`withdraw_ends`).

**Outside these theorems.** The model books the payment and runs no recipient code in this call,
so real re-entry is not covered: `withdraw_locked` and `second_withdraw` speak of a call made
while the lock is set and of a call made after the first one ended. The specifications are of the
function bodies; the credit of `msg.value` to the contract on entry to `deposit` precedes its
body and is not part of them. The debit of the contract's own funds by `withdraw` is not stated
either: there is no `\old` of the funds. Nor do they say that other ledger entries are kept.
-/

namespace Solidity.Examples.TotalSpecs.Mutex

open scoped Scoped
open Solidity.Examples.Benchmark.Patterns.Mutex
local instance : InContract := ⟨EtherStore⟩

def depositCall : Fml EtherStore [] := dl!{ [ deposit(); ] true }
def withdrawCall : Fml EtherStore [] := dl!{ [ withdraw(); ] true }

/-! ## `deposit` -/

/-- `balances[msg.sender] + msg.value <= type(uint).max` (`depositRequires_iff`), written without
a sum that could overflow. -/
abbrev depositRequires : Fml EtherStore [] :=
  cdlIn![]{ msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - balances[msg.sender] }

/-- `requires` that the credited balance is a `uint`;
`ensures balances[msg.sender] == \old(balances[msg.sender]) + msg.value;` the lock and every other
balance are kept. A revert otherwise. -/
theorem deposit_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 depositCall)
      depositRequires
      cdlIn![old, oldNet]{
        find(storage, balances[msg.sender]) = find(old, balances[msg.sender]) + msg.value }
      cdlIn![old, oldNet]{
        find(storage, locked) = find(old, locked) ∧
          (∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k]))) } := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := Γ)) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## Reads and writes of the two state variables -/

/-- `locked`. -/
abbrev lock : SRef EtherStore (.prim .bool) := .ofRoot "locked" rfl
/-- `balances[k]`. -/
abbrev cell (k : PrimTy.uint.Denote) : SRef EtherStore (.prim .uint) :=
  (SRef.ofRoot "balances" rfl).append (.key k .nil)
/-- `locked` as the program names it. -/
abbrev lockLoc {Γ : Ctx} : Loc EtherStore Γ (.prim .bool) := .root "locked" rfl
/-- `balances[msg.sender]` as the program names it. -/
abbrev cellLoc {Γ : Ctx} : Loc EtherStore Γ (.prim .uint) :=
  .index .map (.loc (.root "balances" rfl)) (.simple (.env .msgSender rfl))

/-- Both state variables have a value in every state. -/
theorem reads (σ : State EtherStore []) : ∃ l b, σ.storage.find lock = some (.prim l) ∧
    σ.storage.find (cell σ.tx.msgSender) = some (.prim b) := by
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total σ.storage lock rfl)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total σ.storage
    (cell σ.tx.msgSender) (CloseS.total_ofRoot_append _ _ _ rfl))
  cases l; cases b; exact ⟨_, _, hl, hb⟩

/-- A read returns the value found. -/
theorem read_run {Γ : Ctx} {σ : State EtherStore Γ} {p : PrimTy}
    {l : Loc EtherStore Γ (.prim p)} {r : SRef EtherStore (.prim p)} {v : p.Denote} (hl : l.resolveT σ = .ok r)
    (h : σ.storage.find r = some (.prim v)) : Val.evalT σ (.read l) = .ok v := by
  simp only [Val.evalT, hl, bind, Except.bind, h, TRes.ofOpt]; rfl

/-- An assignment whose save succeeds returns the saved storage. -/
theorem write_run {Γ : Ctx} (σ : State EtherStore Γ) {p : PrimTy}
    {l : Loc EtherStore Γ (.prim p)} {r : SRef EtherStore (.prim p)} (e : Simple EtherStore Γ p)
    (hl : l.resolveT σ = .ok r)
    (ht : σ.storage.save r (.prim (e.evalT σ)) ≠ none) :
    ∃ t, σ.storage.save r (.prim (e.evalT σ)) = some t ∧
      Stmt.runSt σ (.assign l (.val (.simple e))) = .ok (σ.withStorage t) := by
  obtain ⟨t, h⟩ := Option.ne_none_iff_exists'.1 ht
  refine ⟨t, h, ?_⟩
  show Except.map _ (TRun.assign l _ σ) = _
  have hw : σ.storage.write r (.prim (e.evalT σ)) = some t := h
  simp only [TRun.assign, Src.valueT, Val.evalT, hl, bind, Except.bind, pure, Except.pure, hw,
    TRes.ofOpt]; rfl

/-- `balances[msg.sender]` resolves, without a bounds check. -/
theorem cell_resolves {Γ : Ctx} (σ : State EtherStore Γ) :
    cellLoc.resolveT σ = .ok (cell σ.tx.msgSender) := by
  simp only [Loc.resolveT, SPath.resolveT, Val.evalT, bind, Except.bind, pure, Except.pure]
  rw [CloseS.checkIndex_map_root, SRef.index, Path.index_map]; rfl

/-- `deposit`'s `requires` is exactly that the caller's balance plus `msg.value` is a `uint`. -/
theorem depositRequires_iff {σ : State EtherStore []} {b : PrimTy.uint.Denote}
    (hb : σ.storage.find (cell σ.tx.msgSender) = some (.prim b)) :
    holds σ depositRequires ↔ b.1 + σ.tx.msgValue.1 < 2 ^ 256 := by
  have hr := of_decide_eq_true b.2
  have hv := of_decide_eq_true σ.tx.msgValue.2
  have hs : 0 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b.1 ∧
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - b.1 < Semantics.uintBound := by
    unfold Semantics.uintBound; omega
  refine (holds_eq_of_eval (p := .bool) (y := (true : Bool))
    (x := (decide (σ.tx.msgValue.1 ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b.1) : Bool)) ?_ rfl).trans
    (decide_eq_true_iff.trans (by omega))
  simp only [close_rw_s]
  rw [hb, Option.bind_some, Option.bind_some, show (SVal.prim (p := .uint) b).view = b from rfl]
  exact (congrArg (Option.bind · _) (if_pos hs)).trans
    (congrArg (fun n : Int => some (decide (σ.tx.msgValue.1 ≤ n))) (CloseS.uintOf_val hs))

/-! ## What `withdraw` requires -/

/-- The value call of `withdraw`, made now, succeeds. -/
abbrev callReturns : Fml EtherStore [] :=
  cdlIn![]{ ⟨ uint256 bal = balances[msg.sender];
              (bool sent,) = payable(msg.sender).call{value: bal}(""); ⟩ sent == true }

/-- `requires` of `withdraw`: not locked, a positive balance, and the value call succeeds. -/
abbrev withdrawRequires : Fml EtherStore [] :=
  cdlIn![]{ locked == false ∧ balances[msg.sender] > 0 ∧ ‹callReturns› }

theorem positive_iff {σ : State EtherStore []} {b : PrimTy.uint.Denote}
    (hb : σ.storage.find (cell σ.tx.msgSender) = some (.prim b)) :
    holds σ cdlIn![]{ balances[msg.sender] > 0 } ↔ 0 < b.1 := by
  refine (holds_eq_of_eval (p := .bool) (x := (decide (0 < b.1) : Bool)) (y := (true : Bool)) ?_
    rfl).trans decide_eq_true_iff
  simp only [close_rw_s]
  rw [hb]; rfl

theorem unlocked_iff {σ : State EtherStore []} {l : PrimTy.bool.Denote}
    (hl : σ.storage.find lock = some (.prim l)) :
    holds σ cdlIn![]{ locked == false } ↔ l = false := by
  refine holds_eq_of_eval (x := l) (y := false) ?_ rfl
  simp only [close_rw_s]
  rw [show σ.storage.find (SRef.ofRoot "locked" _) = _ from hl]; rfl

theorem callReturns_canPay {σ : State EtherStore []} {b : PrimTy.uint.Denote}
    (hb : σ.storage.find (cell σ.tx.msgSender) = some (.prim b)) :
    holds σ callReturns ↔ σ.canPay σ.tx.msgSender b = true := by
  rw [holds_modal_iff, Prog.runSt_cons, Stmt.runSt_declLocal, read_run (cell_resolves σ) hb]
  show Modality.afterRunTR .diamond (fun x => holds x _) (.ok (sendT
    ((σ.push (t := .val .uint) b).push (t := .val .bool) false) .here σ.tx.msgSender b).st) ↔ _
  exact (and_iff_left nofun).trans ⟨Option.some.inj, congrArg some⟩

/-- **When the value call fails**: it succeeds exactly when the funds cover the caller's balance
and the recipient does not refuse. -/
theorem callReturns_iff {σ : State EtherStore []} {b : PrimTy.uint.Denote}
    (hb : σ.storage.find (cell σ.tx.msgSender) = some (.prim b)) :
    holds σ callReturns ↔
      b.1 ≤ σ.selfBalance.1 ∧ PaymentConditions.RecipientAccepts σ σ.tx.msgSender b :=
  (callReturns_canPay hb).trans (PaymentConditions.canPay_iff ..)

theorem requires_iff {σ : State EtherStore []} {l : PrimTy.bool.Denote} {b : PrimTy.uint.Denote}
    (hl : σ.storage.find lock = some (.prim l))
    (hb : σ.storage.find (cell σ.tx.msgSender) = some (.prim b)) :
    holds σ withdrawRequires ↔ l = false ∧ 0 < b.1 ∧ σ.canPay σ.tx.msgSender b = true :=
  and_congr (unlocked_iff hl) (and_congr (positive_iff hb) (callReturns_canPay hb))

/-- A write of the lock keeps every balance. -/
theorem frame_cell {Γ : Ctx} {σ : State EtherStore Γ} {k : PrimTy.uint.Denote}
    {v : SVal (.prim .bool)} {t : Storage EtherStore} (h : σ.storage.save lock v = some t) :
    t.find (cell k) = σ.storage.find (cell k) :=
  Storage.find_save_frame (by
    rw [CloseS.labels_ofRoot, CloseS.labels_append, CloseS.labels_ofRoot, List.singleton_append,
      Theory.diverges, if_neg]
    simp only [Semantics.Selector.root.injEq]; exact (by decide : "locked" ≠ "balances")) h

/-- The run of `withdraw`'s body, by the values it reads. -/
theorem withdraw_runs {σ : State EtherStore []} {l b} (hl : σ.storage.find lock = some (.prim l))
    (hb : σ.storage.find (cell σ.tx.msgSender) = some (.prim b)) :
    if l = false ∧ 0 < b.1 ∧ σ.canPay σ.tx.msgSender b = true
      then ∃ τ, Prog.runSt σ (call_part% 2 withdrawCall) = .ok τ
      else Prog.runSt σ (call_part% 2 withdrawCall) = .error .revert := by
  have h₁ : Val.evalT σ (.unop .not rfl rfl (.read lockLoc)) = .ok (!l : Bool) := by
    rw [Val.evalT, read_run rfl hl]; rfl
  cases l with
  | true =>
    rw [if_neg (by simp)]
    exact Prog.runSt_require_false h₁ _
  | false =>
    rw [Prog.runSt_require_true h₁, Prog.runSt_cons]
    obtain ⟨s₁, w₁, r₁⟩ := write_run σ (l := lockLoc) (.bool true) rfl
      (Storage.save_ne_none_total _ _ rfl _)
    rw [r₁, Except.bind, Prog.runSt_cons, Stmt.runSt_declLocal,
      read_run (cell_resolves (σ.withStorage s₁)) ((frame_cell w₁).trans hb), Except.map, Except.bind]
    let σ₂ : State EtherStore [.val .uint] := (σ.withStorage s₁).push (t := .val .uint) b
    have h₂ : Val.evalT σ₂ (.binop .gt rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl))) =
        .ok (decide (0 < b.1) : Bool) := rfl
    by_cases hp : 0 < b.1
    · rw [Prog.runSt_require_true (h₂.trans (congrArg _ (decide_eq_true hp)))]
      rw [Prog.runSt_cons, Stmt.runSt_declLocal_none, Except.bind, Prog.runSt_cons,
        show Stmt.runSt _ _ = .ok (sendT (σ₂.push (t := .val .bool) false) .here
          σ.tx.msgSender b).st from rfl]
      let σ₃ := (sendT (σ₂.push (t := .val .bool) false) .here σ.tx.msgSender b).st
      have h₃ : Val.evalT σ₃ (.simple (.local .here)) = .ok (σ.canPay σ.tx.msgSender b) := rfl
      cases hc : σ.canPay σ.tx.msgSender b with
      | false =>
        rw [if_neg (by simp)]
        exact Prog.runSt_require_false (h₃.trans (congrArg _ hc)) _
      | true =>
        rw [if_pos ⟨rfl, hp, rfl⟩]
        obtain ⟨s₂, -, r₂⟩ := write_run σ₃ (l := cellLoc) (.lit 0 rfl) (cell_resolves σ₃)
          (Storage.save_ne_none_total _ _ (CloseS.total_ofRoot_append _ _ _ rfl) _)
        obtain ⟨s₃, -, r₃⟩ := write_run (σ₃.withStorage s₂) (l := lockLoc) (.bool false) rfl
          (Storage.save_ne_none_total _ _ rfl _)
        refine ⟨(σ₃.withStorage s₂).withStorage s₃,
          (Prog.runSt_require_true (h₃.trans (congrArg _ hc)) _).trans ?_⟩
        rw [Prog.runSt_cons, r₂, Except.bind, Prog.runSt_cons, r₃]; rfl
    · rw [if_neg fun h => hp h.2.1]
      exact Prog.runSt_require_false (h₂.trans (congrArg _ (decide_eq_false hp))) _

/-- **`withdraw` returns exactly where its `requires` holds**, and reverts elsewhere. -/
theorem withdraw_ends (σ : State EtherStore []) :
    (holds σ withdrawRequires → ∃ o, Prog.run σ (call_part% 2 withdrawCall) = .ok o) ∧
      (¬ holds σ withdrawRequires → Prog.run σ (call_part% 2 withdrawCall) = .error .revert) := by
  obtain ⟨l, b, hl, hb⟩ := reads σ
  have h := withdraw_runs hl hb
  rw [requires_iff hl hb]
  unfold Prog.runSt at h
  revert h
  cases Prog.run σ (call_part% 2 withdrawCall) with
  | ok o =>
    refine fun h => ⟨fun _ => ⟨o, rfl⟩, fun hc => ?_⟩
    rw [if_neg hc] at h; cases h
  | error e =>
    refine fun h => ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [if_pos hc] at h; obtain ⟨_, h⟩ := h; cases h
    · rw [if_neg hc] at h; cases h; rfl

/-! ## `withdraw` -/

/-- After a return: the lock was free and is released, a positive balance was cleared. -/
theorem withdraw_state :
    FunContract (CallRet.none (Γ := [])) (call_part% 2 withdrawCall) .tt
      cdlIn![old, oldNet]{
        find(old, locked) = false ∧ find(storage, locked) = false ∧
          0 < find(old, balances[msg.sender]) ∧ find(storage, balances[msg.sender]) = 0 } .box := by
  refine FunContract.ofValid' (args := Args.nil (Γ := [])) ?_
  sol_symex; sol_close

/-- After a return: the ledger is debited by the balance, unless the caller is the contract. -/
theorem withdraw_ledger :
    FunContract (CallRet.none (Γ := [])) (call_part% 2 withdrawCall) .tt
      cdlIn![old, oldNet]{
        (msg.sender != this →
          net(msg.sender) = net(oldNet, msg.sender) - find(old, balances[msg.sender])) ∧
        (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) } .box := by
  refine FunContract.ofValid' (args := Args.nil (Γ := [])) ?_
  sol_symex; sol_close

/-- After a return: every other balance is kept. -/
theorem withdraw_frame :
    FunContract (CallRet.none (Γ := [])) (call_part% 2 withdrawCall) .tt
      cdlIn![old, oldNet]{
        ∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k])) } .box := by
  refine FunContract.ofValid' (args := Args.nil (Γ := [])) ?_
  sol_symex; sol_close

/-- `requires` not locked, a positive balance and a successful value call; `ensures` the balance
cleared, the lock released and the caller's ledger entry debited by the old balance, or unchanged
if the caller is the contract; every other balance is kept. A revert otherwise. -/
theorem withdraw_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 withdrawCall) withdrawRequires
      cdlIn![old, oldNet]{
        (find(old, locked) = false ∧ find(storage, locked) = false ∧
          0 < find(old, balances[msg.sender]) ∧ find(storage, balances[msg.sender]) = 0) ∧
        (msg.sender != this →
          net(msg.sender) = net(oldNet, msg.sender) - find(old, balances[msg.sender])) ∧
        (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) }
      cdlIn![old, oldNet]{
        ∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k])) } := by
  refine ⟨fun σ hq => ?_, fun σ hq => ⟨_, (withdraw_ends σ).2 hq, .inl rfl⟩⟩
  obtain ⟨o, ho⟩ := (withdraw_ends σ).1 hq
  have hs := withdraw_state σ trivial
  have hn := withdraw_ledger σ trivial
  have hf := withdraw_frame σ trivial
  rw [show Prog.run (CallRet.none.enterT σ).st _ = _ from ho] at hs hn hf ⊢
  exact ⟨⟨⟨hs.1, hn.1⟩, hf.1⟩, nofun⟩

/-! ## The lock -/

/-- `locked == true → [ withdraw(); ] false`: no call succeeds while the lock is set. -/
theorem withdraw_locked : ⊨ᶠ dl!{ locked == true → [ withdraw(); ] false } := by
  total_contract .nonpayable withdraw_total
  all_goals (sol_symex; sol_close)

/-- Under `withdraw`'s `requires` the first call returns, and a second one after it has no
successful run: the caller's balance is cleared. -/
theorem second_withdraw_requires :
    ⊨ᶠ dl!{ ‹withdrawRequires› → ⟨ withdraw(); ⟩ [ withdraw(); ] false } := by
  total_contract .nonpayable withdraw_total
  case pre => exact fun _ h => ⟨h, nofun⟩
  case post => sol_symex; sol_close

/-- The same from an unlocked state, a positive balance `b` covered by the funds, and a recipient
that does not refuse. -/
theorem second_withdraw {σ : State EtherStore []} {b : PrimTy.uint.Denote}
    (balance : σ.storage.find (cell σ.tx.msgSender) = some (.prim b))
    (unlocked : σ.storage.find lock = some (.prim (p := .bool) false)) (positive : 0 < b.1)
    (funded : b.1 ≤ σ.selfBalance.1)
    (accepted : PaymentConditions.RecipientAccepts σ σ.tx.msgSender b) :
    holds σ dl!{ ⟨ withdraw(); ⟩ [ withdraw(); ] false } :=
  second_withdraw_requires σ ⟨(unlocked_iff unlocked).2 rfl, (positive_iff balance).2 positive,
    (callReturns_iff balance).2 ⟨funded, accepted⟩⟩

/-! ## Control -/

/-- A typed state with the lock at `l`, a caller of balance 1, and the value call succeeding. -/
theorem state_with_lock (l : PrimTy.bool.Denote) : ∃ σ : State EtherStore [],
    σ.storage.find lock = some (.prim l) ∧
      σ.storage.find (cell σ.tx.msgSender) = some (.prim (⟨1, rfl⟩ : PrimTy.uint.Denote)) ∧
      σ.canPay σ.tx.msgSender ⟨1, rfl⟩ = true := by
  obtain ⟨s₁, w₁⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total
    (Storage.init EtherStore) (cell ⟨7, rfl⟩) (CloseS.total_ofRoot_append _ _ _ rfl)
    (.prim (⟨1, rfl⟩ : PrimTy.uint.Denote)))
  obtain ⟨s₂, w₂⟩ := Option.ne_none_iff_exists'.1
    (Storage.save_ne_none_total s₁ lock rfl (.prim l))
  let σ := State.ofStorage s₂
  exact ⟨{ σ with selfBalance := ⟨1, rfl⟩, tx := { σ.tx with msgSender := ⟨7, rfl⟩ } },
    Storage.find_save_same w₂,
    (frame_cell (σ := State.ofStorage s₁) w₂).trans (Storage.find_save_same w₁), rfl⟩

/-- `withdraw`'s `requires` holds in some state, so its specification is not vacuous. -/
theorem withdrawRequires_satisfiable : ∃ σ, holds σ withdrawRequires := by
  obtain ⟨σ, hl, hb, hc⟩ := state_with_lock false
  exact ⟨σ, (requires_iff hl hb).2 ⟨rfl, by decide, hc⟩⟩

/-- **Without the lock condition** `withdraw` has no total specification, whatever `ensures` and
frame: at a locked state with a positive balance and a successful value call it reverts. -/
theorem not_total_without_lock {Γ : Ctx} (ens frame : Fml EtherStore Olds) :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 withdrawCall)
      cdlIn![]{ balances[msg.sender] > 0 ∧ ‹callReturns› } ens frame := by
  obtain ⟨σ, hl, hb, hc⟩ := state_with_lock true
  exact TotalSpec.not_of_reverts σ ⟨(positive_iff hb).2 (by decide), (callReturns_canPay hb).2 hc⟩
    ⟨.revert, (withdraw_ends σ).2 (fun h => nomatch ((requires_iff hl hb).1 h).1), .inl rfl⟩

/-- info: 'Solidity.Examples.TotalSpecs.Mutex.deposit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_total
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.depositRequires_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms depositRequires_iff
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.callReturns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callReturns_iff
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.withdraw_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_ends
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.withdraw_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_total
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.withdraw_locked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_locked
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.second_withdraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms second_withdraw
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.withdrawRequires_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdrawRequires_satisfiable
/-- info: 'Solidity.Examples.TotalSpecs.Mutex.not_total_without_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_total_without_lock

end Solidity.Examples.TotalSpecs.Mutex
