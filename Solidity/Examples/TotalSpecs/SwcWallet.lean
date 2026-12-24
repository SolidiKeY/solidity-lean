import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.Swc.WalletOk
import Solidity.Examples.Benchmark.Swc.WalletRefundNoSub
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.TotalSpecs.Support
/-!
# When the SWC-105 wallets return, and whom they pay

Uses the total specifications of functions (`Solidity.Goals.totalFunctionSpecs`) on `WalletOk` and
on `WalletRefundNoSub`; `refund()` of the latter pays the caller's record and does not clear it.

* The constructor and `deposit()` have a `TotalSpec`; `deposit_returns` reads the exact return
  condition of `deposit()` off its specification.
* `withdraw`, `refund` and `migrateTo` make a `transfer`, a statement that `TotalSpec.ofValid'`
  refuses. It returns only if the transaction's oracle says that the recipient accepts
  (`RecipientAccepts`), which no term reads. So the return conditions (`ReturnsIff`) and effects
  (`Paid`) of the three are stated of the run.
* `WalletRefundNoSub.repeated_refunds`: `n` calls of `refund()` pay `n` times the record, if the
  caller accepts each payment; funds alone are not enough (`refused_reverts`).
  `WalletOk.second_refund`: a second call that commits pays 0.

Calls in a row are transactions run one after the other (`System.run`); callees do not call back.
-/

namespace Solidity.Examples.TotalSpecs.SwcWallet
open MappingSum Lifetime PaymentConditions SumInvariants SumInvariants.Operations
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

/-! ## Any contract -/
section Shared
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ}

/-- `P` returns from `σ` exactly if `c`, and otherwise reverts without data. -/
def ReturnsIff (σ : State C Γ) (P : Prog C Γ Δ) (c : Prop) : Prop :=
  ((∃ o, Prog.run σ P = .ok o) ↔ c) ∧ (¬ c → Prog.run σ P = .error .revert)
theorem ReturnsIff.of_ends {P : Prog C Γ Δ} {b : Bool} {c : Prop} (h : Ends σ (Prog.runC P) b)
    (e : b = true ↔ c) : ReturnsIff σ P c := by
  unfold ReturnsIff Prog.run; rw [Prog.runR_eq, ← e]
  exact ⟨h.iff.1, fun hb => h.iff.2 fun ho => hb (h.iff.1.1 ho)⟩
/-- **The `requires` of a revert-only body's total specification is its exact return condition.** -/
theorem ReturnsIff.of_total {ps Γf Γ' : Ctx} {ret : CallRet Γ [] Γ'} {body : Prog C ([] ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C ([] ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame) (hb : body.revOnly = true) (σ : State C ps) :
    ReturnsIff (ret.enterT σ).st body (holds σ req) := by
  cases hr : Prog.run (ret.enterT σ).st body with
  | ok o =>
    have hq : holds σ req := Classical.byContradiction fun hq => by
      obtain ⟨_, he, _⟩ := h.revert σ hq; rw [hr] at he; cases he
    exact ⟨⟨fun _ => hq, fun _ => ⟨o, hr⟩⟩, fun n => (n hq).elim⟩
  | error e =>
    cases Prog.run_revertOnly body hb _ e hr
    have hq : ¬ holds σ req := fun hq => by have := h.normal σ hq; rw [hr] at this; cases this.1
    exact ⟨⟨fun ⟨_, ho⟩ => (nomatch hr.symm.trans ho), fun h => (hq h).elim⟩, fun _ => hr⟩
theorem ReturnsIff.congr {P : Prog C Γ Δ} {c d : Prop} (h : ReturnsIff σ P c) (e : c ↔ d) :
    ReturnsIff σ P d := ⟨h.1.trans e, fun n => h.2 fun p => n (e.1 p)⟩
/-! ### Formulas over words -/
/-- `m[k]` as a formula reads it. -/
theorem entry_eval (m : MapSlot C) (k : Word) {t : Tm C Γ (.val .uint)}
    (h : t.eval σ = (σ.storage.find (m.cell k)).bind fun v => some v.view) :
    t.eval σ = some (m.entry σ.storage k) := by rw [h, m.find_entry]; rfl
section
variable {a b c d : Tm C Γ (.val .uint)} {x y z : Word} {l : PrimTy.bool.Denote}
/-- `a > 0 ∧ b + a <= 2 ** 256 - 1`; a checked sum that overflows makes it false. -/
theorem holds_fits {h₁ h₂ h₃} (hl : l = true) (ha : a.eval σ = some x) (hb : b.eval σ = some y)
    (hc : c.eval σ = some z) (h0 : d.eval σ = some ⟨0, rfl⟩) (hz : z.val = 2 ^ 256 - 1) :
    holds σ (.and (.eq (.app2 (.binop .gt h₁) a d) (.app0 (.lit l)))
      (.eq (.app2 (.binop .le h₂) (.app2 (.binop .add h₃) b a) c) (.app0 (.lit l)))) ↔
      0 < x.val ∧ y.val + x.val < 2 ^ 256 := by
  subst hl; refine and_congr ?_ ?_ <;> rw [holds_eq] <;> simp only [Tm.denote, Op2.denote] <;>
    rw [Tm.denote_eval σ a x ha]
  · rw [Tm.denote_eval σ d _ h0]; exact (Option.some.injEq ..).to_iff.trans decide_eq_true_iff
  rw [Tm.denote_eval σ b y hb, Tm.denote_eval σ c z hc]
  show ((if h : PrimTy.uint.inRange (y.val + x.val) = true then some (⟨_, h⟩ : Word) else none).bind
    fun r => some (decide (r.val ≤ z.val))) = some true ↔ _
  rw [hz]; split
  · exact (Option.some.injEq ..).to_iff.trans (decide_eq_true_iff.trans
      ⟨Int.lt_of_le_sub_one, Int.le_sub_one_of_lt⟩)
  · rename_i hr
    refine ⟨fun h => (nomatch h), fun h => absurd (decide_eq_true ?_) hr⟩
    have := word_bounds x; have := word_bounds y; omega
end
/-! ### Payments -/
/-- `net(a)`: what the model has booked for `a`, payments in less payments out.
`WrappedEther.netAt` is the same of a state. -/
def ledger (n : Ledger) (a : Word) : Int := (Semantics.lookupBy a n).getD 0
/-- **A payment of `amt` to `k`** that leaves `left` recorded for `k`: every other record and
`creator` stay; the balance and `k`'s ledger entry fall by `amt`, unless `k` is the contract. -/
structure Paid (m : MapSlot C) (creator : SRef C (.prim .uint)) (σ τ : State C Γ) (k amt : Word)
    (left : Int) : Prop where
  entry : readWord τ.storage (m.cell k) = left
  others : ∀ a, a ≠ k → readWord τ.storage (m.cell a) = readWord σ.storage (m.cell a)
  creator : readWord τ.storage creator = readWord σ.storage creator
  balance : τ.selfBalance.val =
    if k = σ.tx.selfAddress then σ.selfBalance.val else σ.selfBalance.val - amt.val
  net : ∀ a, ledger τ.net a =
    if a = k ∧ k ≠ σ.tx.selfAddress then ledger σ.net a - amt.val else ledger σ.net a
  tx : τ.tx = σ.tx
section
variable {m : MapSlot C} {p : SRef C (.prim .uint)} {τ : State C Γ} {k amt v : Word} {left : Int}
/-- **A self-call is paid nothing**: the balance and the ledger stay. -/
theorem Paid.self (h : Paid m p σ τ k amt left) (hk : k = σ.tx.selfAddress) :
    τ.selfBalance.val = σ.selfBalance.val ∧ ∀ a, ledger τ.net a = ledger σ.net a :=
  ⟨by rw [h.balance, if_pos hk], fun a => by rw [h.net, if_neg fun h => h.2 hk]⟩
/-- **Any other caller is paid `amt`**, out of the balance. -/
theorem Paid.other (h : Paid m p σ τ k amt left) (hk : k ≠ σ.tx.selfAddress) :
    τ.selfBalance.val = σ.selfBalance.val - amt.val ∧ ledger τ.net k = ledger σ.net k - amt.val :=
  ⟨by rw [h.balance, if_neg hk], by rw [h.net, if_pos ⟨rfl, hk⟩]⟩
/-- The payment alone writes no storage. -/
theorem Paid.of_pay (hp : σ.canPay k amt = true) :
    Paid m p σ (σ.pay k amt.1) k amt (readWord σ.storage (m.cell k)) := by
  refine ⟨rfl, fun _ _ => rfl, rfl, pay_balance ((canPay_iff ..).1 hp).1, fun a => ?_, rfl⟩
  unfold State.pay ledger; simp only [← Subtype.ext_iff]
  by_cases hs : k = σ.tx.selfAddress
  · rw [if_pos hs, if_neg fun h => h.2 hs]
  · rw [if_neg hs]
    by_cases ha : a = k
    · subst ha; rw [if_pos ⟨rfl, hs⟩, Semantics.lookupBy_setBy_self]; rfl
    · rw [if_neg fun h => ha h.1, Semantics.lookupBy_setBy_ne ha]
/-- Then `m[k] = v`. -/
theorem Paid.save {t : Storage C} (h : Paid m p σ τ k amt left)
    (hp : Theory.diverges (m.cell k).labels p.labels = true)
    (hs : τ.storage.save (m.cell k) (.prim v) = some t) :
    Paid m p σ (τ.withStorage t) k amt v.val := by
  refine ⟨read_save hs, fun a ha => (read_frame ?_ hs).trans (h.others a ha),
    (read_frame hp hs).trans h.creator, h.balance, h.net, h.tx⟩
  unfold SRef.labels
  change Theory.diverges [.root m.name, .key ⟨.uint, k⟩] [.root m.name, .key ⟨.uint, a⟩] = true
  simp [Theory.diverges, Ne.symm ha]
end
/-! ### Steps -/
/-- A `transfer` before other statements. -/
theorem ends_transfer {r a : Val C Γ .uint} {addr amt : Word} {next : TStep C Γ Δ}
    (hr : r.evalT σ = .ok addr) (ha : a.evalT σ = .ok amt)
    (h : Ends (σ.pay addr amt.1) next true) :
    Ends σ (TRun.seq (TRun.transfer r a) next) (σ.canPay addr amt) := by
  cases hc : σ.canPay addr amt with
  | true =>
    refine Ends.seq (o := ⟨σ.pay addr amt.1, List.prefix_refl _⟩) ?_ h
    unfold TRun.transfer; rw [hr, ok_bind, ha, ok_bind, hc]; rfl
  | false =>
    unfold Ends TRun.seq TRun.transfer; rw [hr, ok_bind, ha, ok_bind, hc]; exact ⟨rfl, rfl⟩
/-- As `Ends.require`, with the rest run only where the check passes. -/
theorem ends_require {v : Val C Γ .bool} {b c : Bool} {next : TStep C Γ Δ}
    (hv : v.evalT σ = .ok b) (h : b = true → Ends σ next c) :
    Ends σ (TRun.seq (TRun.require v) next) (b && c) := by
  cases b with
  | true => exact Ends.require hv (h rfl)
  | false => unfold Ends TRun.seq TRun.require; rw [hv]; exact ⟨rfl, rfl⟩
section
variable {name : Name} {hm : C.rootType name = some MapTy} {k a : Simple C Γ .uint}
/-- `m[k] -= a` does not fail where `m[k]` covers `a`. -/
theorem ends_debit {_ha : BinOp.sub.accepts .uint = true} {_hq : BinOp.sub.ret .uint = .uint}
    (h : (a.evalT σ).val ≤ ((MapSlot.mk name hm).entry σ.storage (k.evalT σ)).val) :
    Ends σ (TRun.opAssign .sub (.index .map (.loc (.root name hm)) k) (.simple a)) true := by
  have hf := (MapSlot.mk name hm).find_entry σ.storage (k.evalT σ)
  generalize (MapSlot.mk name hm).entry σ.storage (k.evalT σ) = e at h hf
  have hr : PrimTy.uint.inRange (e.val - (a.evalT σ).val) = true := by
    have := word_bounds e; have := word_bounds (a.evalT σ)
    unfold Semantics.uintBound at *; exact decide_eq_true (by omega)
  have hc : compoundT .sub .uint e.val (a.evalT σ).val = some ⟨_, hr⟩ := dif_pos hr
  obtain ⟨t, ht⟩ := Storage.save_of_find hf (.prim ⟨_, hr⟩)
  unfold Ends
  rw [show TRun.opAssign .sub (.index .map (.loc (.root name hm)) k) (.simple a) σ =
      .ok ⟨σ.withStorage t, List.prefix_refl _⟩ from ?_]
  show opStoreT σ .sub ((MapSlot.mk name hm).cell (k.evalT σ)) (a.evalT σ) = _
  unfold opStoreT; rw [hf]
  show (TRes.ofOpt (compoundT .sub .uint e.val (a.evalT σ).val) >>= _) = _
  rw [hc]; show (TRes.ofOpt (σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) _) >>= _) = _
  rw [ht]; rfl
/-- `m[k] = a` does not fail. -/
theorem ends_store : Ends σ (TRun.assign (.index .map (.loc (.root name hm)) (.simple k))
    (.val (.simple a))) true := by
  obtain ⟨t, ht⟩ := Storage.save_of_find
    ((MapSlot.mk name hm).find_entry σ.storage (k.evalT σ)) (.prim (a.evalT σ))
  unfold Ends
  rw [show TRun.assign (.index .map (.loc (.root name hm)) (.simple k)) (.val (.simple a)) σ =
      .ok ⟨σ.withStorage t, List.prefix_refl _⟩ from ?_]
  show (TRes.ofOpt (σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) _) >>= _) = _
  rw [ht]; rfl
end
/-! ### Transactions -/
/-- A call without parameters or results runs as its body. -/
theorem run_call {f : Name} {body : Prog C [] []} (σ : State C []) :
    Prog.run σ (.cons (.call f .nil .none body) .nil) = Prog.run σ body := by
  unfold Prog.run
  show TRun.seq (TRun.call .nil .none _ body.runR) TRun.nil σ = _
  unfold TRun.seq TRun.call
  dsimp only [Args.evalT, CallRet.enterT, bind, Except.bind, pure, Except.pure]
  cases h : body.runR σ with
  | ok o => rw [show body.runR (σ.withEnv ()) = .ok o from h]; rfl
  | error e => rw [show body.runR (σ.withEnv ()) = .error e from h]
/-- The state in which the transaction `tx`, carrying no value, starts to run in the world `s`. -/
abbrev entered (s : World C) (tx : TTx) : State C [] := { s.observe with tx := tx }
/-- **A transaction to a function that is not `payable` commits exactly if** it carries no value
and the body returns. -/
theorem run_tx {D A : Type} {M : System C D A} {a : A} {f : Name} {body : Prog C [] []}
    (hc : M.call a = .cons (.call f .nil .none body) .nil) (hp : M.payable a = false)
    {s t : World C} {tx : TTx} : M.run s a tx = .ok t ↔ tx.msgValue.val = 0 ∧
      ∃ o, Prog.run (entered s tx) body = .ok o ∧ World.ofState o.st = t := by
  unfold System.run; rw [hp, hc]
  by_cases hv : tx.msgValue.val = 0
  · rw [if_neg (by simp [hv]), World.enter_zero s tx hv]
    show (Prog.run (entered s tx) _ >>= fun o => pure (World.ofState o.st)) = _ ↔ _
    rw [run_call]
    cases Prog.run (entered s tx) body with
    | error e => exact ⟨fun h => (nomatch h), fun ⟨_, _, h, _⟩ => (nomatch h)⟩
    | ok o => exact ⟨fun h => ⟨hv, o, rfl, Except.ok.inj h⟩,
        fun ⟨_, _, h, e⟩ => by cases h; exact congrArg _ e⟩
  · rw [if_pos (by simp [hv])]; exact ⟨fun h => (nomatch h), fun h => absurd h.1 hv⟩
/-- An `AfterC` walk, in which callees change nothing, read of `Prog.run`. -/
theorem Paid.of_run {m : MapSlot C} {p : SRef C (.prim .uint)} {k amt : Word} {left : Int}
    {P : Prog C Γ Γ} {o : Out C σ.H Γ} (run : Prog.run σ P = .ok o)
    (h : AfterC ⟨fun _ => True, false⟩ σ P fun t => Paid m p σ t k amt left) :
    Paid m p σ o.st k amt left := h.run o run
end Shared
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))
/-! The two ports share the text of `withdraw` and `migrateTo`, and so these proofs. -/
local macro "withdraw_ends" : tactic => `(tactic| (
  refine .of_ends (b := decide (_ ≤ _) && _) (ends_require ?_ fun hb => ends_transfer rfl rfl
    (Ends.last (ends_debit (_ha := rfl) (_hq := rfl) (of_decide_eq_true hb))))
    (by rw [Bool.and_eq_true, decide_eq_true_eq, canPay_iff]; exact Iff.rfl)
  show (Except.ok _ >>= fun v => _) = _
  rw [ok_bind]; show (Val.evalT _ _ >>= fun v => _) = _
  rw [MapSlot.evalEntry]; rfl))
local macro "withdraw_pays " run:term : tactic => `(tactic| (
  refine .of_run $run ?_
  step requireTrue; intro _
  step transferPaid; intro _ _ hr ha hp; cases hr; cases ha
  step mapOp; intro _ _ hc hs
  exact .nil (Accounting.checked hc ▸ (Paid.of_pay hp).save
    (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs)))
local macro "migrateTo_ends " σ:term : tactic => `(tactic| (
  obtain ⟨w, hw, e⟩ := evalRoot (σ := $σ) (name := "creator") rfl
  refine .of_ends (Ends.require (evalEq hw rfl) (Ends.last (Ends.transfer rfl rfl))) ?_
  rw [Bool.and_eq_true, decide_eq_true_eq, canPay_iff, e]
  exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨Int.le_refl _, h⟩⟩))
local macro "migrateTo_pays " run:term : tactic => `(tactic| (
  refine .of_run $run ?_
  step requireTrue; intro _
  step transferPaid; intro _ _ hr ha hp; cases hr; cases ha; exact .nil (.of_pay hp)))

/-! ## `WalletOk`: the fixed wallet -/
namespace WalletOk
open Solidity.Examples.Benchmark.Swc.WalletOk
local instance : InContract := ⟨Wallet⟩
open scoped Scoped
/-- `balances`. -/ abbrev balances : MapSlot Wallet := ⟨"balances", rfl⟩
/-- `creator`. -/ abbrev creator : SRef Wallet (.prim .uint) := .ofRoot "creator" rfl
/-- What `balances[msg.sender]` holds. -/
abbrev credit {Γ : Ctx} (σ : State Wallet Γ) : Word := balances.entry σ.storage σ.tx.msgSender
/-- The argument of `withdraw(amount)` or `migrateTo(to)`. -/
abbrev arg (σ : State Wallet [.val .uint]) : Word := σ.env.1
def constructorCall : Fml Wallet [] := dl!{ [ constructor(); ] true }
def depositCall : Fml Wallet [] := dl!{ [ deposit(); ] true }
def withdrawCall : Fml Wallet [] := dl!{ [ withdraw(amount); ] true }
def refundCall : Fml Wallet [] := dl!{ [ refund(); ] true }
def migrateCall : Fml Wallet [] := dl!{ [ migrateTo(to); ] true }
/-- **The constructor returns** and sets `creator` to the caller; `balances` stays.
`TotalSpec.ofValid'` refuses its `creator = msg.sender;`, so the two halves are given here. -/
theorem constructor_total : TotalSpec (CallRet.none (Γ := [])) (call_part% 2 constructorCall)
    cdlIn![]{ true }
    cdlIn![old, oldNet]{ creator == msg.sender }
    cdlIn![old, oldNet]{ ∀ uint k; find(storage, balances[k]) = find(old, balances[k]) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := [])) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close
/-- `msg.value > 0`, and the new balance fits. -/
def depositPre : Fml Wallet [] := cdlIn![]{ msg.value > 0 ∧ balances[msg.sender] + msg.value <=
  115792089237316195423570985008687907853269984665640564039457584007913129639935 }
/-- **`deposit()`** returns where `depositPre` holds, with `msg.value` recorded for the caller and
the rest of storage kept, and reverts elsewhere. The two halves take `depositPre` from the guard
`balances[msg.sender] + msg.value > balances[msg.sender]`, a checked sum. -/
theorem deposit_total : TotalSpec (CallRet.none (Γ := [])) (call_part% 2 depositCall) depositPre
    cdlIn![old, oldNet]{
      find(storage, balances[msg.sender]) = find(old, balances[msg.sender]) + msg.value }
    cdlIn![old, oldNet]{ find(storage, creator) = find(old, creator) ∧
      (∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k]))) } := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := [])) ?_ ?_ <;> (sol_symex; sol_close)
/-- **When `deposit()` returns**, read off `deposit_total`. The balance and the ledger, credited
with `msg.value` before the body starts, do not matter to the body. -/
theorem deposit_returns (σ : State Wallet []) : ReturnsIff σ (call_part% 2 depositCall)
    (0 < σ.tx.msgValue.val ∧ (credit σ).val + σ.tx.msgValue.val < 2 ^ 256) :=
  (ReturnsIff.of_total deposit_total rfl σ).congr (holds_fits rfl rfl
    (entry_eval balances σ.tx.msgSender rfl) rfl rfl (by decide +kernel))
/-- **When `withdraw(amount)` returns**: `amount` is at most the record, and the `transfer`
returns (`canPay_iff`: the contract is funded and the caller accepts). -/
theorem withdraw_returns (σ : State Wallet [.val .uint]) : ReturnsIff σ (call_part% 2 withdrawCall)
    ((arg σ).val ≤ (credit σ).val ∧ (arg σ).val ≤ σ.selfBalance.val ∧
      RecipientAccepts σ σ.tx.msgSender (arg σ)) := by withdraw_ends
/-- **What `withdraw(amount)` does**: it pays `amount` and takes it off the caller's record.
`Paid.other` is the case of an outside caller, `Paid.self` that of the contract itself: its record
falls and it is paid nothing. -/
theorem withdraw_effect {σ : State Wallet [.val .uint]} {o}
    (run : Prog.run σ (call_part% 2 withdrawCall) = .ok o) : Paid balances creator σ o.st
      σ.tx.msgSender (arg σ) ((credit σ).val - (arg σ).val) := by withdraw_pays run
/-- **When `refund()` returns**: exactly when its `transfer` of the caller's record does. -/
theorem refund_returns (σ : State Wallet []) : ReturnsIff σ (call_part% 2 refundCall)
    ((credit σ).val ≤ σ.selfBalance.val ∧ RecipientAccepts σ σ.tx.msgSender (credit σ)) :=
  .of_ends (ends_transfer rfl (MapSlot.evalEntry rfl _) (Ends.last ends_store)) (canPay_iff ..)
/-- **What `refund()` does**: it pays the caller's record and **sets it to 0**. -/
theorem refund_effect {σ : State Wallet []} {o}
    (run : Prog.run σ (call_part% 2 refundCall) = .ok o) :
    Paid balances creator σ o.st σ.tx.msgSender (credit σ) 0 := by
  refine .of_run run ?_
  step transferPaid; intro addr amt hr ha hp; cases hr; rw [MapSlot.evalEntry] at ha; cases ha
  step assignVal; intro r v t hr hv hs; cases hr; cases hv
  exact .nil ((Paid.of_pay (m := balances) (p := creator) hp).save (v := ⟨0, rfl⟩)
    (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs)
/-- **When `migrateTo(to)` returns**: the caller is `creator`, and `to` accepts all funds. -/
theorem migrateTo_returns (σ : State Wallet [.val .uint]) : ReturnsIff σ (call_part% 2 migrateCall)
    (readWord σ.storage creator = σ.tx.msgSender.val ∧
      RecipientAccepts σ (arg σ) σ.selfBalance) := by migrateTo_ends σ
/-- **What `migrateTo(to)` does**: it pays the whole balance to `to` and writes no storage. -/
theorem migrateTo_effect {σ : State Wallet [.val .uint]} {o}
    (run : Prog.run σ (call_part% 2 migrateCall) = .ok o) : Paid balances creator σ o.st
      (arg σ) σ.selfBalance (readWord σ.storage (balances.cell (arg σ))) := by migrateTo_pays run
/-- Transactions that call `refund()`. -/
def refunds : System Wallet Unit Unit :=
  { deploy := fun _ => sol{ constructor(); }, call := fun _ => sol{ refund(); } }
/-- After a refund nothing is recorded for its caller. -/
theorem second_credit {s t : World Wallet} {tx₁ tx₂ : TTx} (same : tx₂.msgSender = tx₁.msgSender)
    (first : refunds.run s () tx₁ = .ok t) : credit (entered t tx₂) = ⟨0, rfl⟩ := by
  obtain ⟨_, o, hr, rfl⟩ := (run_tx rfl rfl).1 first
  refine Subtype.ext ?_
  show readWord (Storage.resetTransient (Storage.resetTransient o.st.storage)) _ = 0
  rw [Storage.resetTransient_none _ rfl, Storage.resetTransient_none _ rfl, same]
  exact (refund_effect hr).entry
/-- **A second refund by the same caller, if it commits, pays 0**: balance and ledger stay. -/
theorem second_refund {s t u : World Wallet} {tx₁ tx₂ : TTx}
    (same : tx₂.msgSender = tx₁.msgSender) (first : refunds.run s () tx₁ = .ok t)
    (second : refunds.run t () tx₂ = .ok u) :
    u.balance.val = t.balance.val ∧ ∀ a, ledger u.net a = ledger t.net a := by
  obtain ⟨_, o, hr, rfl⟩ := (run_tx rfl rfl).1 second
  have p := refund_effect hr; rw [second_credit same first] at p
  refine ⟨p.balance.trans ?_, fun a => (p.net a).trans ?_⟩ <;>
    split <;> first | rfl | exact Int.sub_zero _
/-- It commits exactly if it carries no value and the caller accepts a payment of 0. -/
theorem second_refund_returns {s t : World Wallet} {tx₁ tx₂ : TTx}
    (same : tx₂.msgSender = tx₁.msgSender) (first : refunds.run s () tx₁ = .ok t) :
    (∃ u, refunds.run t () tx₂ = .ok u) ↔
      tx₂.msgValue.val = 0 ∧ RecipientAccepts (entered t tx₂) tx₂.msgSender ⟨0, rfl⟩ := by
  have h := (refund_returns (entered t tx₂)).1
  rw [second_credit same first] at h
  refine ⟨fun ⟨_, hu⟩ => ?_, fun ⟨hv, ha⟩ => ?_⟩
  · obtain ⟨hv, o, ho, _⟩ := (run_tx rfl rfl).1 hu; exact ⟨hv, (h.1 ⟨o, ho⟩).2⟩
  · obtain ⟨o, ho⟩ := h.2 ⟨(word_bounds _).1, ha⟩; exact ⟨_, (run_tx rfl rfl).2 ⟨hv, o, ho, rfl⟩⟩
end WalletOk

/-! ## `WalletRefundNoSub`: the vulnerable wallet
A theorem without a comment has the statement of its namesake in `WalletOk`. -/
namespace WalletRefundNoSub
open Solidity.Examples.Benchmark.Swc.WalletRefundNoSub
local instance : InContract := ⟨Wallet⟩
open scoped Scoped
/-- `balances`. -/ abbrev balances : MapSlot Wallet := ⟨"balances", rfl⟩
/-- `creator`. -/ abbrev creator : SRef Wallet (.prim .uint) := .ofRoot "creator" rfl
/-- What `balances[msg.sender]` holds. -/
abbrev credit {Γ : Ctx} (σ : State Wallet Γ) : Word := balances.entry σ.storage σ.tx.msgSender
/-- The argument of `withdraw(amount)` or `migrateTo(to)`. -/
abbrev arg (σ : State Wallet [.val .uint]) : Word := σ.env.1
def constructorCall : Fml Wallet [] := dl!{ [ constructor(); ] true }
def depositCall : Fml Wallet [] := dl!{ [ deposit(); ] true }
def withdrawCall : Fml Wallet [] := dl!{ [ withdraw(amount); ] true }
def refundCall : Fml Wallet [] := dl!{ [ refund(); ] true }
def migrateCall : Fml Wallet [] := dl!{ [ migrateTo(to); ] true }
theorem constructor_total : TotalSpec (CallRet.none (Γ := [])) (call_part% 2 constructorCall)
    cdlIn![]{ true }
    cdlIn![old, oldNet]{ creator == msg.sender }
    cdlIn![old, oldNet]{ ∀ uint k; find(storage, balances[k]) = find(old, balances[k]) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := [])) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close
/-- `msg.value > 0`, and the new balance fits. -/
def depositPre : Fml Wallet [] := cdlIn![]{ msg.value > 0 ∧ balances[msg.sender] + msg.value <=
  115792089237316195423570985008687907853269984665640564039457584007913129639935 }
theorem deposit_total : TotalSpec (CallRet.none (Γ := [])) (call_part% 2 depositCall) depositPre
    cdlIn![old, oldNet]{
      find(storage, balances[msg.sender]) = find(old, balances[msg.sender]) + msg.value }
    cdlIn![old, oldNet]{ find(storage, creator) = find(old, creator) ∧
      (∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k]))) } := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := [])) ?_ ?_ <;> (sol_symex; sol_close)
theorem deposit_returns (σ : State Wallet []) : ReturnsIff σ (call_part% 2 depositCall)
    (0 < σ.tx.msgValue.val ∧ (credit σ).val + σ.tx.msgValue.val < 2 ^ 256) :=
  (ReturnsIff.of_total deposit_total rfl σ).congr (holds_fits rfl rfl
    (entry_eval balances σ.tx.msgSender rfl) rfl rfl (by decide +kernel))
theorem withdraw_returns (σ : State Wallet [.val .uint]) : ReturnsIff σ (call_part% 2 withdrawCall)
    ((arg σ).val ≤ (credit σ).val ∧ (arg σ).val ≤ σ.selfBalance.val ∧
      RecipientAccepts σ σ.tx.msgSender (arg σ)) := by withdraw_ends
theorem withdraw_effect {σ : State Wallet [.val .uint]} {o}
    (run : Prog.run σ (call_part% 2 withdrawCall) = .ok o) : Paid balances creator σ o.st
      σ.tx.msgSender (arg σ) ((credit σ).val - (arg σ).val) := by withdraw_pays run
/-- **When `refund()` returns**: exactly when its `transfer` of the caller's record does. -/
theorem refund_returns (σ : State Wallet []) : ReturnsIff σ (call_part% 2 refundCall)
    ((credit σ).val ≤ σ.selfBalance.val ∧ RecipientAccepts σ σ.tx.msgSender (credit σ)) :=
  .of_ends (Ends.last (Ends.transfer rfl (MapSlot.evalEntry rfl _))) (canPay_iff ..)
/-- **What `refund()` does**: it pays the caller's record and **keeps it**. -/
theorem refund_effect {σ : State Wallet []} {o}
    (run : Prog.run σ (call_part% 2 refundCall) = .ok o) :
    Paid balances creator σ o.st σ.tx.msgSender (credit σ) (credit σ).val := by
  refine .of_run run ?_
  step transferPaid; intro addr amt hr ha hp; cases hr; rw [MapSlot.evalEntry] at ha; cases ha
  exact .nil (.of_pay hp)
theorem migrateTo_returns (σ : State Wallet [.val .uint]) : ReturnsIff σ (call_part% 2 migrateCall)
    (readWord σ.storage creator = σ.tx.msgSender.val ∧
      RecipientAccepts σ (arg σ) σ.selfBalance) := by migrateTo_ends σ
theorem migrateTo_effect {σ : State Wallet [.val .uint]} {o}
    (run : Prog.run σ (call_part% 2 migrateCall) = .ok o) : Paid balances creator σ o.st
      (arg σ) σ.selfBalance (readWord σ.storage (balances.cell (arg σ))) := by migrateTo_pays run
/-- Transactions that call `refund()`. -/
def refunds : System Wallet Unit Unit :=
  { deploy := fun _ => sol{ constructor(); }, call := fun _ => sol{ refund(); } }
/-- **The vulnerability, for any number of calls**: a caller `k` other than the contract with
`b` recorded, in a wallet holding at least `n * b`, commits `n` refunds in a row and is paid
`n * b` in total; `b` stays recorded. `txs` are the `n` transactions; each must be to the
wallet and carry no value, and `k` must accept the payment (needed: `refused_reverts`). -/
theorem repeated_refunds {k b : Word} (txs : List TTx) {s : World Wallet} (outside : k ≠ s.address)
    (recorded : readWord s.storage (balances.cell k) = b.val)
    (funded : txs.length * b.val ≤ s.balance.val)
    (calls : ∀ tx ∈ txs, tx.msgSender = k ∧ tx.selfAddress = s.address ∧ tx.msgValue.val = 0 ∧
      RecipientAccepts (entered s tx) k b) :
    ∃ t, txs.foldlM (fun s tx => refunds.run s () tx) s = .ok t ∧
      t.balance.val = s.balance.val - txs.length * b.val ∧
      ledger t.net k = ledger s.net k - txs.length * b.val ∧
      readWord t.storage (balances.cell k) = b.val := by
  induction txs generalizing s with
  | nil => exact ⟨s, rfl, by simp, by simp, recorded⟩
  | cons tx txs ih =>
    obtain ⟨hk, hself, hv, ha⟩ := calls tx (.head _)
    have hn : 0 ≤ (txs.length : Int) * b.val :=
      Int.mul_nonneg (Int.natCast_nonneg _) (word_bounds b).1
    have hl : ((tx :: txs).length : Int) * b.val = txs.length * b.val + b.val := by
      rw [List.length_cons, Int.natCast_add, Int.add_mul]; simp
    rw [hl] at funded ⊢
    have hc : credit (entered s tx) = b := Subtype.ext (by
      show readWord (Storage.resetTransient s.storage) (balances.cell tx.msgSender) = _
      rw [Storage.resetTransient_none _ rfl, hk]; exact recorded)
    obtain ⟨o, ho⟩ := (refund_returns (entered s tx)).1.2 (by
      rw [hc]; exact ⟨by show b.val ≤ s.balance.val; omega, hk.symm ▸ ha⟩)
    have p := refund_effect ho
    rw [hc, show (entered s tx).tx.msgSender = k from hk] at p
    obtain ⟨p₁, p₂⟩ := p.other (fun h => outside (h.trans hself))
    replace p₁ : o.st.selfBalance.val = s.balance.val - b.val := p₁
    replace p₂ : ledger o.st.net k = ledger s.net k - b.val := p₂
    have hs : (World.ofState o.st).address = s.address := (congrArg TTx.selfAddress p.tx).trans hself
    obtain ⟨t, h₁, h₂, h₃, h₄⟩ := ih (s := World.ofState o.st) (hs ▸ outside)
      (by show readWord (Storage.resetTransient o.st.storage) _ = _
          rw [Storage.resetTransient_none _ rfl]; exact p.entry)
      (by show _ ≤ o.st.selfBalance.val; omega) (fun tx h => hs ▸ calls tx (.tail _ h))
    replace h₂ : t.balance.val = o.st.selfBalance.val - _ := h₂
    replace h₃ : ledger t.net k = ledger o.st.net k - _ := h₃
    refine ⟨t, ?_, by omega, by omega, h₄⟩
    rw [List.foldlM_cons, (run_tx rfl rfl).2 ⟨hv, o, ho, rfl⟩]; exact h₁
/-- `1` with `5` recorded in a wallet at `2` that holds `15`; `ext` says what callees do. -/
def attacked (ext : List (Semantics.ExtKey × Semantics.ExtResult)) : State Wallet [] :=
  { storage := .cons (.prim ⟨0, rfl⟩) (.cons (.map (.cons ⟨1, rfl⟩ (.prim ⟨5, rfl⟩) .nil)
      (.prim ⟨0, rfl⟩)) .nil)
    H := [], heap := Heap.empty, env := (), selfBalance := ⟨15, rfl⟩
    tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨2, rfl⟩, ext } }
/-- **Three refunds empty it**: `repeated_refunds` applies. -/
theorem drained : ∃ t, (List.replicate 3 (attacked []).tx).foldlM (fun s tx => refunds.run s () tx)
    (World.ofState (attacked [])) = .ok t ∧ t.balance.val = 0 := by
  obtain ⟨t, h, hb, _⟩ := repeated_refunds (k := ⟨1, rfl⟩) (b := ⟨5, rfl⟩)
    (List.replicate 3 (attacked []).tx) (s := World.ofState (attacked []))
    (fun h => absurd (congrArg Subtype.val h) (by decide))
    (by decide +kernel) (by decide) (fun tx h => by
      cases List.eq_of_mem_replicate h; exact ⟨rfl, rfl, rfl, rfl⟩)
  exact ⟨t, h, hb⟩
/-- `1` refuses the payment of its `5`. -/
abbrev refused : State Wallet [] := attacked [(sendKey ⟨1, rfl⟩ ⟨5, rfl⟩, .other [])]
/-- **`repeated_refunds` needs that the caller accepts**: all else holds here for three calls, the
wallet holding three times the record, and not even the first commits. -/
theorem refused_reverts : readWord (World.ofState refused).storage (balances.cell ⟨1, rfl⟩) = 5 ∧
    (World.ofState refused).balance.val = 3 * 5 ∧ refused.tx.msgValue.val = 0 ∧
    ¬ ∃ t, refunds.run (World.ofState refused) () refused.tx = .ok t := by
  refine ⟨by decide +kernel, rfl, rfl, fun ⟨t, ht⟩ => ?_⟩
  obtain ⟨_, o, ho, _⟩ := (run_tx rfl rfl).1 ht
  have h := ((refund_returns _).1.1 ⟨o, ho⟩).2
  rw [show credit (entered (World.ofState refused) refused.tx) = ⟨5, rfl⟩ by decide +kernel] at h
  cases h
end WalletRefundNoSub

local macro "uses " n:ident+ : tactic => `(tactic| ($[have := @$n];*; trivial))
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  uses Paid.self Paid.other WalletOk.constructor_total WalletOk.deposit_total
    WalletOk.deposit_returns WalletOk.withdraw_returns WalletOk.withdraw_effect
    WalletOk.refund_returns WalletOk.refund_effect WalletOk.migrateTo_returns
    WalletOk.migrateTo_effect WalletOk.second_refund WalletOk.second_refund_returns
    WalletRefundNoSub.constructor_total WalletRefundNoSub.deposit_total
    WalletRefundNoSub.deposit_returns WalletRefundNoSub.withdraw_returns
    WalletRefundNoSub.withdraw_effect WalletRefundNoSub.refund_returns
    WalletRefundNoSub.refund_effect WalletRefundNoSub.migrateTo_returns
    WalletRefundNoSub.migrateTo_effect WalletRefundNoSub.repeated_refunds WalletRefundNoSub.drained
    WalletRefundNoSub.refused_reverts
/-- info: 'Solidity.Examples.TotalSpecs.SwcWallet.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.TotalSpecs.SwcWallet
