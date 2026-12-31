import Solidity.Calculus.CheckedLinear
import Solidity.Examples.TotalSpecs.WithdrawalContract

/-!
# Total specifications of the refund escrow

The port is `Benchmark/Defi/RefundEscrow.lean`, unchanged; its solvency is
`SumInvariants/RefundEscrow.lean`, whose run lemmas are used here.

* `close_total`, `enableRefunds_total`, `deposit_total`: `TotalSpec`s. Their diamond would also
  accept an exhausted run, but these bodies halt only by a revert. `deposit` is specified from
  its body on: `msg.value` is credited on entry, before it.
* `beneficiaryWithdraw_total`, `withdraw_total`: `TotalSpec`s too. A transfer also needs its
  callee to take the payment (`State.canPay`, from the table `TTx.ext`), which no term reads, so
  the `requires` says that the transfer returns, by its own diamond (`transfer_returns_iff`).
  Without that conjunct they are false (`beneficiaryWithdraw_not_total`, `withdraw_not_total`).
* `beneficiaryWithdraw_exact`, `withdraw_exact`: the same at run level, the condition written out
  and the whole balance and ledger given: a clause cannot name the balance before the call.
  A payment to the contract itself is included. `Prog.run` takes the callee to change nothing:
  no callback is modelled.
* `beneficiaryWithdraw_spec`: the obligation the port leaves open.
* `no_refund_after_close`, `no_release_after_enableRefunds`: one following call.
* `deposit_not_total_without_state`: the control.
-/

namespace Solidity.Examples.TotalSpecs.RefundEscrow

open Solidity.Examples.Benchmark.Defi.RefundEscrow MappingSum
open Solidity.Examples.SumInvariants.RefundEscrow (deposits phase owner accepts book
  withdraw_ends phaseIs phase_cell close_exact enableRefunds_exact)
open Solidity.Decide (ledgerAt)
open Solidity.Examples.TotalSpecs.WithdrawalContract (total_of_revertOnly total_of_box
  seq_revertOnly assign_revertOnly)
open scoped Scoped
local instance : InContract := ⟨RefundEscrow⟩
attribute [local semireducible] Path.append Path.index

def closeCall : Fml RefundEscrow [] := dl!{ [ close(); ] true }
def enableCall : Fml RefundEscrow [] := dl!{ [ enableRefunds(); ] true }
def depositCall : Fml RefundEscrow [] := dl!{ [ deposit(p); ] true }
def releaseCall : Fml RefundEscrow [] := dl!{ [ beneficiaryWithdraw(); ] true }
def withdrawCall : Fml RefundEscrow [] := dl!{ [ withdraw(p); ] true }

/-! ## The state changes and the deposit -/

section General
variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-- `require(a); require(b); l = r;` halts only by a revert. -/
theorem guarded_revertOnly {T : Ty} (a b : Val C Γ .bool) (l : Loc C Γ T) (r : Src C Γ T)
    (σ : State C Γ) : (Prog.run σ (.cons (.require a) (.cons (.require b)
      (.cons (.assign l r) .nil)))).RevertOnly := by
  show (TRun.seq (TRun.require a) (TRun.seq (TRun.require b)
    (TRun.seq (TRun.assign l r) TRun.nil)) σ).RevertOnly
  exact seq_revertOnly (Stmt.run_revertOnly (.require a) rfl σ) fun τ =>
    seq_revertOnly (Stmt.run_revertOnly (.require b) rfl τ) fun τ =>
      seq_revertOnly (assign_revertOnly l r τ) fun _ => .ok _

/-- A transfer returns exactly when it can be paid. -/
theorem transfer_returns_iff {σ : State C Γ} {r a : Val C Γ .uint} {addr amt : Word}
    (hr : r.evalT σ = .ok addr) (ha : a.evalT σ = .ok amt) :
    holds σ (.modal .diamond (.cons (.transfer r a) .nil) .nil .tt) ↔ σ.canPay addr amt = true := by
  have hp : TRun.transfer r a σ = if σ.canPay addr amt then
      .ok ⟨σ.pay addr amt.val, List.prefix_refl _⟩ else .error .revert := by
    unfold TRun.transfer; rw [hr, ok_bind, ha]; rfl
  rw [holds_modal_iff, Prog.runSt_single]
  change Modality.afterRunTR _ _ (((TRun.transfer _ _ σ).map _).bind _) ↔ _
  rw [hp]
  cases σ.canPay addr amt
  · exact ⟨fun h => (nomatch (show THalt.revert = .exhausted from h.1)), nofun⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨trivial, nofun⟩⟩

/-- No total specification has a `requires` that reads the same in two frames, from one of which
the body returns and from the other of which it reverts. -/
theorem not_total_of_same_requires {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))} {σ τ : State C ps}
    (same : holds σ req ↔ holds τ req) (returns : ∃ o, Prog.run (ret.enterT σ).st body = .ok o)
    (reverts : Prog.run (ret.enterT τ).st body = .error .revert) :
    ¬ TotalSpec ret body req ens frame := by
  intro t
  by_cases hq : holds τ req
  · exact TotalSpec.not_of_reverts τ hq ⟨_, reverts, .inl rfl⟩ t
  · obtain ⟨_, he, _⟩ := t.revert σ (mt same.1 hq)
    obtain ⟨o, ho⟩ := returns
    rw [ho] at he; cases he
end General

/-- The owner calls, in state 0. -/
abbrev activeOwner : Fml RefundEscrow [] := cdlIn![]{ msg.sender == owner ∧ state == 0 }
/-- `owner`, `beneficiary` and every credit stay. -/
abbrev keepsAll : Fml RefundEscrow Olds :=
  cdlIn![old, oldNet]{ find(storage, owner) = find(old, owner) ∧
    find(storage, beneficiary) = find(old, beneficiary) ∧
      (∀ uint k; find(storage, deposits[k]) = find(old, deposits[k])) }

/-- `close` returns exactly when the owner calls it in state 0, in state 2, else it reverts. -/
theorem close_total :
    TotalSpec (call_part% 1 closeCall) (call_part% 2 closeCall) activeOwner
      cdlIn![old, oldNet]{ find(storage, state) = 2 } keepsAll := by
  refine total_of_revertOnly (FunContract.ofValid' (args := call_part% 0 closeCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 closeCall) ?_) (guarded_revertOnly _ _ _ _) <;>
  (sol_symex; sol_close)

/-- `enableRefunds` returns exactly when the owner calls it in state 0, in state 1, else it
reverts. -/
theorem enableRefunds_total :
    TotalSpec (call_part% 1 enableCall) (call_part% 2 enableCall) activeOwner
      cdlIn![old, oldNet]{ find(storage, state) = 1 } keepsAll := by
  refine total_of_revertOnly (FunContract.ofValid' (args := call_part% 0 enableCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 enableCall) ?_) (guarded_revertOnly _ _ _ _) <;>
  (sol_symex; sol_close)

/-- `deposit(payee)` returns exactly when the owner calls it in state 0 and the credit plus
`msg.value` is a `uint` (written with a subtraction that cannot underflow). -/
theorem deposit_total :
    TotalSpec (call_part% 1 depositCall) (call_part% 2 depositCall)
      cdlIn![uint se1]{ msg.sender == owner ∧ state == 0 ∧
        deposits[se1] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value }
      cdlIn![uint se1, old, oldNet]{ find(storage, state) = 0 ∧
        find(storage, deposits[se1]) = find(old, deposits[se1]) + msg.value }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = find(old, owner) ∧
        find(storage, beneficiary) = find(old, beneficiary) ∧
          (∀ uint k; (k != se1 → find(storage, deposits[k]) = find(old, deposits[k]))) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 depositCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `7`'s deposit from the owner `1` in state 1. -/
def refundingDeposit : State RefundEscrow [.val .uint] :=
  { storage := book ⟨1, rfl⟩ ⟨1, rfl⟩, H := [], heap := Heap.empty, env := (⟨7, rfl⟩, ()),
    tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩ } }

/-- **Control**: without the condition on the state, no `ensures` and frame make `deposit`'s
specification total. -/
theorem deposit_not_total_without_state (ens frame) :
    ¬ TotalSpec (call_part% 1 depositCall) (call_part% 2 depositCall)
      cdlIn![uint se1]{ msg.sender == owner ∧
        deposits[se1] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value }
      ens frame := by
  refine TotalSpec.not_of_reverts refundingDeposit
    ⟨by rw [holds_eq]; decide +kernel, by rw [holds_eq]; decide +kernel⟩
    (deposit_total.revert refundingDeposit fun h => absurd h.2.1 ?_)
  rw [holds_eq]; decide +kernel

/-! ## The payments: their runs -/

abbrev beneficiary : SRef RefundEscrow (.prim .uint) := .ofRoot "beneficiary" rfl
/-- What a `uint` slot holds, as a word. -/
def word (s : Storage RefundEscrow) (p : SRef RefundEscrow (.prim .uint)) : Word :=
  ⟨readWord s p, decide_eq_true (bounds s p)⟩
/-- `τ` is `σ` after a payment of `amt` to `k`: one to the contract itself moves nothing. -/
def Moved {Γ Δ : Ctx} (σ : State RefundEscrow Γ) (τ : State RefundEscrow Δ) (k amt : Word) : Prop :=
  τ.tx = σ.tx ∧ τ.selfBalance.val = (if k = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - amt.val) ∧
  ∀ a, ledgerAt τ.net a = if a = k ∧ k ≠ σ.tx.selfAddress then ledgerAt σ.net a - amt.val else ledgerAt σ.net a

theorem moved_pay {Γ : Ctx} {σ : State RefundEscrow Γ} {k amt : Word}
    (h : amt.val ≤ σ.selfBalance.val) : Moved σ (σ.pay k amt.1) k amt := by
  refine ⟨rfl, pay_balance h, fun a => ?_⟩
  unfold State.pay ledgerAt; simp only [← Subtype.ext_iff]
  by_cases hs : k = σ.tx.selfAddress
  · simp [hs]
  · simp only [if_neg hs, Close.lookupBy_setBy_int]
    by_cases ha : a = k <;> simp [ha, hs]

/-- The whole balance is always funded. -/
theorem canPay_balance {Γ : Ctx} {σ : State RefundEscrow Γ} {b : Word} :
    σ.canPay b σ.selfBalance = accepts σ b σ.selfBalance := by
  show (decide _ && _) = _; rw [decide_eq_true (Int.le_refl _)]; rfl

theorem release_ends (σ : State RefundEscrow []) :
    Ends σ (Prog.runC (call_part% 2 releaseCall)) (decide (readWord σ.storage phase = 2) &&
      σ.canPay (word σ.storage beneficiary) σ.selfBalance) := by
  obtain ⟨b, hb, e⟩ := evalRoot (σ := σ) (C := RefundEscrow) (name := "beneficiary") rfl
  cases (Subtype.ext e : b = word σ.storage beneficiary)
  exact Ends.require phaseIs (Ends.last (Ends.transfer hb rfl))

/-- `Ends.callVoid` and `Ends.last` read backwards: how the only call of a program ends says how
its body does. -/
theorem ends_body {C : Contract} {Γ ps Γf : Ctx} {σ : State C Γ} {args : Args C Γ ps}
    {a : TEnv C σ.H ps} {ext : Ext ([] ++ ps) Γf} {body : TStep C ([] ++ ps) Γf} {c : Bool}
    (ha : args.evalT σ = .ok a)
    (h : Ends σ (TRun.seq (TRun.call args (.rets .nil) ext body) TRun.nil) c) :
    Ends (σ.withEnv a) body c := by
  unfold Ends TRun.seq TRun.call at *; rw [ha, ok_bind] at h
  dsimp only [CallRet.enterT, RetBinders.enterT] at h
  revert h; cases body (σ.withEnv a) <;> exact id

/-- `withdraw_ends`, of the body in its own frame. -/
theorem withdraw_body_ends (σ : State RefundEscrow [.val .uint]) :
    let p := deposits.entry σ.storage σ.env.1
    Ends σ (Prog.runC (call_part% 2 withdrawCall))
      (decide (σ.tx.msgSender.val = readWord σ.storage owner) &&
        (decide (readWord σ.storage phase = 1) &&
          (decide (p.val ≤ σ.selfBalance.val) && accepts σ σ.env.1 p))) :=
  ends_body (ps := [.val .uint])
    (σ := σ.withEnv (Δ := [.oldNet, .old, .val .uint]) (σ.net, σ.storage, σ.env.1, ()))
    (a := (σ.env.1, ())) rfl (withdraw_ends _)

private abbrev quiet : StateInv RefundEscrow := ⟨fun _ => True, false⟩
local macro "step " rule:ident : tactic =>
  `(tactic| (refine AfterC.det rfl ?_; simp only [Stmt.runC]; apply $rule))

/-- **`beneficiaryWithdraw`** returns exactly in state 2 with a callee that takes the payment,
otherwise it reverts; it writes no storage and pays the whole balance. -/
theorem beneficiaryWithdraw_exact (σ : State RefundEscrow []) :
    let run := Prog.run σ (call_part% 2 releaseCall)
    let b := word σ.storage beneficiary
    ((∃ o, run = .ok o) ↔ readWord σ.storage phase = 2 ∧ accepts σ b σ.selfBalance = true) ∧
    ((¬ ∃ o, run = .ok o) → run = .error .revert) ∧
    ∀ o, run = .ok o → o.st.storage = σ.storage ∧ Moved σ o.st b σ.selfBalance := by
  intro run b
  have h := release_ends σ
  rw [← Prog.runR_eq] at h
  refine ⟨h.iff.1.trans ?_, h.iff.2, AfterC.run (J := quiet)
    (Q := fun t => t.storage = σ.storage ∧ Moved σ t b σ.selfBalance) ?_⟩
  · rw [Bool.and_eq_true, decide_eq_true_eq, canPay_balance]
  · step requireTrue; intro _
    step transferPaid; intro addr amt hb ha hp; cases ha
    obtain ⟨v, hv, e⟩ := evalRoot (σ := σ) (C := RefundEscrow) (name := "beneficiary") rfl
    cases hb.symm.trans hv; cases (Subtype.ext e : addr = b)
    exact .nil ⟨rfl, moved_pay (Int.le_refl _)⟩

/-- What `withdraw(k)` did, from `σ` to `τ`: `k`'s credit is cleared and paid, and the state,
`owner`, `beneficiary` and every other credit stay. -/
structure Refunded {Γ Δ : Ctx} (σ : State RefundEscrow Γ) (τ : State RefundEscrow Δ) (k : Word) :
    Prop where
  cleared : readWord τ.storage (deposits.cell k) = 0
  others : ∀ j, j ≠ k →
    readWord τ.storage (deposits.cell j) = readWord σ.storage (deposits.cell j)
  phase : readWord τ.storage phase = readWord σ.storage phase
  owner : readWord τ.storage owner = readWord σ.storage owner
  beneficiary : readWord τ.storage beneficiary = readWord σ.storage beneficiary
  moved : Moved σ τ k (deposits.entry σ.storage k)

/-- **`withdraw(payee)`** returns exactly when the owner calls it in state 1, the balance covers
the credit and the callee takes it, and otherwise reverts; what it did is `Refunded`. -/
theorem withdraw_exact (σ : State RefundEscrow [.val .uint]) :
    let run := Prog.run σ (call_part% 2 withdrawCall)
    let k : Word := σ.env.1
    let p := deposits.entry σ.storage k
    ((∃ o, run = .ok o) ↔ σ.tx.msgSender.val = readWord σ.storage owner ∧
      readWord σ.storage phase = 1 ∧ p.val ≤ σ.selfBalance.val ∧ accepts σ k p = true) ∧
    ((¬ ∃ o, run = .ok o) → run = .error .revert) ∧ ∀ o, run = .ok o → Refunded σ o.st k := by
  intro run k p
  have h := withdraw_body_ends σ
  rw [← Prog.runR_eq] at h
  refine ⟨h.iff.1.trans ?_, h.iff.2, AfterC.run (J := quiet) (Q := (Refunded σ · k)) ?_⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq]; exact Iff.rfl
  · step requireTrue; intro _
    step requireTrue; intro _
    step declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
    step assignVal; intro r v t hr hv hs; cases hr; cases hv
    step transferPaid; intro addr amt hr ha hp; cases hr; cases ha
    replace hs : σ.storage.save (deposits.cell k) (.prim ⟨0, rfl⟩) = some t := hs
    have hm := moved_pay (k := k) (of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1)
    refine .nil ⟨(read_save hs : readWord t _ = _), fun j hj => ?_,
      (phase_cell hs : readWord t _ = _),
      (read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs : readWord t _ = _),
      (read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs : readWord t _ = _), hm⟩
    refine (read_frame ?_ hs : readWord t _ = _)
    unfold SRef.labels
    change Theory.diverges [.root "deposits", .key ⟨.uint, k⟩] [.root "deposits", .key ⟨.uint, j⟩]
      = true
    simp [Theory.diverges, Ne.symm hj]

/-! ## The payments: total specifications -/

/-- A clause reads a `uint` state variable as its word. -/
theorem denote_var {Γ : Ctx} (σ : State RefundEscrow Γ) {n : Name}
    (h : RefundEscrow.rootType n = some (.prim .uint)) :
    Tm.denote σ (.app2 .find (.app0 .storage) (.app0 (.root n h))) =
      some (word σ.storage (.ofRoot n h)) := by
  have e : σ.storage.find (.ofRoot n h) = some (σ.storage.get h) := rfl
  refine congrArg some (Subtype.ext ?_)
  show (σ.storage.obs.word (.ref (.ofRoot n h))).val = readWord _ _
  unfold readWord; rw [e]
  cases hv : σ.storage.get h with
  | prim v => exact congrArg Subtype.val (Storage.obs_word_ref_some (e.trans (congrArg some hv)))

/-- `requires state == 2`, and the transfer of the whole balance returns. -/
def canRelease : Fml RefundEscrow [] :=
  cdlIn![]{ state == 2 ∧ ⟨ beneficiary.transfer(address(this).balance); ⟩ true }

theorem canRelease_iff (σ : State RefundEscrow []) : holds σ canRelease ↔
    readWord σ.storage phase = 2 ∧ accepts σ (word σ.storage beneficiary) σ.selfBalance = true := by
  obtain ⟨b, hb, e⟩ := evalRoot (σ := σ) (C := RefundEscrow) (name := "beneficiary") rfl
  cases (Subtype.ext e : b = word σ.storage beneficiary)
  refine and_congr ?_ ((transfer_returns_iff (amt := σ.selfBalance) hb rfl).trans ?_)
  · rw [holds_eq, denote_var]
    exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
  · rw [canPay_balance]

/-- `requires` the owner calls in state 1, and the transfer of the credit returns. -/
def canRefund : Fml RefundEscrow [.val .uint] :=
  cdlIn![uint se1]{ msg.sender == owner ∧ state == 1 ∧ ⟨ se1.transfer(deposits[se1]); ⟩ true }

theorem canRefund_iff (σ : State RefundEscrow [.val .uint]) :
    let p := deposits.entry σ.storage σ.env.1
    holds σ canRefund ↔ σ.tx.msgSender.val = readWord σ.storage owner ∧
      readWord σ.storage phase = 1 ∧ p.val ≤ σ.selfBalance.val ∧ accepts σ σ.env.1 p = true := by
  intro p
  refine and_congr ?_ (and_congr ?_ ((transfer_returns_iff rfl
    (MapSlot.evalEntry (C := RefundEscrow) (name := "deposits") rfl (.local .here))).trans ?_))
  · rw [holds_eq, denote_var]
    exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
  · rw [holds_eq, denote_var]
    exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
  · show (decide _ && _) = true ↔ _
    rw [Bool.and_eq_true, decide_eq_true_eq]; rfl

/-- `beneficiaryWithdraw` returns exactly in state 2 where the transfer of the whole balance does,
and otherwise reverts. The state stays 2 and the balance is then `0`, unless the beneficiary is
the contract, whose ledger entry then stays; `owner`, `beneficiary`, every credit and every other
ledger entry are kept. -/
theorem beneficiaryWithdraw_total :
    TotalSpec (call_part% 1 releaseCall) (call_part% 2 releaseCall) canRelease
      cdlIn![old, oldNet]{ (beneficiary != this → selfBalance = 0) ∧ find(storage, state) = 2 ∧
        (beneficiary == this → net(beneficiary) = net(oldNet, beneficiary)) }
      cdlIn![old, oldNet]{ find(storage, owner) = find(old, owner) ∧
        find(storage, beneficiary) = find(old, beneficiary) ∧
          (∀ uint k; find(storage, deposits[k]) = find(old, deposits[k])) ∧
            (∀ uint k; (k != beneficiary → net(k) = net(oldNet, k))) } := by
  have hb : FunContract (call_part% 1 releaseCall) (call_part% 2 releaseCall) canRelease
      cdlIn![old, oldNet]{ (find(storage, state) = 2 ∧
        (beneficiary == this → net(beneficiary) = net(oldNet, beneficiary))) ∧
        find(storage, owner) = find(old, owner) ∧
        find(storage, beneficiary) = find(old, beneficiary) ∧
          (∀ uint k; find(storage, deposits[k]) = find(old, deposits[k])) ∧
            (∀ uint k; (k != beneficiary → net(k) = net(oldNet, k))) } .box := by
    refine FunContract.ofValid' (args := call_part% 0 releaseCall) ?_
    unfold canRelease; sol_symex; sol_close
  refine total_of_box (fun σ hσ => ?_)
    (fun σ hσ => (beneficiaryWithdraw_exact σ).1.2 ((canRelease_iff σ).1 hσ))
    (fun σ hσ => ⟨.revert, (beneficiaryWithdraw_exact σ).2.1 fun h =>
      hσ ((canRelease_iff σ).2 ((beneficiaryWithdraw_exact σ).1.1 h)), .inl rfl⟩)
  obtain ⟨o, ho⟩ := (beneficiaryWithdraw_exact σ).1.2 ((canRelease_iff σ).1 hσ)
  have h := hb σ hσ
  obtain ⟨hs, ht, hm, _⟩ := (beneficiaryWithdraw_exact σ).2.2 o ho
  change Modality.afterRunTR _ _ ((Prog.run σ _).map _) at h ⊢
  rw [ho] at h ⊢
  refine ⟨⟨⟨fun hne => ?_, h.1.1⟩, h.1.2⟩, nofun⟩
  rw [if_neg fun e => hne ?_, Int.sub_self] at hm
  · exact congrArg some (Subtype.ext hm)
  · rw [holds_eq, denote_var]
    show some (word o.st.storage beneficiary) = some o.st.tx.selfAddress
    rw [hs, ht, e]

/-- `withdraw(payee)` returns exactly when the owner calls it in state 1 and the transfer of the
credit returns, and otherwise reverts. The credit is then `0`, and `payee`'s ledger entry falls by
it, or stays when `payee` is the contract; the state, `owner`, `beneficiary` and every other credit
and ledger entry are kept. -/
theorem withdraw_total :
    TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall) canRefund
      cdlIn![uint se1, old, oldNet]{ find(storage, state) = 1 ∧ find(storage, deposits[se1]) = 0 ∧
        (se1 != this → net(se1) = net(oldNet, se1) - find(old, deposits[se1])) ∧
          (se1 == this → net(se1) = net(oldNet, se1)) }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = find(old, owner) ∧
        find(storage, beneficiary) = find(old, beneficiary) ∧
          (∀ uint k; (k != se1 → find(storage, deposits[k]) = find(old, deposits[k]) ∧
            net(k) = net(oldNet, k))) } := by
  refine total_of_box (FunContract.ofValid' (args := call_part% 0 withdrawCall) ?_)
    (fun σ hσ => (withdraw_exact σ).1.2 ((canRefund_iff σ).1 hσ))
    (fun σ hσ => ⟨.revert, (withdraw_exact σ).2.1 fun h =>
      hσ ((canRefund_iff σ).2 ((withdraw_exact σ).1.1 h)), .inl rfl⟩)
  unfold canRefund; sol_symex; sol_close

/-! ### The callee's answer is needed -/

/-- State `n`, owner `1`, `5` recorded for `7`; the contract `9` holds `5`, and its external calls
end as `ext` says. -/
def called (n : Word) (ext : List (Semantics.ExtKey × Semantics.ExtResult)) :
    State RefundEscrow [.val .uint] :=
  { storage := book ⟨1, rfl⟩ n, H := [], heap := Heap.empty, env := (⟨7, rfl⟩, ()),
    selfBalance := ⟨5, rfl⟩, tx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩, ext } }

/-- `requires state == 2` makes no total specification of `beneficiaryWithdraw`: it reads the same
in two states that differ in `TTx.ext` alone, and in one of them the callee refuses. -/
theorem beneficiaryWithdraw_not_total (ens frame) :
    ¬ TotalSpec (call_part% 1 releaseCall) (call_part% 2 releaseCall) cdlIn![]{ state == 2 }
      ens frame := by
  refine not_total_of_same_requires (σ := (called ⟨2, rfl⟩ []).withEnv ())
    (τ := (called ⟨2, rfl⟩ [(sendKey ⟨0, rfl⟩ ⟨5, rfl⟩, .other [])]).withEnv ()) Iff.rfl
    ((beneficiaryWithdraw_exact _).1.2 (by decide +kernel))
    ((beneficiaryWithdraw_exact _).2.1 fun h =>
      absurd ((beneficiaryWithdraw_exact _).1.1 h) (by decide +kernel))

/-- The same for `withdraw`, its `requires` the success condition but for the callee's answer. -/
theorem withdraw_not_total (ens frame) :
    ¬ TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall)
      cdlIn![uint se1]{ msg.sender == owner ∧ state == 1 ∧ deposits[se1] <= selfBalance }
      ens frame := by
  refine not_total_of_same_requires (σ := called ⟨1, rfl⟩ [])
    (τ := called ⟨1, rfl⟩ [(sendKey ⟨7, rfl⟩ ⟨5, rfl⟩, .other [])]) Iff.rfl
    ((withdraw_exact _).1.2 (by decide +kernel))
    ((withdraw_exact _).2.1 fun h => absurd ((withdraw_exact _).1.1 h) (by decide +kernel))

/-! ## The port's open obligation -/

/-- The port's `beneficiaryWithdraw_obligation` is provable. `sol_prove` leaves one leaf, which
`sol_close` does not close: after `pay(beneficiary, selfBalance)`, `selfBalance = 0` unless the
beneficiary is the contract. It is read off `State.pay` here. -/
theorem beneficiaryWithdraw_spec : ⊢ beneficiaryWithdraw_obligation := by
  sol_prove
  sol_leaf
  sol_close_unwrap_th; intro σ; sol_close_eval; sol_close_landed
  intro _ _ _ _ _ _ _ _ _ x₁ x₂ x₃ hs x₄ x₅ _ _ _ x₆ _ _ _ _
  refine ⟨hs, fun hne => ?_⟩
  have e : x₆.val.glob = σ.glob := x₆.glob_eq.trans (x₅.glob_eq.trans (x₄.glob_eq.trans
    (x₃.glob_eq.trans (x₂.glob_eq.trans x₁.glob_eq))))
  have hb : x₆.val.selfBalance = σ.selfBalance := congrArg (·.selfBalance) e
  have ht : x₆.val.tx = σ.tx := congrArg (·.tx) e
  unfold State.pay
  dsimp only
  rw [hb, ht, if_neg hne, Int.sub_self]; rfl

/-! ## One call after another -/

/-- **After `close` no refund succeeds**: `withdraw` reverts from every state with the storage
`close` left, whoever calls, for any payee. -/
theorem no_refund_after_close {σ : State RefundEscrow _} {o}
    (run : Prog.run σ sumCall[RefundEscrow]{ close } = .ok o) (τ : State RefundEscrow _)
    (next : τ.storage = o.st.storage) :
    Prog.run τ (call_part% 2 withdrawCall) = .error .revert := by
  have h : readWord o.st.storage phase = 2 := (close_exact quiet σ).run o run
  refine (withdraw_exact τ).2.1 fun hr => ?_
  have := ((withdraw_exact τ).1.1 hr).2.1
  rw [next] at this; omega

/-- **After `enableRefunds` no `beneficiaryWithdraw` succeeds**, likewise. -/
theorem no_release_after_enableRefunds {σ : State RefundEscrow _} {o}
    (run : Prog.run σ sumCall[RefundEscrow]{ enableRefunds } = .ok o) (τ : State RefundEscrow _)
    (next : τ.storage = o.st.storage) :
    Prog.run τ (call_part% 2 releaseCall) = .error .revert := by
  have h := ((enableRefunds_exact quiet σ).run o run).1
  refine (beneficiaryWithdraw_exact τ).2.1 fun hr => ?_
  have := ((beneficiaryWithdraw_exact τ).1.1 hr).1
  rw [next] at this; omega

/-- Uses every result above, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @close_total; have := @enableRefunds_total; have := @deposit_total
  have := @deposit_not_total_without_state; have := @beneficiaryWithdraw_exact
  have := @withdraw_exact; have := @beneficiaryWithdraw_total; have := @withdraw_total
  have := @beneficiaryWithdraw_not_total; have := @withdraw_not_total
  have := @beneficiaryWithdraw_spec; have := @no_refund_after_close
  have := @no_release_after_enableRefunds; trivial
/-- info: 'Solidity.Examples.TotalSpecs.RefundEscrow.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned

end Solidity.Examples.TotalSpecs.RefundEscrow
