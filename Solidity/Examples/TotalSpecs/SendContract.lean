import Solidity.Calculus.PaymentConditions
import Solidity.Examples.TotalSpecs.Support
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.Benchmark.SolkeyBench.SendContract

/-!
# `becomeRichest`, totally specified

`becomeRichest_total` is a `TotalSpec` of the unchanged port
`Benchmark/SolkeyBench/SendContract.lean`: where `msg.value > mostSent` and the transfer to the old
richest account succeeds, the call returns with the new `richest` and `mostSent` and the payment
booked; otherwise it reverts. The second condition is the formula `⟨ richest.transfer(msg.value); ⟩ true`.
The rules close a diamond over a transfer to `false` (`LeanTaclet.transferDiamond`), so both halves
are proved from the run (`run_ok`, `run_revert`), not by `sol_symex`.

**The credit on entry.** A `TotalSpec` speaks of the body from any frame, where nothing says that
`msg.value` was credited, so a transfer can lack funds (`funds_needed`). A transaction credits
`msg.value` before the body runs: the transfer is always funded (`credit_covers`) and fails only if
the recipient refuses (`enter_canPay_iff`).

**The ledger**, from the world before the transaction to the one after it: `ledger` for every
account, and by cases `distinct`, `same`, `old_is_contract`; `funds` for the contract's balance.

**Outside these theorems.** `Prog.run` runs no recipient code. That a recipient refuses is a reply of
the transaction's oracle (`RecipientAccepts`), and the call then reverts. Which recipients refuse, and
that one that always does keeps its place for ever (the weakness of the source), is not stated.
In `ExecP J` with `J.pay` set the recipient may call back; `callback` says what a run
that returns did, under its premise `callee`.

`becomeRichest_proved` derives the port's `becomeRichest_obligation`, which the port records as unknown.
-/

namespace Solidity.Examples.TotalSpecs.SendContract
open MappingSum Lifetime PaymentConditions
open Solidity.Examples.Benchmark.SolkeyBench.SendContract
open SumInvariants.FeeOnTransfer (word read_root read_ok)
open scoped Scoped
local instance : InContract := ⟨SendContract⟩
attribute [local semireducible] Path.append Path.index

/-- A call, for its body. -/
def call : Fml SendContract [] := dl!{ [ becomeRichest(); ] true }
/-- The body of `becomeRichest`. -/
abbrev body : Prog SendContract [] [] := call_part% 2 call
/-- `richest`. -/ abbrev richest : SRef SendContract (.prim .uint) := .ofRoot "richest" rfl
/-- `mostSent`. -/ abbrev mostSent : SRef SendContract (.prim .uint) := .ofRoot "mostSent" rfl
variable {Γ : Ctx}
/-- The richest account of a state. -/
abbrev old (σ : State SendContract Γ) : Word := word σ.storage richest
/-- **The success condition**: the bid is above `mostSent` and the transfer succeeds. -/
def Pays (σ : State SendContract []) : Prop :=
  readWord σ.storage mostSent < σ.tx.msgValue.1 ∧ σ.canPay (old σ) σ.tx.msgValue = true
/-- `net(a)`. -/
abbrev entry (n : Ledger) (a : Word) : Int := (Semantics.lookupBy a n).getD 0

/-! ## The run -/
theorem read_eval {name : Name} (h : SendContract.rootType name = some (.prim .uint))
    (σ : State SendContract Γ) :
    (Val.read (Loc.root name h) : Val SendContract Γ .uint).evalT σ =
      .ok (word σ.storage (.ofRoot name h)) :=
  read_ok rfl rfl

theorem save_some {name : Name} (h : SendContract.rootType name = some (.prim .uint))
    (s : Storage SendContract) (v : Word) : ∃ t, s.save (.ofRoot name h) (.prim v) = some t :=
  Storage.save_of_find (show s.find (.ofRoot name h) = some (s.get h) from rfl) _

theorem gate_eval {ha hq} (σ : State SendContract Γ) :
    (.binop .le ha hq (.simple (.env .msgValue rfl)) (.read (.root "mostSent" rfl)) :
      Val SendContract Γ .bool).evalT σ =
      .ok (decide (σ.tx.msgValue.1 ≤ readWord σ.storage mostSent) : Bool) := by
  show ((Val.read (.root "mostSent" rfl) : Val SendContract Γ .uint).evalT σ >>= fun y =>
    hq ▸ TRes.ofOpt (BinOp.le.evalT ha σ.tx.msgValue y)) = _
  rw [read_eval]; rfl

/-- `if (msg.value <= mostSent) { revert(); }`. -/
abbrev gate : Stmt SendContract Γ Γ :=
  .ite (.binop .le rfl rfl (.simple (.env .msgValue rfl)) (.read (.root "mostSent" rfl)))
    (.cons .revert .nil) .nil
theorem gate_ok {σ : State SendContract Γ} (h : readWord σ.storage mostSent < σ.tx.msgValue.1) :
    (gate (Γ := Γ)).run σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  show (Val.evalT σ _ >>= _) = _
  rw [gate_eval, ok_bind, decide_eq_false (Int.not_le.2 h)]; rfl

theorem gate_revert {σ : State SendContract Γ} (h : ¬ readWord σ.storage mostSent < σ.tx.msgValue.1) :
    (gate (Γ := Γ)).run σ = .error .revert := by
  show (Val.evalT σ _ >>= _) = _
  rw [gate_eval, ok_bind, decide_eq_true (Int.not_lt.1 h)]; rfl

theorem assign_ok {name : Name} (h : SendContract.rootType name = some (.prim .uint))
    {σ : State SendContract Γ} {e : Simple SendContract Γ .uint} {t : Storage SendContract}
    (hs : σ.storage.save (.ofRoot name h) (.prim (e.evalT σ)) = some t) :
    (Stmt.assign (.root name h) (.val (.simple e))).run σ =
      .ok ⟨σ.withStorage t, List.prefix_refl _⟩ := by
  show TRun.assign _ _ σ = _
  unfold TRun.assign
  rw [show Src.valueT σ (.val (.simple e)) = .ok (.prim (e.evalT σ)) from rfl, ok_bind,
    show Loc.resolveT σ (.root name h) = .ok (.ofRoot name h) from rfl, ok_bind,
    show σ.storage.write (.ofRoot name h) (.prim (e.evalT σ)) = some t from hs]
  rfl

theorem transfer_eval (σ : State SendContract Γ) :
    TRun.transfer (.read (.root "richest" rfl)) (.simple (.env .msgValue rfl)) σ =
      if σ.canPay (old σ) σ.tx.msgValue then
        .ok ⟨σ.pay (old σ) σ.tx.msgValue.1, List.prefix_refl _⟩ else .error .revert := by
  show (Val.evalT σ _ >>= _) = _
  rw [read_eval]; rfl

/-- **The success half**: the payment is booked, then the two variables are written. -/
theorem run_ok {σ : State SendContract []} (h : Pays σ) : ∃ s₁ s₂,
    σ.storage.save richest (.prim σ.tx.msgSender) = some s₁ ∧
    s₁.save mostSent (.prim σ.tx.msgValue) = some s₂ ∧
    Prog.run σ body =
      .ok ⟨(σ.pay (old σ) σ.tx.msgValue.1).withStorage s₂, List.prefix_refl _⟩ := by
  obtain ⟨s₁, h₁⟩ := save_some (name := "richest") rfl σ.storage σ.tx.msgSender
  obtain ⟨s₂, h₂⟩ := save_some (name := "mostSent") rfl s₁ σ.tx.msgValue
  refine ⟨s₁, s₂, h₁, h₂, ?_⟩
  have e₂ : (Stmt.transfer (.read (.root "richest" rfl)) (.simple (.env .msgValue rfl))).run σ =
      .ok ⟨σ.pay (old σ) σ.tx.msgValue.1, List.prefix_refl _⟩ := (transfer_eval σ).trans (if_pos h.2)
  have e₃ := assign_ok (σ := σ.pay (old σ) σ.tx.msgValue.1) (e := .env .msgSender rfl) rfl h₁
  have e₄ := assign_ok (σ := (σ.pay (old σ) σ.tx.msgValue.1).withStorage s₁)
    (e := .env .msgValue rfl) rfl h₂
  rw [Prog.run_cons_ok (gate_ok h.1), Prog.run_cons_ok e₂, Prog.run_cons_ok e₃,
    Prog.run_cons_ok e₄]
  rfl

/-- **The reverting half.** -/
theorem run_revert {σ : State SendContract []} (h : ¬ Pays σ) :
    Prog.run σ body = .error .revert := by
  by_cases hv : readWord σ.storage mostSent < σ.tx.msgValue.1
  · exact (Prog.run_cons_ok (o := ⟨σ, List.prefix_refl _⟩) (gate_ok hv)).trans
      (congrArg (Except.map _) (TRun.seq_err (e := .revert)
        ((transfer_eval σ).trans (if_neg fun hc => h ⟨hv, hc⟩))))
  · exact TRun.seq_err (gate_revert hv)

/-- A payment debits the payee's entry, unless the payee is the contract. -/
theorem pay_entry (σ : State SendContract Γ) (r v a : Word) : entry (σ.pay r v.1).net a =
    entry σ.net a - if a = r ∧ r ≠ σ.tx.selfAddress then v.1 else 0 := by
  unfold State.pay; dsimp only
  by_cases hs : r = σ.tx.selfAddress
  · rw [if_pos (congrArg Subtype.val hs), if_neg fun h => h.2 hs]; omega
  · rw [if_neg fun h => hs (Subtype.ext h)]
    refine (Decide.lookupBy_setBy_getD ..).trans ?_
    by_cases ha : a = r
    · rw [if_pos ha, if_pos ⟨ha, hs⟩, ha]
    · rw [if_neg ha, if_neg fun h => ha h.1]; exact (Int.sub_zero _).symm

/-- What a run that returns did. -/
theorem run_effects {σ : State SendContract []} {o} (h : Prog.run σ body = .ok o) :
    Pays σ ∧ readWord o.st.storage richest = σ.tx.msgSender.1 ∧
      readWord o.st.storage mostSent = σ.tx.msgValue.1 ∧
      o.st.net = (σ.pay (old σ) σ.tx.msgValue.1).net ∧
      o.st.selfBalance = (σ.pay (old σ) σ.tx.msgValue.1).selfBalance ∧ o.st.tx = σ.tx := by
  by_cases hp : Pays σ
  · obtain ⟨s₁, s₂, h₁, h₂, e⟩ := run_ok hp
    rw [e] at h; cases h
    exact ⟨hp, (read_root (by decide) h₂).trans (read_save h₁), read_save h₂, rfl, rfl, rfl⟩
  · rw [run_revert hp] at h; cases h

/-- **The exact success condition**, from every state. -/
theorem run_iff (σ : State SendContract []) : ((∃ o, Prog.run σ body = .ok o) ↔ Pays σ) ∧
    ((¬ ∃ o, Prog.run σ body = .ok o) → Prog.run σ body = .error .revert) :=
  ⟨⟨fun ⟨_, h⟩ => (run_effects h).1, fun h => let ⟨_, _, _, _, e⟩ := run_ok h; ⟨_, e⟩⟩,
    fun hn => run_revert fun h => let ⟨_, _, _, _, e⟩ := run_ok h; hn ⟨_, e⟩⟩

/-! ## The specification -/
/-- The bid is above the highest one. -/
def higher : Fml SendContract [] := cdlIn![]{ msg.value > mostSent }
/-- The transfer succeeds. -/
def paid : Fml SendContract [] := cdlIn![]{ ⟨ richest.transfer(msg.value); ⟩ true }
/-- The new values, and the debit of the old richest account unless it is the contract. -/
def ens : Fml SendContract [.oldNet, .old] := cdlIn![old, oldNet]{
  (find(storage, richest) = msg.sender ∧ find(storage, mostSent) = msg.value) ∧
  (¬ find(old, richest) = this →
    net(find(old, richest)) = net(oldNet, find(old, richest)) - msg.value) }
/-- No other ledger entry changes, and none does if the old richest account is the contract.
The contract has no third state variable. -/
def frame : Fml SendContract [.oldNet, .old] := cdlIn![old, oldNet]{
  (∀ uint a; (¬ a = find(old, richest) → net(a) = net(oldNet, a))) ∧
  (find(old, richest) = this → net(this) = net(oldNet, this)) }

theorem obs_word {name : Name} (h : SendContract.rootType name = some (.prim .uint))
    (s : Storage SendContract) : s.obs.word (.ref (.ofRoot name h)) = word s (.ofRoot name h) := by
  have e : s.find (.ofRoot name h) = some (s.get h) := rfl
  apply Subtype.ext
  show _ = readWord s _; unfold readWord; rw [Decide.obs_word_ref_find, e]
  cases s.get h; rfl

theorem holds_higher (σ : State SendContract []) :
    holds σ higher ↔ readWord σ.storage mostSent < σ.tx.msgValue.1 := by
  show (some (decide ((σ.storage.obs.word (.ref mostSent)).1 < σ.tx.msgValue.1)) = some true) ↔ _
  rw [obs_word]; simp; rfl

theorem holds_paid (σ : State SendContract []) :
    holds σ paid ↔ σ.canPay (old σ) σ.tx.msgValue = true := by
  refine (holds_modal_iff ..).trans ?_
  show Modality.diamond.afterRunTR _
    (Except.bind ((TRun.seq (TRun.transfer _ _) TRun.nil σ).map _) _) ↔ _
  unfold TRun.seq
  rw [transfer_eval]
  cases σ.canPay (old σ) σ.tx.msgValue with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨trivial, nofun⟩⟩
  | false => exact ⟨fun h => (nomatch h.1), nofun⟩

/-- **The total specification.** -/
theorem becomeRichest_total :
    TotalSpec (CallRet.none (Γ := Γ)) body (.and higher paid) ens frame := by
  have pays (σ : State SendContract []) : holds σ (.and higher paid) ↔ Pays σ :=
    and_congr (holds_higher σ) (holds_paid σ)
  refine ⟨fun σ hq => ?_, fun σ hq => ⟨_, run_revert fun h => hq ((pays σ).2 h), .inl rfl⟩⟩
  obtain ⟨s₁, s₂, h₁, h₂, e⟩ := run_ok ((pays σ).1 hq)
  have eff := run_effects e
  show Modality.diamond.afterRunTR _ ((Prog.run σ body).map _)
  rw [e]
  refine ⟨?_, nofun⟩
  have net (a : Word) := pay_entry σ (old σ) σ.tx.msgValue a
  refine ⟨⟨⟨?_, ?_⟩, fun h => ?_⟩, fun a h => ?_, fun h => ?_⟩
  · show some (s₂.obs.word (.ref richest)) = some σ.tx.msgSender
    rw [obs_word]; exact congrArg some (Subtype.ext eff.2.1)
  · show some (s₂.obs.word (.ref mostSent)) = some σ.tx.msgValue
    rw [obs_word]; exact congrArg some (Subtype.ext eff.2.2.1)
  · change ¬ some (σ.storage.obs.word (.ref richest)) = some σ.tx.selfAddress at h
    show some (decide (entry (σ.pay (old σ) σ.tx.msgValue.1).net (σ.storage.obs.word (.ref richest)) =
      entry σ.net (σ.storage.obs.word (.ref richest)) - σ.tx.msgValue.1)) = some true
    rw [obs_word] at h ⊢
    rw [net, if_pos ⟨rfl, fun e => h (congrArg some e)⟩, decide_eq_true rfl]
  · change ¬ some a = some (σ.storage.obs.word (.ref richest)) at h
    show some (decide (entry (σ.pay (old σ) σ.tx.msgValue.1).net a = entry σ.net a)) = some true
    rw [obs_word] at h
    rw [net, if_neg fun e => h (congrArg some e.1), Int.sub_zero, decide_eq_true rfl]
  · change some (σ.storage.obs.word (.ref richest)) = some σ.tx.selfAddress at h
    show some (decide (entry (σ.pay (old σ) σ.tx.msgValue.1).net σ.tx.selfAddress =
      entry σ.net σ.tx.selfAddress)) = some true
    rw [obs_word] at h
    rw [net, if_neg fun e => e.2 (Option.some.inj h), Int.sub_zero, decide_eq_true rfl]

/-! ## The credit on entry -/
section World
variable {s t : World SendContract} {tx : TTx} {σ : State SendContract []}

/-- **The credit is available to the transfer in the same call.** -/
theorem credit_covers (h : s.enter tx = .ok σ) : σ.tx.msgValue.1 ≤ σ.selfBalance.1 := by
  obtain ⟨b, hb, rfl⟩ := World.enter_ok h
  have := (word_bounds s.balance).1
  show tx.msgValue.1 ≤ b.1; omega

/-- **In a transaction the transfer fails only if the recipient refuses.** -/
theorem enter_canPay_iff (h : s.enter tx = .ok σ) :
    σ.canPay (old σ) σ.tx.msgValue = true ↔ RecipientAccepts σ (old σ) σ.tx.msgValue :=
  (canPay_iff ..).trans (and_iff_right (credit_covers h))

/-- When the body returns, in a transaction. -/
theorem enter_commits_iff (h : s.enter tx = .ok σ) : (∃ o, Prog.run σ body = .ok o) ↔
    readWord σ.storage mostSent < σ.tx.msgValue.1 ∧ RecipientAccepts σ (old σ) σ.tx.msgValue :=
  (run_iff σ).1.trans (and_congr_right fun _ => enter_canPay_iff h)

/-- The richest account before the transaction, as the body reads it. -/
abbrev previous (s : World SendContract) : Word := word (Storage.resetTransient s.storage) richest

/-- The credit in the ledger. -/
theorem booked_entry (s : World SendContract) (tx : TTx) (a : Word) : entry (s.booked tx) a =
    entry s.net a + if a = tx.msgSender then tx.msgValue.1 else 0 := by
  unfold World.booked
  by_cases hz : tx.msgValue.1 = 0
  · rw [if_pos hz, hz]; split <;> omega
  · rw [if_neg hz]
    refine (Decide.lookupBy_setBy_getD ..).trans ?_
    by_cases ha : a = tx.msgSender
    · rw [if_pos ha, if_pos ha, ha]
    · rw [if_neg ha, if_neg ha]; exact (Int.add_zero _).symm

/-- **Every entry after a transaction**: the caller is credited, the old richest account debited. -/
theorem ledger (h : Transacts s tx body t) (a : Word) : entry t.net a =
    entry s.net a + (if a = tx.msgSender then tx.msgValue.1 else 0) -
      if a = previous s ∧ previous s ≠ tx.selfAddress then tx.msgValue.1 else 0 := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := World.enter_ok he
  have eff := run_effects hr
  show entry o.st.net a = _
  rw [eff.2.2.2.1, pay_entry]
  exact congrArg (· - _) (booked_entry s tx a)

/-- Distinct accounts: the old richest gets `msg.value`, the caller has paid it. -/
theorem distinct (h : Transacts s tx body t) (ne : previous s ≠ tx.msgSender)
    (other : previous s ≠ tx.selfAddress) :
    entry t.net (previous s) = entry s.net (previous s) - tx.msgValue.1 ∧
      entry t.net tx.msgSender = entry s.net tx.msgSender + tx.msgValue.1 := by
  rw [ledger h, ledger h, if_neg ne, if_pos ⟨rfl, other⟩, if_pos rfl, if_neg fun e => ne e.1.symm]
  omega

/-- The caller is the old richest account: it gets back what it paid. -/
theorem same (h : Transacts s tx body t) (eq : previous s = tx.msgSender)
    (other : previous s ≠ tx.selfAddress) :
    entry t.net tx.msgSender = entry s.net tx.msgSender := by
  rw [ledger h, if_pos rfl, if_pos ⟨eq.symm, other⟩]; omega

/-- The old richest account is the contract: its entry stays, the caller has paid.
`ne` holds of every transaction the world accepts (`accepted_sender`). -/
theorem old_is_contract (h : Transacts s tx body t) (own : previous s = tx.selfAddress)
    (ne : tx.msgSender ≠ tx.selfAddress) :
    entry t.net (previous s) = entry s.net (previous s) ∧
      entry t.net tx.msgSender = entry s.net tx.msgSender + tx.msgValue.1 := by
  rw [ledger h, ledger h, if_neg (own ▸ ne.symm), if_neg fun e => e.2 own, if_pos rfl,
    if_neg fun e => e.2 own]
  omega

/-- The contract keeps nothing of the payment, unless it is itself the old richest account. -/
theorem funds (h : Transacts s tx body t) : t.balance.1 =
    if previous s = tx.selfAddress then s.balance.1 + tx.msgValue.1 else s.balance.1 := by
  obtain ⟨σ, e, o, he, hr, rfl⟩ := h
  have hc := credit_covers he
  obtain ⟨b, hb, rfl⟩ := World.enter_ok he
  have eff := run_effects hr
  show o.st.selfBalance.1 = _
  rw [eff.2.2.2.2.1]
  refine (pay_balance hc).trans ?_
  show (if previous s = tx.selfAddress then b.1 else b.1 - tx.msgValue.1) = _
  rw [hb]; split <;> omega
end World

/-! ## The port's obligation -/
/-- The port's obligation; `sol_leaf; sol_close` closes what `sol_prove` leaves. -/
theorem becomeRichest_proved : ⊢ becomeRichest_obligation := by
  unfold becomeRichest_obligation
  sol_prove
  all_goals (sol_leaf; sol_close)

/-! ## Controls -/
/-- A `requires` that holds where the call reverts gives no total specification. -/
theorem not_total {req : Fml SendContract []} (σ : State SendContract []) (hq : holds σ req)
    (h : ¬ Pays σ) (e f) : ¬ TotalSpec (CallRet.none (Γ := Γ)) body req e f :=
  TotalSpec.not_of_reverts σ hq ⟨_, run_revert h, .inl rfl⟩

/-- One wei. -/ abbrev one : Word := ⟨1, rfl⟩
/-- Account `1` calls the contract at `9` with `v`. -/
abbrev bid (v : Word) : TTx := { msgSender := one, selfAddress := ⟨9, rfl⟩, msgValue := v }
/-- No bid yet (the richest account is `0`), no value sent. -/
abbrev start : State SendContract [] := { State.init _ with tx := bid ⟨0, rfl⟩ }
/-- One wei sent and not credited. -/
abbrev unfunded : State SendContract [] := { State.init _ with tx := bid one }
/-- One wei sent and credited; the richest account, `0`, refuses it. -/
abbrev refused : State SendContract [] := { State.init _ with
  selfBalance := one, tx := { bid one with ext := [(sendKey ⟨0, rfl⟩ one, .error [])] } }

/-- **Without the condition on `mostSent`** no total specification holds: at `start` the transfer of
`0` succeeds and the call reverts. -/
theorem threshold_needed (e f) : ¬ TotalSpec (CallRet.none (Γ := Γ)) body paid e f :=
  not_total start ((holds_paid _).2 (by decide +kernel)) (fun h => absurd h.1 (by decide +kernel)) e f
/-- Without the condition on the transfer, neither: from `unfunded` the call reverts. -/
theorem funds_needed (e f) : ¬ TotalSpec (CallRet.none (Γ := Γ)) body higher e f :=
  not_total unfunded ((holds_higher _).2 (by decide +kernel)) (fun h => absurd h.2 (by decide +kernel)) e f
/-- `msg.value <= address(this).balance`. -/
def funded : Fml SendContract [] := cdlIn![]{ msg.value <= address(this).balance }
/-- Funds are not enough in its place: in `refused` the recipient refuses. -/
theorem acceptance_needed (e f) :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) body (.and higher funded) e f := by
  have hq : holds refused (.and higher funded) := ⟨(holds_higher _).2 (by decide +kernel), rfl⟩
  exact not_total refused hq (fun h => absurd h.2 (by decide +kernel)) e f
/-- The world after the deployment at `9` without value, before any bid. -/
abbrev fresh : World SendContract := ⟨(State.init _).storage, [], ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩
/-- A first bid of one wei is accepted and commits, its three accounts distinct: the premises of
`distinct` can hold. -/
theorem first_bid : fresh.accepts (bid one) ∧ previous fresh ≠ one ∧
    previous fresh ≠ (bid one).selfAddress ∧ ∃ t, Transacts fresh (bid one) body t := by
  refine ⟨⟨rfl, by decide, by decide⟩, by decide +kernel, by decide +kernel, ?_⟩
  have hp : Pays { State.init _ with selfBalance := one, tx := bid one, net := [(one, 1)] } := by
    unfold Pays; decide +kernel
  obtain ⟨_, _, _, _, e⟩ := run_ok hp
  exact ⟨_, _, (), _, rfl, e, rfl⟩

/-! ## With callbacks -/
/-- The recipient may call back at the transfer. `callee`: control leaves and returns with the ledger
as the payment left it (`J` says exactly this; no callback changes the transaction `g.tx`). Then every
run that returns has the same effects on `richest`, `mostSent` and the ledger. The storage and the
balance may be any on return: both variables are written after it. The premise excludes a recipient
that moves the ledger, for instance by a bid of its own, and which runs return is not stated. -/
theorem callback {J : StateInv SendContract} {σ : State SendContract []}
    (callee : ∀ g, J.holds g ↔ g.net = (σ.pay (old σ) σ.tx.msgValue.1).net ∧ g.tx = σ.tx) :
    AfterC J σ body fun t => readWord t.storage richest = σ.tx.msgSender.1 ∧
      readWord t.storage mostSent = σ.tx.msgValue.1 ∧
      t.net = (σ.pay (old σ) σ.tx.msgValue.1).net := by
  refine AfterC.cons fun o he => ?_
  rw [Stmt.eq_run J gate rfl he]
  by_cases hv : readWord σ.storage mostSent < σ.tx.msgValue.1
  case neg => rw [gate_revert hv]; trivial
  rw [gate_ok hv]
  show AfterC J σ _ _
  refine AfterC.transfer (fun o hr => ?_) fun u hu => ?_
  · rw [transfer_eval] at hr
    split at hr <;> cases hr
    exact (callee _).2 ⟨rfl, rfl⟩
  · obtain ⟨hn, ht⟩ := (callee _).1 hu
    change u.net = _ at hn
    change u.tx = _ at ht
    refine AfterC.det rfl (assignVal fun r v s₁ hr hv h₁ => ?_)
    cases hr; cases hv
    refine AfterC.det rfl (assignVal fun r v s₂ hr hv h₂ => ?_)
    cases hr; cases hv
    refine AfterC.nil ⟨(read_root (by decide) h₂).trans ((read_save h₁).trans ?_),
      (read_save h₂).trans ?_, hn⟩
    · show u.tx.msgSender.1 = _; rw [ht]
    · show u.tx.msgValue.1 = _; rw [ht]

/-- info: 'Solidity.Examples.TotalSpecs.SendContract.becomeRichest_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms becomeRichest_total
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_iff
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.enter_commits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms enter_commits_iff
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ledger
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms distinct
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms same
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.old_is_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms old_is_contract
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.funds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms funds
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.becomeRichest_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms becomeRichest_proved
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.threshold_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms threshold_needed
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.funds_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms funds_needed
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.acceptance_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptance_needed
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.first_bid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms first_bid
/-- info: 'Solidity.Examples.TotalSpecs.SendContract.callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callback
end Solidity.Examples.TotalSpecs.SendContract
