import Solidity.Examples.Benchmark.Defi.Escrow
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.TotalSpecs.Support

/-!
# Escrow: when `deposit` and `withdraw` return, and what they leave

For the port `Benchmark/Defi/Escrow.lean`, unchanged.

* `deposit_total`, `depositsOf_total`: total specifications.
* `withdraw_run`: the run of `withdraw(payee);` as one equation. From it `withdraw_returns_iff`
  (the owner calls, the contract holds the credit, the payee accepts it), `withdraw_reverts`
  (otherwise a revert without data) and `withdraw_effect` (credit, other credits, ledger, funds,
  with the payment to the contract itself as its own case).
* `withdraw_revertSpec`, `withdraw_not_total`: with `requires` the owner and the funds, the
  exceptional half holds, but there is no total specification, for any `ensures`: a payee can
  refuse the payment (`State.canPay`), and this `requires` does not exclude that.
* `second_pays_zero`: a later withdrawal for the same payee, from the storage the first left,
  pays 0.
* Controls: `unfunded_reverts`, `unfunded_keeps_credit`, `funded_twice`.

A transfer is the model's (`TRun.transfer`): the payee's code changes nothing, as in `Prog.run`.
Whether the funds cover all credits is not treated here.
-/

namespace Solidity.Examples.TotalSpecs.Escrow

open scoped Scoped
open Semantics hiding Word
open MappingSum Lifetime Solidity.Examples.Benchmark.Defi.Escrow
local instance : InContract := ⟨Escrow⟩
attribute [local semireducible] Path.append Path.index

/-! ## `deposit` and `depositsOf` -/

def depositCall : Fml Escrow [] := dl!{ [ deposit(p); ] true }
def readCall : Fml Escrow [] := dl!{ [ uint r = depositsOf(p); ] true }
def withdrawCall : Fml Escrow [] := dl!{ [ withdraw(p); ] true }

/-- `requires msg.sender == owner && deposits[payee] + msg.value <= type(uint).max;
ensures deposits[payee] == \old(deposits[payee]) + msg.value; assignable deposits[payee];`,
a revert otherwise. -/
theorem deposit_total :
    TotalSpec (call_part% 1 depositCall) (call_part% 2 depositCall)
      cdlIn![uint se1]{ msg.sender == owner ∧
        deposits[se1] + msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, deposits[se1]) = find(old, deposits[se1]) + msg.value }
      cdlIn![uint se1, old, oldNet]{
        find(storage, owner) = find(old, owner) ∧
          (∀ uint k; (k != se1 → find(storage, deposits[k]) = find(old, deposits[k]))) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 depositCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires true; ensures \result == deposits[payee]; ` with both state
variables unchanged: it always returns, whoever calls. -/
theorem depositsOf_total :
    TotalSpec (call_part% 1 readCall) (call_part% 2 readCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet, uint r]{ r = find(old, deposits[se1]) }
      cdlIn![uint se1, old, oldNet, uint r]{
        find(storage, owner) = find(old, owner) ∧
          (∀ uint k; find(storage, deposits[k]) = find(old, deposits[k])) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 readCall) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## The run of `withdraw` -/

/-- `withdraw(p);`, where `p` is the only local. -/
def withdrawal : Prog Escrow [.val .uint] [.val .uint] :=
  .cons (.call "withdraw" (call_part% 0 withdrawCall) (call_part% 1 withdrawCall)
    (call_part% 2 withdrawCall)) .nil
/-- `deposits`. -/ abbrev deposits : MapSlot Escrow := ⟨"deposits", rfl⟩
/-- `owner`. -/ abbrev owner : SRef Escrow (.prim .uint) := .ofRoot "owner" rfl
/-- The local `p`. -/ abbrev payee (σ : State Escrow [.val .uint]) : Word := σ.env.1
/-- `deposits[p]`. -/
abbrev credit (σ : State Escrow [.val .uint]) : Word := deposits.entry σ.storage (payee σ)

/-- A call without results is its body's run, the caller's locals put back. -/
theorem run_callNone {C : Contract} {Γ ps Γf : Ctx} {σ : State C Γ} {f : Name} {args : Args C Γ ps}
    {body : Prog C ([] ++ ps) Γf} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a) :
    Prog.run σ (.cons (.call f args .none body) .nil) = (Prog.run (σ.withEnv a) body).map
      fun o => ⟨o.st.withEnv (TEnv.wk o.ext Γ σ.env), o.ext⟩ := by
  unfold Prog.run
  show TRun.seq (TRun.call args .none body.ext body.runR) TRun.nil σ = _
  unfold TRun.seq TRun.call; rw [ha, ok_bind]; dsimp only [CallRet.enterT]
  cases Prog.runR body (σ.withEnv a) <;> rfl
/-- The callee's frame at the transfer. -/
abbrev atTransfer (σ : State Escrow [.val .uint]) (t : Storage Escrow) :
    State Escrow [.val .uint, .val .uint] := (σ.push (t := .val .uint) (credit σ)).withStorage t
/-- The body returns exactly when the owner calls and the payment succeeds. -/
theorem body_run {σ : State Escrow [.val .uint]} {t : Storage Escrow}
    (ht : σ.storage.save (deposits.cell (payee σ)) (.prim ⟨0, rfl⟩) = some t) :
    Prog.run σ (call_part% 2 withdrawCall) =
      if σ.tx.msgSender.val = readWord σ.storage owner ∧ σ.canPay (payee σ) (credit σ) = true
      then .ok ⟨(atTransfer σ t).pay (payee σ) (credit σ).val, List.prefix_refl _⟩
      else .error .revert := by
  have h₁ : TRun.require (.binop .eqB rfl rfl (.simple (.env .msgSender rfl))
      (.read (.root "owner" rfl))) σ = if σ.tx.msgSender.val = readWord σ.storage owner
        then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
    obtain ⟨w, hw, e⟩ := evalRoot (σ := σ) (C := Escrow) (name := "owner") rfl
    unfold TRun.require; rw [evalEq rfl hw, e]
    show (if boolT (decide (σ.tx.msgSender.val = readWord σ.storage owner)) then _ else _) = _
    simp only [boolT, decide_eq_true_eq]; rfl
  have h₂ : TRun.declLocal .uint (some (.read (.index .map (.loc (.root "deposits" rfl))
      (.simple (.local .here))))) σ =
        .ok ⟨σ.push (t := .val .uint) (credit σ), List.prefix_refl _⟩ := by
    show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  have h₃ : TRun.assign (.index .map (.loc (.root "deposits" rfl)) (.simple (.local (.there .here))))
      (.val (.simple (.lit 0 rfl))) (σ.push (t := .val .uint) (credit σ)) =
        .ok ⟨atTransfer σ t, List.prefix_refl _⟩ := by
    show (TRes.ofOpt (σ.storage.save (deposits.cell (payee σ)) (.prim ⟨0, rfl⟩)) >>= _) = _
    rw [ht]; rfl
  have h₄ : TRun.transfer (.simple (.local (.there .here))) (.simple (.local .here))
      (atTransfer σ t) = if σ.canPay (payee σ) (credit σ) = true
        then .ok ⟨(atTransfer σ t).pay (payee σ) (credit σ).val, List.prefix_refl _⟩
        else .error .revert := rfl
  unfold Prog.run; rw [Prog.runR_eq]
  simp only [Prog.runC, Stmt.runC]
  unfold TRun.seq; rw [h₁]
  by_cases ho : σ.tx.msgSender.val = readWord σ.storage owner
  · rw [if_pos ho]; dsimp only; rw [h₂]; dsimp only; rw [h₃]; dsimp only; rw [h₄]
    by_cases hp : σ.canPay (payee σ) (credit σ) = true
    · rw [if_pos hp, if_pos ⟨ho, hp⟩]; rfl
    · rw [if_neg hp, if_neg (hp ·.2)]; rfl
  · rw [if_neg ho, if_neg (ho ·.1)]
/-- **The run of `withdraw(p);`**, `t` the storage with the credit cleared. -/
theorem withdraw_run {σ : State Escrow [.val .uint]} {t : Storage Escrow}
    (ht : σ.storage.save (deposits.cell (payee σ)) (.prim ⟨0, rfl⟩) = some t) :
    Prog.run σ withdrawal =
      if σ.tx.msgSender.val = readWord σ.storage owner ∧ σ.canPay (payee σ) (credit σ) = true
      then .ok ⟨(σ.withStorage t).pay (payee σ) (credit σ).val, List.prefix_refl _⟩
      else .error .revert := by
  unfold withdrawal; rw [run_callNone (a := σ.env) rfl]
  refine (congrArg (Except.map _) (body_run ht)).trans ?_
  split <;> rfl
/-- The credit can always be cleared. -/
theorem clears (σ : State Escrow [.val .uint]) : ∃ t,
    σ.storage.save (deposits.cell (payee σ)) (.prim ⟨0, rfl⟩) = some t :=
  Storage.save_of_find (deposits.find_entry σ.storage (payee σ)) _

/-! ### When it returns -/

/-- The payee takes `amt`: the oracle has no entry for the payment, or one that succeeds. -/
def Accepts (σ : State Escrow [.val .uint]) (amt : Word) : Prop :=
  ∀ r, lookupBy (sendKey (payee σ) amt) σ.tx.ext = some r → ∃ v, r = .ok v
/-- **The model's funding condition**: the contract holds the amount and the payee takes it. A
payment to the contract itself needs the funds too. -/
theorem canPay_iff (σ : State Escrow [.val .uint]) (amt : Word) :
    σ.canPay (payee σ) amt = true ↔ amt.val ≤ σ.selfBalance.val ∧ Accepts σ amt := by
  unfold State.canPay Accepts
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  cases lookupBy (sendKey (payee σ) amt) σ.tx.ext with
  | none => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | some r =>
    cases r with
    | ok v => exact ⟨fun _ _ h => ⟨v, (Option.some.inj h).symm⟩, fun _ => rfl⟩
    | _ => exact ⟨fun h => (nomatch h), fun h => nomatch (h _ rfl).choose_spec⟩
/-- **`withdraw(p);` returns exactly when** the owner calls, the contract holds the credit, and
the payee accepts it. -/
theorem withdraw_returns_iff (σ : State Escrow [.val .uint]) :
    (∃ o, Prog.run σ withdrawal = .ok o) ↔ σ.tx.msgSender.val = readWord σ.storage owner ∧
      (credit σ).val ≤ σ.selfBalance.val ∧ Accepts σ (credit σ) := by
  obtain ⟨t, ht⟩ := clears σ
  rw [withdraw_run ht, ← canPay_iff]; split
  · exact ⟨fun _ => by assumption, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by assumption)⟩
/-- …and otherwise it reverts, without data. -/
theorem withdraw_reverts {σ : State Escrow [.val .uint]}
    (h : ¬ ∃ o, Prog.run σ withdrawal = .ok o) : Prog.run σ withdrawal = .error .revert := by
  obtain ⟨t, ht⟩ := clears σ
  rw [withdraw_run ht] at h ⊢; split at h
  · exact absurd ⟨_, rfl⟩ h
  · rw [if_neg (by assumption)]

/-! ### What it leaves -/

/-- What a returning `withdraw(p);` made of `σ`. -/
structure Withdrawn (σ τ : State Escrow [.val .uint]) : Prop where
  payee : payee τ = payee σ
  tx : τ.tx = σ.tx
  owner : readWord τ.storage owner = readWord σ.storage owner
  /-- The credit is cleared. -/
  cleared : readWord τ.storage (deposits.cell (Escrow.payee σ)) = 0
  /-- The other credits stay. -/
  kept : ∀ k, k ≠ Escrow.payee σ →
    readWord τ.storage (deposits.cell k) = readWord σ.storage (deposits.cell k)
  /-- Paid to another account: the credit leaves its ledger entry and the funds. -/
  toOther : Escrow.payee σ ≠ σ.tx.selfAddress →
    Ledger.at τ.net (Escrow.payee σ) = Ledger.at σ.net (Escrow.payee σ) - (credit σ).val ∧
      τ.selfBalance.val = σ.selfBalance.val - (credit σ).val
  /-- Paid to the contract itself: the credit is cleared, and no Ether moves. -/
  toSelf : Escrow.payee σ = σ.tx.selfAddress → τ.net = σ.net ∧ τ.selfBalance = σ.selfBalance
  /-- The rest of the ledger stays. -/
  ledger : ∀ a, a ≠ Escrow.payee σ → Ledger.at τ.net a = Ledger.at σ.net a

/-- **What a returning `withdraw(p);` leaves.** -/
theorem withdraw_effect {σ : State Escrow [.val .uint]} {o}
    (run : Prog.run σ withdrawal = .ok o) : Withdrawn σ o.st := by
  obtain ⟨t, ht⟩ := clears σ
  rw [withdraw_run ht] at run; split at run
  case isFalse => cases run
  rename_i h; cases run
  have hb := pay_balance (σ := σ.withStorage t) (addr := payee σ) ((canPay_iff σ _).1 h.2).1
  refine ⟨rfl, rfl, read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) ht, read_save ht, fun k hk => read_frame ?_ ht,
    fun hs => ⟨?_, hb.trans (if_neg hs)⟩, fun hs => ?_, fun a ha => ?_⟩
  · unfold SRef.labels; change Theory.diverges [.root "deposits", .key ⟨.uint, payee σ⟩]
      [.root "deposits", .key ⟨.uint, k⟩] = true
    simp [Theory.diverges, Ne.symm hk]
  · show Ledger.at (if (payee σ).1 = σ.tx.selfAddress.1 then _ else _) _ = _
    rw [if_neg (hs <| Subtype.ext ·)]; simp only [Ledger.at, lookupBy_setBy_self, Option.getD_some]; rfl
  · have he : (payee σ).1 = σ.tx.selfAddress.1 := congrArg _ hs
    exact ⟨if_pos he, if_pos he⟩
  · show Ledger.at (if (payee σ).1 = σ.tx.selfAddress.1 then σ.net else _) a = _
    split
    · rfl
    · simp only [Ledger.at, lookupBy_setBy_ne ha]; rfl

/-! ### As a total specification -/

/-- `requires msg.sender == owner && deposits[payee] <= address(this).balance;` -/
abbrev funded := cdlIn![uint se1]{ msg.sender == owner ∧ deposits[se1] <= address(this).balance }
theorem holds_funded (σ : State Escrow [.val .uint]) : holds σ funded ↔
    σ.tx.msgSender.val = readWord σ.storage owner ∧ (credit σ).val ≤ σ.selfBalance.val := by
  obtain ⟨w, hw, e⟩ := evalRoot (σ := σ) (C := Escrow) (name := "owner") rfl
  refine and_congr ((holds_eq_of_eval (x := σ.tx.msgSender) (y := w) rfl ?_).trans ?_)
    ((holds_eq_of_eval (p := .bool)
      (x := decide ((credit σ).val ≤ σ.selfBalance.val)) (y := true)
      ?_ rfl).trans decide_eq_true_iff)
  · show (σ.storage.find owner >>= fun v => some v.view) = some w
    change (TRes.ofOpt (σ.storage.find owner) >>= fun v => pure v.view) = _ at hw
    cases hf : σ.storage.find owner with
    | none => rw [hf] at hw; cases hw
    | some v => rw [hf] at hw; exact congrArg some (Except.ok.inj hw)
  · rw [Subtype.ext_iff, e]
  · have h : Tm.eval σ (.app2 .find (.app0 .storage) (.app2 (.at .map)
        (.app0 (.root "deposits" rfl)) (.pvV .here))) = some (credit σ) := by
      show (σ.storage.find (deposits.cell (payee σ)) >>= fun v => some v.view) = _
      rw [MapSlot.find_entry]; rfl
    rw [Tm.eval_app2, h]; rfl
/-- **The exceptional half holds**: where the caller is not the owner or the credit exceeds the
funds, the body reverts. -/
theorem withdraw_revertSpec :
    RevertSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall) funded := by
  intro σ h; obtain ⟨t, ht⟩ := clears σ
  refine ⟨.revert, (body_run ht).trans (if_neg fun hc => h ?_), .inl rfl⟩
  exact (holds_funded σ).2 ⟨hc.1, ((canPay_iff σ _).1 hc.2).1⟩

/-! ## Withdrawing again -/

/-- **A second withdrawal pays 0**: `τ` is any state with the storage the first left and the same
payee, whatever its transaction. If it returns, the credit it paid was 0, and the funds, the
ledger and the credits stay. -/
theorem second_pays_zero {σ τ : State Escrow [.val .uint]} {o o'}
    (first : Prog.run σ withdrawal = .ok o) (hs : τ.storage = o.st.storage)
    (hp : payee τ = payee σ) (second : Prog.run τ withdrawal = .ok o') :
    (credit τ).val = 0 ∧ o'.st.selfBalance = τ.selfBalance ∧
      (∀ a, Ledger.at o'.st.net a = Ledger.at τ.net a) ∧
      ∀ k, readWord o'.st.storage (deposits.cell k) = readWord τ.storage (deposits.cell k) := by
  have h₁ := withdraw_effect first; have h₂ := withdraw_effect second
  have h0 : (credit τ).val = 0 := by
    show readWord τ.storage (deposits.cell (payee τ)) = 0; rw [hs, hp]; exact h₁.cleared
  refine ⟨h0, ?_, fun a => ?_, fun k => ?_⟩
  · by_cases h : payee τ = τ.tx.selfAddress
    · exact (h₂.toSelf h).2
    · exact Subtype.ext (by have := (h₂.toOther h).2; omega)
  · by_cases ha : a = payee τ
    · subst ha; by_cases h : payee τ = τ.tx.selfAddress
      · rw [(h₂.toSelf h).1]
      · have := (h₂.toOther h).1; omega
    · exact h₂.ledger a ha
  · by_cases hk : k = payee τ
    · subst hk; exact h₂.cleared.trans h0.symm
    · exact h₂.kept k hk
/-- Run right after the first, the second returns exactly when the payee accepts 0. -/
theorem second_returns_iff {σ : State Escrow [.val .uint]} {o}
    (first : Prog.run σ withdrawal = .ok o) :
    (∃ o', Prog.run o.st withdrawal = .ok o') ↔ Accepts σ ⟨0, rfl⟩ := by
  have h := withdraw_effect first
  have ho := ((withdraw_returns_iff σ).1 ⟨o, first⟩).1
  have h0 : credit o.st = ⟨0, rfl⟩ := Subtype.ext (by
    show readWord o.st.storage (deposits.cell (payee o.st)) = 0; rw [h.payee]; exact h.cleared)
  rw [withdraw_returns_iff, h0]; unfold Accepts; rw [h.payee, h.tx, h.owner]
  exact ⟨(·.2.2), fun ha => ⟨ho, (word_bounds _).1, ha⟩⟩

/-! ## Controls -/

/-- Owned by `1`, with `5` credited to `7`. -/
def book : Storage Escrow :=
  let s := ((Storage.init Escrow).save (deposits.cell ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)).getD (.init _)
  (s.save owner (.prim ⟨1, rfl⟩)).getD s
theorem book_reads : readWord book owner = 1 ∧ readWord book (deposits.cell ⟨7, rfl⟩) = 5 := by
  decide +kernel
/-- The owner's transaction to the contract at `9`; `ext` are the replies to its payments. -/
def ownerTx (ext : List (ExtKey × ExtResult)) : TTx := { msgSender := ⟨1, rfl⟩, selfAddress := ⟨9, rfl⟩, ext }
/-- It withdraws for `7`, the contract holding `funds`. -/
def asks (funds : Word) (ext : List (ExtKey × ExtResult)) : State Escrow [.val .uint] :=
  { storage := book, H := [], heap := Heap.empty, env := (⟨7, rfl⟩, ()), selfBalance := funds,
    tx := ownerTx ext }
/-- **The credit exceeds the funds**, `5` against `3`: the owner's withdrawal to a payee that
accepts it reverts. -/
theorem unfunded_reverts : let σ := asks ⟨3, rfl⟩ []
    (credit σ).val = 5 ∧ Accepts σ (credit σ) ∧ Prog.run σ withdrawal = .error .revert := by
  refine ⟨book_reads.2, fun _ h => (nomatch h), withdraw_reverts fun h => ?_⟩
  have := ((withdraw_returns_iff _).1 h).2.1
  exact absurd (book_reads.2 ▸ this : (5 : Int) ≤ 3) (by decide)
/-- The contract with the one external call `withdraw(7);`. -/
def withdraw7 : System Escrow Empty Unit where
  deploy := nofun
  call _ := .cons (.call "withdraw" (.snoc .nil .uint (.user "payee") (.simple (.lit 7 rfl)))
    .none (call_part% 2 withdrawCall)) .nil
/-- The world before it, holding `3`. -/
def poor : World Escrow := ⟨book, [], ⟨3, rfl⟩, ⟨9, rfl⟩, ⟨0, rfl⟩⟩
/-- **…and so leaves the credit**: the transaction is admitted and rolled back, and every world it
can end in still credits `7` with `5` and holds `3`. -/
theorem unfunded_keeps_credit : (∃ t, Step withdraw7 poor (.call () (ownerTx [])) t) ∧
    ∀ t, Step withdraw7 poor (.call () (ownerTx [])) t →
      readWord t.storage (deposits.cell ⟨7, rfl⟩) = 5 ∧ t.balance = ⟨3, rfl⟩ := by
  have hr : withdraw7.run poor () (ownerTx []) = .error .revert := by
    have h : (match withdraw7.run poor () (ownerTx []) with
      | .error .revert => true | _ => false) = true := by decide +kernel
    split at h <;> first | assumption | cases h
  refine ⟨⟨_, .rollback ⟨rfl, by decide, by decide⟩ trivial hr (.inl rfl)⟩, fun t h => ?_⟩
  cases h with
  | commit _ _ run => rw [hr] at run; cases run
  | rollback => exact ⟨book_reads.2, rfl⟩
/-- With `5` held, the withdrawal returns, and so does a second one. -/
theorem funded_twice : ∃ o o', Prog.run (asks ⟨5, rfl⟩ []) withdrawal = .ok o ∧
    Prog.run o.st withdrawal = .ok o' := by
  obtain ⟨o, h⟩ := (withdraw_returns_iff (asks ⟨5, rfl⟩ [])).2
    ⟨book_reads.1.symm, Int.le_of_eq book_reads.2, fun _ h => nomatch h⟩
  obtain ⟨o', h'⟩ := (second_returns_iff h).2 fun _ h => nomatch h
  exact ⟨o, o', h, h'⟩
/-- **No total specification with this `requires`**, whatever `ensures` and frame: the owner
calls and the contract holds the `5`, but the payee refuses it. -/
theorem withdraw_not_total (ens frame) :
    ¬ TotalSpec (call_part% 1 withdrawCall) (call_part% 2 withdrawCall) funded ens frame := by
  let σ := asks ⟨5, rfl⟩ [(sendKey ⟨7, rfl⟩ ⟨5, rfl⟩, .other [])]
  have h5 : credit σ = ⟨5, rfl⟩ := Subtype.ext book_reads.2
  obtain ⟨t, ht⟩ := clears σ
  refine TotalSpec.not_of_reverts σ
    ((holds_funded σ).2 ⟨book_reads.1.symm, Int.le_of_eq book_reads.2⟩)
    ⟨.revert, (body_run ht).trans (if_neg fun h => ?_), .inl rfl⟩
  have := ((canPay_iff σ _).1 h.2).2; rw [h5] at this
  obtain ⟨_, h⟩ := this (.other []) (by decide +kernel); cases h

/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @deposit_total; have := @depositsOf_total; have := @withdraw_run
  have := @withdraw_returns_iff; have := @withdraw_reverts; have := @withdraw_effect
  have := @withdraw_revertSpec; have := @withdraw_not_total; have := @second_pays_zero
  have := @second_returns_iff; have := unfunded_reverts; have := unfunded_keeps_credit
  have := funded_twice; trivial
/-- info: 'Solidity.Examples.TotalSpecs.Escrow.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned

end Solidity.Examples.TotalSpecs.Escrow
