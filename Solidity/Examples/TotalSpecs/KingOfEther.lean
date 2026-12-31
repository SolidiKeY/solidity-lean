import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.SolkeyGames.KingOfEther
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the pull-payment throne game

`TotalSpec` used on a payable function and on a refund of the port
`Benchmark/SolkeyGames/KingOfEther.lean`, which is unchanged.

**The payment on entry.** `msg.value` is credited before the body runs (`World.enter`), and the body
only records it, so `claim_total` says nothing of the Ether received.

**The payment of a refund.** Whether `msg.sender.call{value: credit}("")` succeeds is `State.canPay`:
the contract holds the credit and the callee, an oracle of the transaction, accepts. `requires`
has no notation for the oracle, so `withdrawReq` says it by the payment itself, `⟨ …call…; require(ok); ⟩ true`
(`pays_iff`). With it the reverting half holds and `withdraw_total` is a `TotalSpec`. `ensures` has
no snapshot of the contract's Ether, so its debit is stated of the run (`withdraw_effects`).

**The callee changes nothing.** These are theorems about `Prog.run`, where the payee of a value call
runs no code that writes this contract; no callback is modelled here.
-/

namespace Solidity.Examples.TotalSpecs.KingOfEther

open scoped Scoped
open Lifetime MappingSum PaymentConditions Solidity.Examples.Benchmark.SolkeyGames.KingOfEther Support

attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index
local instance : InContract := ⟨KingOfEther⟩

/-! ## Runs that return or revert, of any contract -/
section General
variable {C : Contract} {Γ Δ Ξ rs Γ' ps Γf : Ctx} {σ : State C Γ}

/-- A sequence only reverts if both parts do. -/
theorem seq_revertOnly {s : TStep C Γ Ξ} {P : TStep C Ξ Δ} (h : (s σ).RevertOnly)
    (k : ∀ τ, (P τ).RevertOnly) : (TRun.seq s P σ).RevertOnly := by
  unfold TRun.seq
  cases hs : s σ with
  | ok o => exact (k _).map' _
  | error e => intro e' he; cases he; exact h _ hs

/-- An assignment of a value only reverts. -/
theorem assign_revertOnly (σ : State C Γ) {p : PrimTy} (l : Loc C Γ (.prim p)) (r : Val C Γ p) :
    (TRun.assign l (.val r) σ).RevertOnly :=
  (Src.valueT_revertOnly σ _).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- `!=` on two `uint` operands that evaluate. -/
theorem evalNe {a b : Val C Γ .uint} {x y : Word} {ha hq} (hx : a.evalT σ = .ok x)
    (hy : b.evalT σ = .ok y) :
    (.binop .neB ha hq a b : Val C Γ .bool).evalT σ = .ok (decide (x.val ≠ y.val) : Bool) := by
  show (a.evalT σ >>= _) = _; rw [hx]
  show (b.evalT σ >>= _) = _; rw [hy, decide_not]; rfl

/-- A value call returns, its flag saying whether it paid. -/
theorem run_send {b : Idx Γ (.val .bool)} {r a : Val C Γ .uint} {x y : Word}
    (hr : r.evalT σ = .ok x) (ha : a.evalT σ = .ok y) :
    TRun.send b r a σ = .ok (sendT σ b x y) := by
  unfold TRun.send; rw [hr, ok_bind, ha, ok_bind]; rfl

/-- A value call that is funded and accepted pays, and sets its flag. -/
theorem sendT_paid {b : Idx Γ (.val .bool)} {x y : Word} (h : σ.canPay x y = true) :
    (sendT σ b x y).st = (σ.pay x y.val).setLocal b true := by
  unfold sendT; dsimp only; rw [if_pos h, if_pos h, h]; rfl

/-- `⟨ P ⟩ true` where it is known when `P` returns. -/
theorem returns_iff {P : Prog C Γ Δ} {b : Bool} (h : Ends σ (Prog.runC P) b) :
    holds σ (.modal .diamond P .nil .tt) ↔ b = true := by
  rw [holds_modal_iff]; unfold Prog.runSt Prog.run; rw [Prog.runR_eq]
  unfold Ends at h; revert h
  cases Prog.runC P σ with
  | ok o => exact fun h => ⟨fun _ => h, fun _ => ⟨trivial, nofun⟩⟩
  | error e =>
    rintro ⟨rfl, rfl⟩
    exact ⟨fun h => (nomatch (show THalt.revert = .exhausted from h.1)), nofun⟩

/-- A total specification of a body known to return exactly where `requires` holds, from its box
contract. -/
theorem total_of_ends {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} {b : State C ps → Bool}
    (ends : ∀ σ, Ends (ret.enterT σ).st (Prog.runC body) (b σ)) (hb : ∀ σ, holds σ req ↔ b σ = true)
    (box : FunContract ret body .tt (.and ens frame) .box) : TotalSpec ret body req ens frame := by
  have run (σ) : Prog.run (ret.enterT σ).st body = Prog.runC body (ret.enterT σ).st := by
    unfold Prog.run; rw [Prog.runR_eq]
  refine ⟨fun σ h => ?_, fun σ h => ⟨_, (run σ).trans ((ends σ).iff.2 fun hr =>
    h ((hb σ).2 ((ends σ).iff.1.1 hr))), .inl rfl⟩⟩
  obtain ⟨o, ho⟩ := (ends σ).iff.1.2 ((hb σ).1 h)
  have := box σ trivial
  rw [run, ho] at this ⊢
  exact ⟨this.1, nofun⟩
end General

/-! ## What the contract stores -/
/-- `balances`. -/ abbrev credits : MapSlot KingOfEther := ⟨"balances", rfl⟩
/-- `king`. -/ abbrev kingAt : SRef KingOfEther (.prim .uint) := .ofRoot "king" rfl
/-- `balance`, the recorded price of the throne. -/
abbrev priceAt : SRef KingOfEther (.prim .uint) := .ofRoot "balance" rfl
/-- The word at a location, as formulas read it. -/
abbrev word (s : Storage KingOfEther) (p : SRef KingOfEther (.prim .uint)) : Word :=
  s.obs.word (.ref p)
/-- `word` is the word stored. -/
theorem word_val (s : Storage KingOfEther) (p) : (word s p).val = readWord s p := by
  unfold word readWord
  rw [Decide.obs_word_ref_find]
  cases s.find p with
  | none => rfl
  | some x => cases x; rfl
/-- `[ claimThrone(); ] true`, read for the callee's body. -/
def claimCall : Fml KingOfEther [] := dl!{ [ claimThrone(); ] true }
/-- `[ withdraw(); ] true`, read for the callee's body. -/
def withdrawCall : Fml KingOfEther [] := dl!{ [ withdraw(); ] true }
/-- The body of `claimThrone`. -/ abbrev claimBody := call_part% 2 claimCall
/-- The body of `withdraw`. -/ abbrev withdrawBody := call_part% 2 withdrawCall

/-! ## `claimThrone` -/
/-- `requires msg.value > balance && balances[king] <= type(uint).max - balance;`: the credit fits,
written without an addition that could overflow (`claimReq_iff`). -/
abbrev claimReq : Fml KingOfEther [] := cdlIn![]{
  msg.value > balance ∧ balances[king] <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - balance }

/-- What `claimReq` says: the price is beaten, and the king's credit plus the price is a `uint`. -/
theorem claimReq_iff (σ : State KingOfEther []) : holds σ claimReq ↔
    (word σ.storage priceAt).val < σ.tx.msgValue.val ∧
    (word σ.storage (credits.cell (word σ.storage kingAt))).val + (word σ.storage priceAt).val
      < Semantics.uintBound := by
  refine and_congr ?_ ?_
  · show some (decide (σ.tx.msgValue.val > (word σ.storage priceAt).val)) = some true ↔ _
    simp only [Option.some.injEq, decide_eq_true_eq, gt_iff_lt]
  · show (Option.bind (some (word σ.storage (credits.cell (word σ.storage kingAt)))) fun x =>
      binopT .le rfl x (Option.bind (some (PrimTy.uint.ofLit
        115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl))
          fun x => binopT .sub rfl x (some (word σ.storage priceAt)))) = some true ↔ _
    generalize word σ.storage (credits.cell _) = c
    generalize word σ.storage priceAt = b
    have hb := word_bounds b
    unfold Semantics.uintBound at *
    show binopT .le rfl c (PrimTy.ofInt? .uint
      (115792089237316195423570985008687907853269984665640564039457584007913129639935 - b.val)) =
        some true ↔ _
    obtain ⟨d, hd, e⟩ := Decide.uint_ofInt?_some
      (n := 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b.val)
      (by omega) (by omega)
    rw [hd]
    show some (decide (c.val ≤ d.val)) = some true ↔ _
    simp only [Option.some.injEq, decide_eq_true_eq]; omega

/-- `claimThrone` returns or reverts. -/
theorem claim_revertOnly (σ : State KingOfEther []) : (Prog.run σ claimBody).RevertOnly := by
  unfold Prog.run; rw [Prog.runR_eq]
  exact seq_revertOnly (Stmt.run_revertOnly (.require _) rfl _) fun _ =>
    seq_revertOnly ((Val.evalT_revertOnly _ _).bind fun _ => TRes.RevertOnly.ok _) fun _ =>
    seq_revertOnly ((Val.evalT_revertOnly _ _).bind fun _ => TRes.RevertOnly.ok _) fun _ =>
    seq_revertOnly ((Val.evalT_revertOnly _ _).bind fun _ => OpLoc.storeT_revertOnly _ _ _ _) fun _ =>
    seq_revertOnly (assign_revertOnly _ _ _) fun _ =>
    seq_revertOnly (assign_revertOnly _ _ _) fun _ => TRes.RevertOnly.ok _

/-- What `claimThrone` leaves: the sender is king, the price is `msg.value`, and the old king is
credited the old price. -/
abbrev claimEns : Fml KingOfEther Olds := cdlIn![old, oldNet]{
  find(storage, king) = msg.sender ∧ find(storage, balance) = msg.value ∧
    find(storage, balances[find(old, king)]) =
      find(old, balances[find(old, king)]) + find(old, balance) }

/-- What `claimThrone` keeps: every other credit. -/
abbrev claimFrame : Fml KingOfEther Olds := cdlIn![old, oldNet]{
  ∀ uint k; (¬ k = find(old, king) → find(storage, balances[k]) = find(old, balances[k])) }

/-- Where `claimReq` holds, `claimThrone` returns with `claimEns` and `claimFrame`. -/
theorem claim_normal {Γ : Ctx} : FunContract (CallRet.none (Γ := Γ)) claimBody claimReq
    (.and claimEns claimFrame) .diamond := by
  refine FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_
  sol_symex; sol_close

/-- Where `claimReq` fails, no run returns. -/
theorem claim_refused {Γ : Ctx} : FunContract (CallRet.none (Γ := Γ)) claimBody (.not claimReq)
    .ff .box := by
  refine FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_
  sol_symex; sol_close

/-- **`claimThrone()`**: `ensures king == msg.sender && balance == msg.value &&
balances[\old(king)] == \old(balances[king]) + \old(balance)`, every other credit kept; it reverts
where `claimReq` fails. -/
theorem claim_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) claimBody claimReq claimEns claimFrame := by
  refine ⟨claim_normal, fun σ hn => ?_⟩
  have h := claim_refused (Γ := Γ) σ hn
  cases hr : Prog.run ((CallRet.none (Γ := Γ)).enterT σ).st claimBody with
  | ok o => rw [hr] at h; exact absurd trivial h.1
  | error e => exact ⟨e, rfl, .inl (claim_revertOnly σ e hr)⟩

/-- Where `claimReq` holds, the run returns. -/
theorem claim_returns {σ : State KingOfEther []} (h : holds σ claimReq) :
    ∃ o, Prog.run σ claimBody = .ok o := by
  have hn := (claim_total (Γ := [])).normal σ h
  cases hr : Prog.run σ claimBody with
  | ok o => exact ⟨o, rfl⟩
  | error e =>
    cases claim_revertOnly σ e hr
    change Modality.diamond.afterRunTR _ ((Prog.run σ claimBody).map _) at hn
    rw [hr] at hn
    exact nomatch (show THalt.revert = .exhausted from hn.1)

/-! ## `withdraw` -/
/-- The caller's credit. -/
abbrev credit {Γ : Ctx} (σ : State KingOfEther Γ) : Word :=
  credits.entry σ.storage σ.tx.msgSender

/-- `⟨ (bool ok, ) = msg.sender.call{value: balances[msg.sender]}(""); require(ok); ⟩ true`: the
payment of the caller's credit succeeds. -/
abbrev pays : Fml KingOfEther [] := cdlIn![]{
  ⟨ (bool ok, ) = msg.sender.call{value: balances[msg.sender]}(""); require(ok); ⟩ true }

/-- `requires msg.sender != king` and the payment of the credit succeeds. -/
abbrev withdrawReq : Fml KingOfEther [] := .and cdlIn![]{ ¬ msg.sender = king } pays

/-- `pays` is exactly: the contract holds the credit, and the callee accepts it. -/
theorem pays_iff (σ : State KingOfEther []) :
    holds σ pays ↔ σ.canPay σ.tx.msgSender (credit σ) = true := by
  refine (returns_iff (b := σ.canPay σ.tx.msgSender (credit σ) && true) ?_).trans
    (by rw [Bool.and_true])
  exact Ends.seq (o := ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩) rfl
    (Ends.seq (run_send (x := σ.tx.msgSender) (y := credit σ) rfl (MapSlot.evalEntry rfl _))
      (Ends.require rfl rfl))

/-- The body of `withdraw` returns exactly where the caller is not the king and the payment
succeeds, and reverts elsewhere. -/
theorem withdraw_ends (σ : State KingOfEther []) :
    Ends σ (Prog.runC withdrawBody) (decide (σ.tx.msgSender.val ≠ readWord σ.storage kingAt) &&
      (σ.canPay σ.tx.msgSender (credit σ) && true)) := by
  let τ := σ.push (t := .val .uint) (credit σ)
  obtain ⟨w, hw, e⟩ := evalRoot (σ := σ) (C := KingOfEther) (name := "king") rfl
  obtain ⟨t, ht⟩ := Storage.save_of_find (credits.find_entry σ.storage σ.tx.msgSender)
    (.prim ⟨0, rfl⟩)
  refine Ends.require (e ▸ evalNe rfl hw) (Ends.seq (o := ⟨τ, List.prefix_refl _⟩) ?_ (Ends.seq
    (o := ⟨τ.withStorage t, List.prefix_refl _⟩) ?_ (Ends.seq
    (o := ⟨(τ.withStorage t).push (t := .val .bool) false, List.prefix_refl _⟩) rfl (Ends.seq
    (run_send (x := σ.tx.msgSender) (y := credit σ) rfl rfl) (Ends.require rfl rfl)))))
  · show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  · show (TRes.ofOpt (σ.storage.save (credits.cell σ.tx.msgSender) (.prim ⟨0, rfl⟩)) >>= _) = _
    rw [ht]; rfl

/-- `msg.sender != king`, of the stored word. -/
theorem notKing_iff (σ : State KingOfEther []) : holds σ cdlIn![]{ ¬ msg.sender = king } ↔
    σ.tx.msgSender.val ≠ readWord σ.storage kingAt := by
  rw [← word_val]
  exact not_congr ((show _ ↔ some σ.tx.msgSender = some (word σ.storage kingAt) from Iff.rfl).trans
    (by rw [Option.some.injEq, Subtype.ext_iff]))

/-- What `withdraw` keeps. -/
abbrev withdrawFrame : Fml KingOfEther Olds := cdlIn![old, oldNet]{
  find(storage, king) = find(old, king) ∧ find(storage, balance) = find(old, balance) ∧
    (∀ uint k; (¬ k = msg.sender → find(storage, balances[k]) = find(old, balances[k]))) }

/-- **`withdraw()`**: `ensures msg.sender != \old(king) && balances[msg.sender] == 0`, and unless the
caller is the contract its ledger entry falls by the credit; king, price and every other credit kept.
It reverts where the caller is the king or the payment fails. -/
theorem withdraw_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) withdrawBody withdrawReq
    cdlIn![old, oldNet]{
      ¬ msg.sender = find(old, king) ∧ find(storage, balances[msg.sender]) = 0 ∧
        (¬ msg.sender = this →
          net(msg.sender) = net(oldNet, msg.sender) - find(old, balances[msg.sender])) }
    withdrawFrame := by
  refine total_of_ends (ret := CallRet.none (Γ := Γ)) withdraw_ends (fun σ => ?_)
    (FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_)
  · rw [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr (notKing_iff σ) (pays_iff σ)
  · sol_symex; sol_close

/-- **What a `withdraw` that returns did**: the caller's credit cleared and paid, from funds that
covered it (`State.pay`: the contract's Ether falls by it, unless the caller is the contract). -/
theorem withdraw_effects {σ : State KingOfEther []} {o} (run : Prog.run σ withdrawBody = .ok o) :
    ∃ t, σ.storage.save (credits.cell σ.tx.msgSender) (.prim ⟨0, rfl⟩) = some t ∧
      (credit σ).val ≤ σ.selfBalance.val ∧
      o.st.withEnv (Δ := []) () = (σ.withStorage t).pay σ.tx.msgSender (credit σ).val := by
  unfold Prog.run at run; rw [Prog.runR_eq] at run
  suffices h : After σ (Prog.runC withdrawBody) fun τ =>
      ∃ t, σ.storage.save (credits.cell σ.tx.msgSender) (.prim ⟨0, rfl⟩) = some t ∧
        (credit σ).val ≤ σ.selfBalance.val ∧
        τ.withEnv (Δ := []) () = (σ.withStorage t).pay σ.tx.msgSender (credit σ).val from h o run
  refine MappingSum.seq (requireTrue fun _ => ?_)
  refine MappingSum.seq (declVal fun v hv => ?_)
  rw [MapSlot.evalEntry] at hv; cases hv
  refine MappingSum.seq (assignVal fun r v t hr hv hs => ?_); cases hr; cases hv
  refine MappingSum.seq (fun _ h => ?_); cases h
  refine MappingSum.seq (fun _ h => ?_)
  cases (run_send (x := σ.tx.msgSender) (y := credit σ) rfl rfl).symm.trans h
  refine MappingSum.seq (requireTrue fun h => ?_)
  have hp : σ.canPay σ.tx.msgSender (credit σ) = true := Except.ok.inj h
  refine fun _ h => ?_; cases h
  refine ⟨t, hs, of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1, ?_⟩
  have paid : (((σ.withStorage t).push (t := .val .uint) (credit σ)).push
      (t := .val .bool) false).canPay σ.tx.msgSender (credit σ) = true := hp
  show (sendT (((σ.withStorage t).push (t := .val .uint) (credit σ)).push (t := .val .bool) false)
    .here σ.tx.msgSender (credit σ)).st.withEnv (Δ := []) () = _
  rw [sendT_paid paid]; rfl

/-- `withdraw` never adds to the contract's Ether. -/
theorem withdraw_funds {σ : State KingOfEther []} {o} (run : Prog.run σ withdrawBody = .ok o) :
    o.st.selfBalance.val ≤ σ.selfBalance.val := by
  obtain ⟨t, _, hf, he⟩ := withdraw_effects run
  have e : o.st.selfBalance = ((σ.withStorage t).pay σ.tx.msgSender (credit σ).val).selfBalance :=
    congrArg State.selfBalance he
  rw [e, pay_balance (σ := σ.withStorage t) hf]
  have := (word_bounds (credit σ)).1
  show (if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - (credit σ).val) ≤ _
  split <;> omega

/-- **When `withdraw` returns**: exactly where the caller is not the king, the contract holds the
credit and the callee accepts it. Every other run reverts without data. -/
theorem withdraw_returns_iff (σ : State KingOfEther []) :
    ((∃ o, Prog.run σ withdrawBody = .ok o) ↔ σ.tx.msgSender.val ≠ readWord σ.storage kingAt ∧
      (credit σ).val ≤ σ.selfBalance.val ∧ RecipientAccepts σ σ.tx.msgSender (credit σ)) ∧
    ((¬ ∃ o, Prog.run σ withdrawBody = .ok o) → Prog.run σ withdrawBody = .error .revert) := by
  unfold Prog.run; rw [Prog.runR_eq]
  refine ⟨(withdraw_ends σ).iff.1.trans ?_, (withdraw_ends σ).iff.2⟩
  rw [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, canPay_iff]

/-- **A zero credit** is still paid, and needs no funds: only the king and a callee that refuses the
empty payment fail. -/
theorem withdraw_zero {σ : State KingOfEther []} (h : (credit σ).val = 0) :
    (∃ o, Prog.run σ withdrawBody = .ok o) ↔ σ.tx.msgSender.val ≠ readWord σ.storage kingAt ∧
      RecipientAccepts σ σ.tx.msgSender (credit σ) := by
  rw [(withdraw_returns_iff σ).1, h]
  exact and_congr_right fun _ => and_iff_right (word_bounds σ.selfBalance).1

/-- **The port's specification of `withdraw`, its net clause included**
(`ensures net(msg.sender) == \old(net(msg.sender)) - \old(balances[msg.sender])`), for a caller other
than the contract; `withdraw_refuted` is the caller that is the contract. -/
theorem withdraw_port : ⊢ .imp dl!{ msg.sender != this } spec!{ withdraw } := by
  sol_auto

/-! ## No denial of service -/
/-- **A `withdraw` keeps `claimReq`**, for the claim `tx` of any later sender: by `withdraw_total`,
which is of any caller. -/
theorem withdraw_keeps {σ : State KingOfEther []} {o} (run : Prog.run σ withdrawBody = .ok o)
    {tx : TTx} (h : holds { σ with tx } claimReq) :
    holds { o.st.withEnv (Δ := []) () with tx } claimReq := by
  have hw := (withdraw_total (Γ := [])).boxTrue σ trivial
  change Modality.box.afterRunTR _ ((Prog.run σ withdrawBody).map _) at hw
  rw [run] at hw
  obtain ⟨⟨hk, _⟩, k, p, c⟩ := hw.1
  replace k : word o.st.storage kingAt = word σ.storage kingAt := Option.some.inj k
  replace p : word o.st.storage priceAt = word σ.storage priceAt := Option.some.inj p
  have c := Option.some.inj (c (word σ.storage kingAt) fun e => hk e.symm)
  replace c : word o.st.storage (credits.cell (word σ.storage kingAt)) =
      word σ.storage (credits.cell (word σ.storage kingAt)) := c
  rw [claimReq_iff] at h ⊢
  show (word o.st.storage priceAt).val < _ ∧
    (word o.st.storage (credits.cell (word o.st.storage kingAt))).val +
      (word o.st.storage priceAt).val < _
  rw [k, p, c]; exact h

/-- **No `withdraw` makes a later `claimThrone` fail.** From the world `s`, where the claim `claim`
could enter and `claimReq` holds of it, any `withdraw` that commits, whoever sends it, leaves a world
where the same claim enters, `claimReq` holds of it again, so that any number of withdrawals can
follow, and it returns. (One that reverts commits nothing. `unpaid`: `withdraw` is
not payable.) -/
theorem claim_after_withdraw {s : World KingOfEther} {refund claim : TTx}
    {σ₁ σ₂ : State KingOfEther []} {o} (enter₁ : s.enter refund = .ok σ₁)
    (unpaid : refund.msgValue.val = 0)
    (run : Prog.run σ₁ withdrawBody = .ok o) (enter₂ : s.enter claim = .ok σ₂)
    (h : holds σ₂ claimReq) :
    ∃ σ₃ o', (World.ofState o.st).enter claim = .ok σ₃ ∧ holds σ₃ claimReq ∧
      Prog.run σ₃ claimBody = .ok o' := by
  have store {tx : TTx} {σ : State KingOfEther []} (h : s.enter tx = .ok σ) :
      σ.storage = s.storage ∧ σ.tx = tx ∧ σ.selfBalance.val = s.balance.val + tx.msgValue.val := by
    obtain ⟨b, hb, rfl⟩ := World.enter_ok h
    exact ⟨Storage.resetTransient_none _ rfl, rfl, hb⟩
  obtain ⟨hs₁, _, hb₁⟩ := store enter₁
  obtain ⟨hs₂, ht₂, hb₂⟩ := store enter₂
  have funds := withdraw_funds run
  have h₂ := (word_bounds σ₂.selfBalance).2
  unfold Semantics.uintBound at h₂
  have hv := (word_bounds claim.msgValue).1
  have h₀ := (word_bounds o.st.selfBalance).1
  have enter₃ : ∃ σ₃, (World.ofState o.st).enter claim = .ok σ₃ := by
    obtain ⟨b, hb, _⟩ := Decide.uint_ofInt?_some
      (n := o.st.selfBalance.val + claim.msgValue.val) (by omega) (by omega)
    unfold World.enter
    rw [show (World.ofState o.st).balance = o.st.selfBalance from rfl, hb]; exact ⟨_, rfl⟩
  obtain ⟨σ₃, enter₃⟩ := enter₃
  have hs₃ : σ₃.storage = o.st.storage := by
    rw [World.enter_storage enter₃]
    exact (Storage.resetTransient_none _ rfl).trans (Storage.resetTransient_none _ rfl)
  have ht₃ : σ₃.tx = claim := by obtain ⟨b, _, rfl⟩ := World.enter_ok enter₃; rfl
  have h₁ : holds { σ₁ with tx := claim } claimReq := by
    rw [claimReq_iff] at h ⊢; rw [hs₂, ht₂] at h; rw [hs₁]; exact h
  have h₃ : holds σ₃ claimReq := by
    have := withdraw_keeps run h₁
    rw [claimReq_iff] at this ⊢; rw [hs₃, ht₃]; exact this
  obtain ⟨o', ho⟩ := claim_returns h₃
  exact ⟨σ₃, o', enter₃, h₃, ho⟩

/-! ## Controls -/
/-- The king `5` calls, with a credit of `1` that the contract at `0` holds. -/
def kingCalls : State KingOfEther [] :=
  { storage := .cons (.prim (uintOfNat 5)) (.cons (.prim (uintOfNat 0))
      (.cons (.map (.cons (uintOfNat 5) (.prim (uintOfNat 1)) .nil) (.prim (uintOfNat 0))) .nil)),
    H := [], heap := Heap.empty, env := (), selfBalance := uintOfNat 1,
    tx := { msgSender := uintOfNat 5 } }

/-- **Without `msg.sender != king` there is no total specification of `withdraw`**, whatever it
ensures: at `kingCalls` the payment would succeed, and the body reverts. -/
theorem withdraw_not_total (ens frame : Fml KingOfEther Olds) :
    ¬ TotalSpec (CallRet.none (Γ := [])) withdrawBody pays ens frame := by
  refine TotalSpec.not_of_reverts kingCalls ((pays_iff _).2 (by decide +kernel))
    ⟨.revert, ?_, .inl rfl⟩
  show Prog.run kingCalls withdrawBody = _
  unfold Prog.run; rw [Prog.runR_eq]
  refine (withdraw_ends _).iff.2 fun h => absurd ((withdraw_ends _).iff.1.1 h) (by decide +kernel)

/-- `claimReq` can hold: at `kingCalls`, `msg.value` of `1` beats the recorded price `0`. -/
theorem claimReq_holds : holds { kingCalls with tx := { msgValue := uintOfNat 1 } } claimReq :=
  (claimReq_iff _).2 (by decide +kernel)

/-- `withdrawReq` can hold: at `kingCalls`, for the caller `6`, whose credit is `0`. -/
theorem withdrawReq_holds :
    holds { kingCalls with tx := { msgSender := uintOfNat 6 } } withdrawReq :=
  ⟨(notKing_iff _).2 (by decide +kernel), (pays_iff _).2 (by decide +kernel)⟩

-- The theorems rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``claim_total, ``claim_returns, ``withdraw_total, ``withdraw_returns_iff,
      ``withdraw_effects, ``withdraw_zero, ``withdraw_port, ``withdraw_keeps,
      ``claim_after_withdraw, ``withdraw_not_total, ``claimReq_holds, ``withdrawReq_holds] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.KingOfEther
