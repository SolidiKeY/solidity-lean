import Solidity.Calculus.LifetimeMachine
import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.SolkeyGames.EtherGame
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specifications of the Ether game

`Benchmark/SolkeyGames/EtherGame.lean`, unchanged. `TARGET_AMOUNT` is a storage root in the
model, so the specifications range over all its values.

* `deposit_total`: `deposit` returns exactly where `msg.value` is one ether and `balance` plus it
  is a `uint` at most `TARGET_AMOUNT` (`depositReq_iff` reads this over the integers), and
  reverts otherwise. Without the target bound it is no total specification
  (`deposit_needs_target`).
* `claim_total`: the body of `claimReward` returns exactly where the caller is the winner and the payment of
  `balance` to them succeeds, and reverts otherwise. The first-order terms do not read how the
  recipient answers, so `requires` says it with a diamond, `⟨ msg.sender.transfer(balance); ⟩ true`;
  `claim_returns_iff` is the condition on the state and `claim_run` the state it leaves.
* `claim_net`: the port's specification of `claimReward`, its net clause included, which
  `claimReward_refuted` refutes, holds for a caller other than the contract. As in the port, it
  assumes `msg.value == 0`: the function is not payable, which a call checks before the body.
* `deposit_then_claim`: two transactions, the deposit that reaches the target and the claim of
  the same caller, sent without value, return and leave `balance` 0, if the contract's Ether covers
  `balance` before them (`Covered`), that Ether plus the deposit is a `uint`, and the caller
  accepts the payout.

A body's run is entered with `msg.value` already in the contract's Ether: `World.enter` books it.
Payments are read as `Prog.run` reads them, without callbacks.
-/

namespace Solidity.Examples.TotalSpecs.EtherGame

open scoped Scoped
open Taclets.LoopRun (run_cons_error)
open Lifetime PaymentConditions Solidity.Examples.Benchmark.SolkeyGames.EtherGame

local instance : InContract := ⟨EtherGame⟩

/-! ## Runs, for any contract -/

section
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}

/-- What a sequence leaves, its first statement run. -/
theorem run_cons_map {α : Type} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {o : Out C σ.H Γ₁}
    (f : State C Γ₂ → α) (h : s.run σ = .ok o) :
    (Prog.run σ (.cons s P)).map (f ·.st) = (Prog.run o.st P).map (f ·.st) := by
  rw [Prog.run_cons_ok h]; cases Prog.run o.st P <;> rfl

theorem revertOnly_cons {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} (hs : (s.run σ).RevertOnly)
    (hP : ∀ τ : State C Γ₁, (Prog.run τ P).RevertOnly) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  cases h : s.run σ with
  | ok o => rw [Prog.run_cons_ok h]; exact (hP o.st).map' _
  | error e => rw [run_cons_error h]; intro e' he; cases he; exact hs e h

theorem revertOnly_ite {c : Val C Γ .bool} {P : Prog C Γ Γ₁} {Q : Prog C Γ Γ₂}
    (hP : (Prog.run σ P).RevertOnly) (hQ : (Prog.run σ Q).RevertOnly) :
    (Stmt.run σ (.ite c P Q)).RevertOnly := by
  refine (Val.evalT_revertOnly σ c).bind fun v => ?_
  show (if boolT v then _ else _ : TRes _).RevertOnly
  split
  · exact hP.map' _
  · exact hQ.map' _

theorem revertOnly_assign {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

end

/-! ## The contract -/

def depositCall : Fml EtherGame [] := dl!{ [ deposit(); ] true }
def claimCall : Fml EtherGame [] := dl!{ [ claimReward(); ] true }
/-- `deposit`'s body. -/ abbrev depositBody := call_part% 2 depositCall
/-- `claimReward`'s body. -/ abbrev claimBody := call_part% 2 claimCall

/-- A `uint` state variable of the game. -/
def word (s : Storage EtherGame) (x : Name)
    (h : EtherGame.rootType x = some (.prim .uint) := by rfl) : PrimTy.uint.Denote := (s.get h).view

/-! ## `deposit` -/

/-- `type(uint).max`. -/
abbrev maxUint : PrimTy.uint.Denote :=
  ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, rfl⟩

/-- `requires msg.value == 1 ether && balance + msg.value <= type(uint).max &&
balance + msg.value <= TARGET_AMOUNT;` -/
abbrev depositReq : Fml EtherGame [] := cdlIn![]{
  msg.value = 1000000000000000000 ∧
    balance + msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
    balance + msg.value <= TARGET_AMOUNT }

/-- `ensures balance == \old(balance) + msg.value;` the sender wins at the target; below it
the winner is kept. -/
abbrev depositEns : Fml EtherGame Olds := cdlIn![old, oldNet]{
  find(storage, balance) = find(old, balance) + msg.value ∧
    (find(storage, balance) = find(storage, TARGET_AMOUNT) → find(storage, winner) = msg.sender) ∧
    (find(storage, balance) < find(storage, TARGET_AMOUNT) →
      find(storage, winner) = find(old, winner)) }

/-- `TARGET_AMOUNT` is kept. -/
abbrev keepsTarget : Fml EtherGame Olds :=
  cdlIn![old, oldNet]{ find(storage, TARGET_AMOUNT) = find(old, TARGET_AMOUNT) }

/-- `a + b <= c` as a formula reads it: false where the checked sum is not a `uint`. -/
theorem add_le_iff {Γ : Ctx} {σ : State EtherGame Γ} {a b c : Tm EtherGame Γ (.val .uint)}
    {x y z : PrimTy.uint.Denote} (ha : a.eval σ = some x) (hb : b.eval σ = some y)
    (hc : c.eval σ = some z) :
    holds σ (.eq (.app2 (.binop .le rfl) (.app2 (.binop .add rfl) a b) c)
      (.app0 (.lit (p := .bool) true))) ↔ x.1 + y.1 < 2 ^ 256 ∧ x.1 + y.1 ≤ z.1 := by
  have ha := Tm.denote_eval σ a x ha
  have hb := Tm.denote_eval σ b y hb
  have hc := Tm.denote_eval σ c z hc
  change a.denote σ = some x at ha
  change b.denote σ = some y at hb
  change c.denote σ = some z at hc
  rw [holds_eq]
  change (((a.denote σ).bind fun x => binopT .add rfl x (b.denote σ)).bind fun s =>
    binopT .le rfl s (c.denote σ)) = some true ↔ _
  rw [ha, hb, hc]
  change ((PrimTy.uint.ofInt? (x.1 + y.1)).bind fun s : PrimTy.uint.Denote =>
    some (decide (s.1 ≤ z.1))) = some true ↔ _
  by_cases h : x.1 + y.1 < 2 ^ 256
  · obtain ⟨s, e, hs⟩ := Decide.uint_ofInt?_some
      (Int.add_nonneg (uint_bounds x).1 (uint_bounds y).1) h
    rw [e, Option.bind_some, Option.some.injEq, decide_eq_true_eq, hs, and_iff_right h]
  · rw [show PrimTy.uint.ofInt? (x.1 + y.1) = none from
      dif_neg fun hr => h (uint_bounds ⟨_, hr⟩).2]
    exact iff_of_false nofun fun hh => h hh.1

/-- **`depositReq` over the integers.** -/
theorem depositReq_iff (σ : State EtherGame []) : holds σ depositReq ↔
    σ.tx.msgValue.1 = 1000000000000000000 ∧
      (word σ.storage "balance").1 + σ.tx.msgValue.1 < 2 ^ 256 ∧
      (word σ.storage "balance").1 + σ.tx.msgValue.1 ≤ (word σ.storage "TARGET_AMOUNT").1 := by
  unfold depositReq holds
  refine and_congr ((holds_eq_of_eval rfl rfl).trans Subtype.ext_iff) ?_
  have h1 := add_le_iff (σ := σ) (a := .app2 .find (.app0 .storage) (.app0 (.root "balance" rfl)))
    (b := .app0 (.env .msgValue)) (c := .app0 (.lit maxUint)) rfl rfl rfl
  have h2 := add_le_iff (σ := σ) (a := .app2 .find (.app0 .storage) (.app0 (.root "balance" rfl)))
    (b := .app0 (.env .msgValue))
    (c := .app2 .find (.app0 .storage) (.app0 (.root "TARGET_AMOUNT" rfl))) rfl rfl rfl
  change _ ↔ (word σ.storage "balance").1 + σ.tx.msgValue.1 < 2 ^ 256 ∧
    (word σ.storage "balance").1 + σ.tx.msgValue.1 ≤
      115792089237316195423570985008687907853269984665640564039457584007913129639935 at h1
  exact (and_congr h1 h2).trans
    ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, by have := h.1; omega⟩, h⟩⟩

/-- `deposit` halts only by a revert. (`Prog.revOnly` knows no `if` and no storage assignment.) -/
theorem deposit_revertOnly (σ : State EtherGame []) : (Prog.run σ depositBody).RevertOnly :=
  revertOnly_cons (Stmt.run_revertOnly _ rfl _) fun _ =>
    revertOnly_cons (Stmt.run_revertOnly _ rfl _) fun _ =>
    revertOnly_cons (Stmt.run_revertOnly _ rfl _) fun _ =>
    revertOnly_cons (revertOnly_ite (revertOnly_cons (revertOnly_assign _ _) fun _ => .ok _)
      (.ok _)) fun _ => .ok _

/-- `depositReq → ⟨ deposit ⟩ (depositEns ∧ keepsTarget)`, at the empty caller's context: `sol_symex`
runs past its budget if the context is a variable, which the contract does not read. -/
theorem deposit_normal : FunContract (CallRet.none (Γ := []))
    (call_part% 2 depositCall) depositReq (.and depositEns keepsTarget) .diamond := by
  refine FunContract.ofValid' (args := Args.nil (Γ := [])) ?_
  unfold depositReq depositEns keepsTarget
  sol_symex; sol_close

/-- `¬ depositReq → [ deposit ] false`. -/
theorem deposit_refused : FunContract (CallRet.none (Γ := []))
    (call_part% 2 depositCall) (.not depositReq) .ff .box := by
  refine FunContract.ofValid' (args := Args.nil (Γ := [])) ?_
  unfold depositReq
  sol_symex; sol_close

/-- **The total specification of `deposit`.** -/
theorem deposit_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) depositBody depositReq depositEns keepsTarget := by
  refine ⟨fun σ h => deposit_normal σ h, fun σ hn => ?_⟩
  have h := deposit_refused σ hn
  have hr := deposit_revertOnly σ
  change Modality.box.afterRunTR _ ((Prog.run σ depositBody).map _) at h
  show ∃ e, Prog.run σ depositBody = .error e ∧ _
  cases hd : Prog.run σ depositBody with
  | ok o => rw [hd] at h; exact absurd h.1 fun hf => hf trivial
  | error e => exact ⟨e, rfl, .inl (hr e hd)⟩

/-! ### The target bound is needed -/

/-- `depositReq` without `balance + msg.value <= TARGET_AMOUNT`. -/
abbrev noTarget : Fml EtherGame [] := cdlIn![]{
  msg.value = 1000000000000000000 ∧
    balance + msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- `TARGET_AMOUNT` and `balance` are both 7 ether. -/
def full : Storage EtherGame :=
  (((Storage.init EtherGame).save (.ofRoot "TARGET_AMOUNT" rfl)
    (.prim (p := .uint) ⟨7000000000000000000, rfl⟩)).bind (·.save (.ofRoot "balance" rfl)
      (.prim (p := .uint) ⟨7000000000000000000, rfl⟩))).getD (Storage.init EtherGame)

/-- One ether more is sent to a finished game. The contract's own Ether, which `deposit` does not
read, is left at 0, so this is a typed state and not one that `World.enter` gives. -/
def late : State EtherGame [] :=
  { State.ofStorage full with
    tx := { msgSender := ⟨7, rfl⟩, selfAddress := ⟨9, rfl⟩, msgValue := ⟨1000000000000000000, rfl⟩ } }

/-- **Without the target bound** no `ensures` makes a total specification of `deposit`: at the
target `requires` holds and `deposit` reverts. -/
theorem deposit_needs_target {Γ : Ctx} (ens frame : Fml EtherGame Olds) :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) depositBody noTarget ens frame := by
  have hr : (match Prog.run late depositBody with | .error .revert => true | _ => false) = true := by
    decide +kernel
  refine TotalSpec.not_of_reverts late ?_ ⟨.revert, ?_, .inl rfl⟩
  · refine ⟨(holds_eq_of_eval rfl rfl).2 rfl, (add_le_iff (σ := late) (x := word full "balance")
      (y := late.tx.msgValue) (z := maxUint) rfl rfl rfl).2 ?_⟩
    decide +kernel
  · show Prog.run late depositBody = _
    split at hr <;> first | assumption | cases hr

/-! ## `claimReward` -/

/-- The caller is the winner. -/
abbrev AtWinner (σ : State EtherGame []) : Prop := σ.tx.msgSender = word σ.storage "winner"
/-- The payment of `balance` to the caller succeeds. -/
abbrev PaidOut (σ : State EtherGame []) : Prop :=
  σ.canPay σ.tx.msgSender (word σ.storage "balance") = true

/-- `requires msg.sender == winner`, and the payment of `balance` to the caller succeeds. -/
abbrev claimReq : Fml EtherGame [] :=
  cdlIn![]{ msg.sender = winner ∧ ⟨ msg.sender.transfer(balance); ⟩ true }

/-- `ensures msg.sender == \old(winner) && winner == \old(winner) && balance == 0;` the caller's
net falls by `\old(balance)`, and stays if the caller is the contract. -/
abbrev claimEns : Fml EtherGame Olds := cdlIn![old, oldNet]{
  msg.sender = find(old, winner) ∧ find(storage, winner) = find(old, winner) ∧
    find(storage, balance) = 0 ∧
    (¬ msg.sender = this → net(msg.sender) = net(oldNet, msg.sender) - find(old, balance)) ∧
    (msg.sender = this → net(msg.sender) = net(oldNet, msg.sender)) }

/-- **`claimReq` on the state.** -/
theorem claimReq_iff (σ : State EtherGame []) : holds σ claimReq ↔ AtWinner σ ∧ PaidOut σ := by
  refine and_congr (holds_eq_of_eval rfl rfl) ((holds_modal_iff σ _ _ _).trans ?_)
  unfold Prog.runSt
  by_cases hp : PaidOut σ
  · rw [Prog.run_cons_ok (σ := σ) (o := ⟨σ.pay σ.tx.msgSender (word σ.storage "balance").1,
      List.prefix_refl _⟩)]
    · exact iff_of_true ⟨trivial, nofun⟩ hp
    · exact if_pos hp
  · rw [run_cons_error (e := .revert)]
    · exact iff_of_false (fun h => nomatch h.1) hp
    · exact if_neg hp

/-- **Every run of `claimReward`**: where the caller is the winner and the payment succeeds, it
sets `balance` to 0 and pays, and does nothing else; elsewhere it reverts. -/
theorem claim_run (σ : State EtherGame []) :
    ∃ t, σ.storage.save (.ofRoot "balance" rfl) (.prim (p := .uint) ⟨0, rfl⟩) = some t ∧
      (Prog.run σ claimBody).map (·.st.drop claimBody.ext) = if AtWinner σ ∧ PaidOut σ
        then .ok ((σ.withStorage t).pay σ.tx.msgSender (word σ.storage "balance").1)
        else .error .revert := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total σ.storage
    (.ofRoot "balance" rfl) rfl (.prim (p := .uint) ⟨0, rfl⟩))
  refine ⟨t, ht, ?_⟩
  by_cases h : AtWinner σ
  · let σ₁ : State EtherGame [.val .uint] := σ.push (t := .val .uint) (word σ.storage "balance")
    let σ₂ : State EtherGame [.val .bool, .val .uint] :=
      (σ₁.withStorage t).push (t := .val .bool) (PrimTy.dflt .bool)
    let f := State.drop (C := EtherGame) claimBody.ext
    refine (run_cons_map (σ := σ) (o := ⟨σ, List.prefix_refl _⟩) f ?_).trans ?_
    · exact if_pos (decide_eq_true (congrArg Subtype.val h))
    refine (run_cons_map (σ := σ) (o := ⟨σ₁, List.prefix_refl _⟩) f ?_).trans ?_
    · rfl
    refine (run_cons_map (σ := σ₁) (o := ⟨σ₁.withStorage t, List.prefix_refl _⟩) f ?_).trans ?_
    · exact congrArg (fun x : Option (Storage EtherGame) => (TRes.ofOpt x >>= fun st =>
        pure ⟨σ₁.withStorage st, List.prefix_refl _⟩ : TRes (Out EtherGame σ₁.H _))) ht
    refine (run_cons_map (σ := σ₁.withStorage t) (o := ⟨σ₂, List.prefix_refl _⟩) f ?_).trans ?_
    · rfl
    by_cases hp : PaidOut σ
    · rw [if_pos ⟨h, hp⟩]
      exact (run_cons_map (σ := σ₂) (s := .send _ _ _ _) f
        (send_accepted_run σ₂ .here (.env .msgSender rfl) (.local (.there .here)) hp)).trans rfl
    · rw [if_neg fun h => hp h.2]
      exact (run_cons_map (σ := σ₂) (s := .send _ _ _ _) f
        (send_refused_run σ₂ .here (.env .msgSender rfl) (.local (.there .here))
          (Bool.eq_false_iff.2 hp))).trans rfl
  · rw [if_neg fun x => h x.1]
    refine congrArg (Except.map _) (run_cons_error ?_)
    exact if_neg fun e => h (Subtype.ext (of_decide_eq_true e))

/-- A claim that is due returns, in the state `claim_run` names. -/
theorem claim_ok {σ : State EtherGame []} (h : AtWinner σ ∧ PaidOut σ) :
    ∃ o t, Prog.run σ claimBody = .ok o ∧
      σ.storage.save (.ofRoot "balance" rfl) (.prim (p := .uint) ⟨0, rfl⟩) = some t ∧
      o.st.drop claimBody.ext =
        (σ.withStorage t).pay σ.tx.msgSender (word σ.storage "balance").1 := by
  obtain ⟨t, ht, e⟩ := claim_run σ
  rw [if_pos h] at e
  cases hr : Prog.run σ claimBody with
  | ok o => rw [hr] at e; exact ⟨o, t, rfl, ht, Except.ok.inj e⟩
  | error => rw [hr] at e; cases e

/-- Any other claim reverts. -/
theorem claim_reverts {σ : State EtherGame []} (h : ¬ (AtWinner σ ∧ PaidOut σ)) :
    Prog.run σ claimBody = .error .revert := by
  obtain ⟨t, -, e⟩ := claim_run σ
  rw [if_neg h] at e
  cases hr : Prog.run σ claimBody with
  | ok o => rw [hr] at e; cases e
  | error => rw [hr] at e; exact congrArg Except.error (Except.error.inj e)

/-- **When the body of `claimReward` returns**: the caller is the winner, the contract holds `balance` and
the caller accepts it. -/
theorem claim_returns_iff (σ : State EtherGame []) : (∃ o, Prog.run σ claimBody = .ok o) ↔
    σ.tx.msgSender = word σ.storage "winner" ∧ (word σ.storage "balance").1 ≤ σ.selfBalance.1 ∧
      RecipientAccepts σ σ.tx.msgSender (word σ.storage "balance") := by
  rw [← canPay_iff]
  refine ⟨fun ⟨o, h⟩ => Classical.byContradiction fun hn => ?_, fun h => ?_⟩
  · rw [claim_reverts hn] at h; cases h
  · obtain ⟨o, _, h, -⟩ := claim_ok h; exact ⟨o, h⟩

/-- What `claimReward` ensures if it returns, by the calculus. -/
theorem claim_box : FunContract (CallRet.none (Γ := [])) claimBody .tt
    (.and claimEns keepsTarget) .box := by
  refine FunContract.ofValid' (args := Args.nil (Γ := [])) ?_
  unfold claimBody claimEns keepsTarget
  sol_symex; sol_close

/-- **The total specification of `claimReward`.** -/
theorem claim_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) claimBody claimReq claimEns keepsTarget := by
  refine ⟨fun σ h => ?_, fun σ h => ⟨.revert, ?_, .inl rfl⟩⟩
  · obtain ⟨o, _, hr, -⟩ := claim_ok ((claimReq_iff σ).1 h)
    have hb := claim_box σ trivial
    change Modality.box.afterRunTR _ ((Prog.run σ claimBody).map _) at hb
    show Modality.diamond.afterRunTR _ ((Prog.run σ claimBody).map _)
    rw [hr] at hb ⊢; exact hb
  · exact claim_reverts (mt (claimReq_iff σ).2 h)

/-- **The port's specification of `claimReward`** (`ensures net(msg.sender) ==
\old(net(msg.sender)) - \old(balance);` and the other clauses, under its premise
`msg.value == 0`) for a caller other than the contract. -/
theorem claim_net : ⊨ᶠ Fml.imp cdlIn![]{ ¬ msg.sender = this } spec!{ claimReward } := by
  sol_symex; sol_close

/-! ## A deposit that reaches the target, then the claim -/

/-- The two functions of the game; only `deposit` is payable. -/
def game : System EtherGame Unit Bool where
  deploy _ := .nil
  call
    | true => sol{ deposit(); }
    | false => sol{ claimReward(); }
  payable a := a

/-- **The condition on the funds**: the contract's Ether covers `balance`. -/
def Covered (w : World EtherGame) : Prop := (word w.storage "balance").1 ≤ w.balance.1

/-- A transaction whose body runs commits what the body leaves. -/
theorem game_run {w : World EtherGame} {a : Bool} {tx : TTx} {σ : State EtherGame []} {Δ : Ctx}
    {f : Name} {body : Prog EtherGame [] Δ} {o : Out EtherGame σ.H Δ}
    (hc : game.call a = .cons (.call f .nil .none body) .nil)
    (hp : a = true ∨ tx.msgValue.1 = 0) (he : w.enter tx = .ok σ)
    (h : Prog.run σ body = .ok o) : game.run w a tx = .ok (World.ofState o.st) := by
  have hn : (!game.payable a && tx.msgValue.1 != 0) = false := by
    rcases hp with rfl | hp
    · rfl
    · rw [hp]; exact Bool.and_false _
  have hs : Stmt.run σ (.call f .nil .none body) =
      .ok ⟨o.st.withEnv (Δ := []) (), (List.prefix_refl _).trans o.ext⟩ := by
    show (Prog.run σ body >>= fun o => _) = _
    rw [h]; rfl
  unfold System.run
  rw [hn, he]
  show (Prog.run σ (game.call a) >>= fun o => pure (World.ofState o.st)) = _
  rw [hc, Prog.run_cons_ok hs]
  rfl

/-- **Two transactions.** The deposit of one ether that brings `balance` to the target returns, and
so does the claim of the same caller after it, sent without value, if the contract's Ether covered
`balance` before the deposit (`funds`), that Ether plus the deposit is a `uint` (`fits`), and the
caller accepts the payout, which is the target. The claim leaves `balance` 0. -/
theorem deposit_then_claim {w : World EtherGame} {tx tx' : TTx}
    (one : tx.msgValue.1 = 1000000000000000000)
    (target : (word w.storage "balance").1 + 1000000000000000000 = (word w.storage "TARGET_AMOUNT").1)
    (funds : Covered w) (fits : w.balance.1 + tx.msgValue.1 < 2 ^ 256)
    (same : tx'.msgSender = tx.msgSender) (free : tx'.msgValue.1 = 0)
    (accepted : RecipientAccepts { w.observe with tx := tx' } tx.msgSender
      (word w.storage "TARGET_AMOUNT")) :
    ∃ w₁ w₂, game.run w true tx = .ok w₁ ∧ word w₁.storage "winner" = tx.msgSender ∧
      word w₁.storage "balance" = word w.storage "TARGET_AMOUNT" ∧
      game.run w₁ false tx' = .ok w₂ ∧ (word w₂.storage "balance").1 = 0 := by
  have hw := uint_bounds (word w.storage "TARGET_AMOUNT")
  obtain ⟨σ, he, hs, hb, hx⟩ : ∃ σ, w.enter tx = .ok σ ∧ σ.storage = w.storage ∧
      σ.selfBalance.1 = w.balance.1 + tx.msgValue.1 ∧ σ.tx = tx := by
    obtain ⟨_, e, -⟩ := Decide.uint_ofInt?_some
      (Int.add_nonneg (uint_bounds w.balance).1 (uint_bounds tx.msgValue).1) fits
    have he : ∃ σ, w.enter tx = .ok σ := by unfold World.enter; rw [e]; exact ⟨_, rfl⟩
    obtain ⟨σ, he⟩ := he
    obtain ⟨b, hb, rfl⟩ := World.enter_ok he
    exact ⟨_, he, Storage.resetTransient_none _ rfl, hb, rfl⟩
  have hreq := (depositReq_iff σ).2 (by rw [hs, hx, one, target]; exact ⟨rfl, hw.2, Int.le_refl _⟩)
  have hn := deposit_total.normal (Γ := []) σ hreq
  change Modality.diamond.afterRunTR _ ((Prog.run σ depositBody).map _) at hn
  cases hr : Prog.run σ depositBody with
  | error e => rw [hr] at hn; cases deposit_revertOnly σ e hr; cases hn.1
  | ok o =>
  rw [hr] at hn
  obtain ⟨⟨hbal, hwin, -⟩, hkeep⟩ := hn.1
  have hk := Prog.run_keeps depositBody hr
  have htx : o.st.tx = σ.tx := (Prog.run_frame (μ := .nonpayable) depositBody rfl 0 hr).1.tx
  obtain ⟨s, e, hs1⟩ := Decide.uint_ofInt?_some
    (Int.add_nonneg (uint_bounds (word σ.storage "balance")).1 (uint_bounds o.st.tx.msgValue).1)
    (by rw [hs, htx, hx, one, target]; exact hw.2)
  have hbal : word o.st.storage "balance" = s := by
    refine (holds_eq_of_eval ?_ ?_).1 hbal
    · rfl
    · exact e
  have hkeep : word o.st.storage "TARGET_AMOUNT" = word σ.storage "TARGET_AMOUNT" :=
    (holds_eq_of_eval rfl rfl).1 hkeep
  have hfull : word o.st.storage "balance" = word w.storage "TARGET_AMOUNT" := by
    rw [hbal]; apply Subtype.ext; rw [hs1, hs, htx, hx, one, target]
  have hwin : word o.st.storage "winner" = tx.msgSender :=
    ((holds_eq_of_eval rfl rfl).1 (hwin ((holds_eq_of_eval rfl rfl).2
      (hfull.trans (hkeep.trans (congrArg (word · "TARGET_AMOUNT") hs)).symm)))).trans
      (congrArg TTx.msgSender (htx.trans hx))
  have hf : o.st.selfBalance.1 = w.balance.1 + tx.msgValue.1 := by rw [← hb, hk.2.2]
  have hr' : Storage.resetTransient o.st.storage = o.st.storage := Storage.resetTransient_none _ rfl
  obtain ⟨o', t, h', ht, hd⟩ := claim_ok
    (σ := { (World.ofState o.st).observe with tx := tx' }) (by
      show tx'.msgSender = word (Storage.resetTransient (Storage.resetTransient o.st.storage)) _ ∧
        State.canPay _ tx'.msgSender
          (word (Storage.resetTransient (Storage.resetTransient o.st.storage)) _) = true
      rw [hr', hr', hwin, hfull, same, canPay_iff]
      refine ⟨rfl, ?_, accepted⟩
      show _ ≤ o.st.selfBalance.1
      unfold Covered at funds; omega)
  refine ⟨World.ofState o.st, _, game_run rfl (.inl rfl) he hr, ?_, ?_,
    game_run rfl (.inr free) (World.enter_zero _ _ free) h', ?_⟩
  · exact (congrArg (word · "winner") hr').trans hwin
  · exact (congrArg (word · "balance") hr').trans hfull
  · have hst : o'.st.storage = t := congrArg State.storage hd
    show (word (Storage.resetTransient o'.st.storage) "balance").1 = 0
    rw [Storage.resetTransient_none _ rfl, hst]
    have hz : some (t.get _) = _ := Storage.find_save_same ht
    exact congrArg (fun v : SVal (.prim .uint) => v.view.1) (Option.some.inj hz)

/-- info: 'Solidity.Examples.TotalSpecs.EtherGame.deposit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_total
/-- info: 'Solidity.Examples.TotalSpecs.EtherGame.deposit_needs_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_needs_target
/-- info: 'Solidity.Examples.TotalSpecs.EtherGame.claim_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claim_total
/-- info: 'Solidity.Examples.TotalSpecs.EtherGame.claim_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claim_run
/-- info: 'Solidity.Examples.TotalSpecs.EtherGame.claim_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claim_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.EtherGame.claim_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms claim_net
/-- info: 'Solidity.Examples.TotalSpecs.EtherGame.deposit_then_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_then_claim

end Solidity.Examples.TotalSpecs.EtherGame
