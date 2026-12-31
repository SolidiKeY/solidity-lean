import Solidity.Examples.Benchmark.EtherWallet
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# `EtherWallet`: when `withdraw` returns, for every amount

The port (`Examples/Benchmark/EtherWallet.lean`) proves the ledger clause of `withdraw` at the
values 40 and 30, and by three runs.  Here the amount is any simple expression, in any state.

* `withdraw_run`: the whole run.  `withdraw_returns_iff`, `withdraw_reverts`: it returns exactly
  when the caller is the owner and `State.canPay` holds (`canPay_iff`: the balance covers the
  amount and the recipient accepts it), and otherwise reverts.
* `withdraw_effect`, `withdraw_self`: what a returning call leaves, for an owner that is not the
  contract, and for one that is (nothing changes).
* `constructor_total`, `getBalance_total`: total specifications with `requires true`;
  `getBalance_run`: the whole run of `getBalance`.
  `withdraw_total`: one of `withdraw`, whose `requires` runs the payment;
  `withdraw_not_total_funded`: the owner and the funds alone are not enough.
* `runNet`, `runOverdrawn`, `runOther`: the port's three runs, from the theorems above.
* `withdraw_add`: withdrawing `x` and then `y` leaves the state that withdrawing `x + y` leaves,
  if both ways return.  `withdraw_add_returns_iff` says when, from the same state and
  for an owner that is not the contract, the single call returns if the two did; `add_refused`
  and `add_self` show that it can revert.

The recipient runs no code (`Prog.run`, not the callback semantics `ExecP`).
-/

namespace Solidity.Examples.TotalSpecs.EtherWallet

open Solidity.Examples.Benchmark.EtherWallet
open SumInvariants.Withdrawal (word eval_read find_word pay_balance Ends)
open MappingSum MappingSum.Runs PaymentConditions PaymentWitness
open Semantics (lookupBy)
open Taclets.LoopRun (run_cons_error)
open scoped Scoped
attribute [local semireducible] Path.append Path.index
local instance : InContract := ⟨EtherWallet⟩

variable {Γ : Ctx} {σ : State EtherWallet Γ}

def withdrawCall : Fml EtherWallet [] := dl!{ [ withdraw(x); ] true }
def ctorCall : Fml EtherWallet [] := dl!{ [ constructor(); ] true }
def balanceCall : Fml EtherWallet [] := dl!{ [ uint g = getBalance(); ] true }

/-- `require(msg.sender == owner); msg.sender.transfer(_amount);`. -/
abbrev withdrawBody : Prog EtherWallet [.val .uint] [.val .uint] := call_part% 2 withdrawCall

/-- `withdraw(a);`, in any context. -/
abbrev withdrawStmt (a : Simple EtherWallet Γ .uint) : Stmt EtherWallet Γ Γ :=
  .call "withdraw" (.snoc .nil .uint (.fresh "se" 1) (.simple a)) .none withdrawBody

/-- `withdraw(a);` as a program. -/
abbrev withdraw (a : Simple EtherWallet Γ .uint) : Prog EtherWallet Γ Γ :=
  .cons (withdrawStmt a) .nil

/-- The amount `n` as a literal. -/
abbrev lit (n : Word) : Simple EtherWallet Γ .uint := .lit n.1 n.2

/-- The owner in a state. -/
abbrev ownerOf (σ : State EtherWallet Γ) : Word := word σ.storage (.ofRoot "owner" rfl)

/-- The caller is the owner, and the model pays it `n`. -/
abbrev Allowed (σ : State EtherWallet Γ) (n : Word) : Prop :=
  σ.tx.msgSender = ownerOf σ ∧ σ.canPay σ.tx.msgSender n = true

/-! ## The run -/

/-- The body, on the amount in its parameter. -/
theorem body_run (τ : State EtherWallet [.val .uint]) :
    Prog.run τ withdrawBody = if Allowed τ τ.env.1 then
      .ok ⟨τ.pay τ.tx.msgSender τ.env.1.1, List.prefix_refl _⟩ else .error .revert := by
  have hc : ∀ {ha hq}, (Val.binop .eqB ha hq (.simple (.env .msgSender rfl))
      (.read (.root "owner" rfl)) : Val EtherWallet [.val .uint] .bool).evalT τ =
      .ok (decide (τ.tx.msgSender = ownerOf τ) : Bool) := by
    intro ha hq; show (_ >>= fun v => _ >>= _) = _
    rw [eval_read (p := .ofRoot "owner" rfl) rfl rfl]
    exact congrArg Except.ok (decide_eq_decide.2 Subtype.ext_iff.symm)
  have ht : Stmt.run τ (.transfer (.simple (.env .msgSender rfl)) (.simple (.local .here))) = _ :=
    transfer_run τ (.env .msgSender rfl) (.local .here)
  by_cases ho : τ.tx.msgSender = ownerOf τ
  · rw [Prog.run_cons_ok (o := ⟨τ, List.prefix_refl _⟩)
      (by show (_ >>= _) = _; rw [hc, decide_eq_true ho]; rfl)]
    by_cases hp : τ.canPay τ.tx.msgSender τ.env.1 = true
    · rw [Prog.run_cons_ok (ht.trans (if_pos hp)), if_pos ⟨ho, hp⟩]; rfl
    · rw [run_cons_error (ht.trans (if_neg hp)),
        if_neg fun h => hp h.2]; rfl
  · rw [run_cons_error (e := .revert)
      (by show (_ >>= _) = _; rw [hc, decide_eq_false ho]; rfl), if_neg fun h => ho h.1]

/-- **`withdraw(a);` in every state**: it pays the caller, or reverts. -/
theorem withdrawStmt_run (a : Simple EtherWallet Γ .uint) :
    (withdrawStmt a).run σ = if Allowed σ (a.evalT σ) then
      .ok ⟨σ.pay σ.tx.msgSender (a.evalT σ).1, List.prefix_refl _⟩ else .error .revert := by
  let τ : State EtherWallet [.val .uint] := σ.withEnv (a.evalT σ, ())
  show TRun.callFrom (rs := []) (ps := [.val .uint]) .none (Prog.ext withdrawBody)
    (fun τ => Prog.run τ withdrawBody) σ ⟨τ, List.prefix_refl _⟩ = _
  unfold TRun.callFrom; dsimp only
  rw [body_run τ]
  by_cases hc : Allowed σ (a.evalT σ)
  · rw [if_pos hc, if_pos (show Allowed τ τ.env.1 from hc)]
    show Except.ok (Out.mk ((τ.pay _ _).withEnv (TEnv.wk _ Γ σ.env)) _) = _
    rw [TEnv.wk_self]; rfl
  · rw [if_neg hc, if_neg (show ¬ Allowed τ τ.env.1 from hc)]; rfl

theorem withdraw_run (a : Simple EtherWallet Γ .uint) :
    Prog.run σ (withdraw a) = if Allowed σ (a.evalT σ) then
      .ok ⟨σ.pay σ.tx.msgSender (a.evalT σ).1, List.prefix_refl _⟩ else .error .revert := by
  by_cases hc : Allowed σ (a.evalT σ)
  · rw [Prog.run_cons_ok ((withdrawStmt_run a).trans (if_pos hc)), if_pos hc]; rfl
  · rw [run_cons_error ((withdrawStmt_run a).trans (if_neg hc)), if_neg hc]

/-- **When `withdraw(a);` returns**: exactly when the caller is the owner and the model's payment
condition `State.canPay` holds, for every amount. -/
theorem withdraw_returns_iff (a : Simple EtherWallet Γ .uint) :
    (∃ o, Prog.run σ (withdraw a) = .ok o) ↔
      σ.tx.msgSender = ownerOf σ ∧ σ.canPay σ.tx.msgSender (a.evalT σ) = true := by
  rw [withdraw_run]; split
  · exact ⟨fun _ => by assumption, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd h (by assumption)⟩

/-- The same with the payment condition written out. -/
theorem withdraw_returns_iff_funded (a : Simple EtherWallet Γ .uint) :
    (∃ o, Prog.run σ (withdraw a) = .ok o) ↔ σ.tx.msgSender = ownerOf σ ∧
      (a.evalT σ).1 ≤ σ.selfBalance.1 ∧ RecipientAccepts σ σ.tx.msgSender (a.evalT σ) := by
  rw [withdraw_returns_iff, canPay_iff]

/-- **The revert half**: in every other state the call reverts, without data. -/
theorem withdraw_reverts (a : Simple EtherWallet Γ .uint) (h : ¬ Allowed σ (a.evalT σ)) :
    Prog.run σ (withdraw a) = .error .revert := (withdraw_run a).trans (if_neg h)

/-! ## What a returning call leaves -/

/-- The state a returning call leaves. -/
theorem withdraw_state {a : Simple EtherWallet Γ .uint} {o} (h : Prog.run σ (withdraw a) = .ok o) :
    Allowed σ (a.evalT σ) ∧ o.st = σ.pay σ.tx.msgSender (a.evalT σ).1 := by
  have hc := (withdraw_returns_iff a).1 ⟨o, h⟩
  rw [withdraw_run, if_pos hc] at h; cases h; exact ⟨hc, rfl⟩

/-- **An owner that is not the contract**: the owner is kept, its ledger entry and the contract's
balance fall by the amount, and every other entry is kept. -/
theorem withdraw_effect {a : Simple EtherWallet Γ .uint} {o}
    (h : Prog.run σ (withdraw a) = .ok o) (hs : ownerOf σ ≠ σ.tx.selfAddress) :
    ownerOf o.st = ownerOf σ ∧
      netAt o.st (ownerOf σ) = netAt σ (ownerOf σ) - (a.evalT σ).1 ∧
      o.st.selfBalance.1 = σ.selfBalance.1 - (a.evalT σ).1 ∧
      ∀ k, k ≠ ownerOf σ → netAt o.st k = netAt σ k := by
  obtain ⟨⟨ho, hp⟩, he⟩ := withdraw_state h
  have hs' : ¬ (ownerOf σ).1 = σ.tx.selfAddress.1 := fun e => hs (Subtype.ext e)
  rw [he, ho]
  refine ⟨rfl, ?_, ?_, fun k hk => ?_⟩
  · rw [net_pay, if_neg hs]
  · rw [pay_balance ((canPay_iff _ _ _).1 hp).1, if_neg hs]
  · simp only [netAt, State.pay, if_neg hs', Semantics.lookupBy_setBy_ne hk]

/-- **An owner that is the contract** pays itself: a returning call changes nothing. -/
theorem withdraw_self {a : Simple EtherWallet Γ .uint} {o}
    (h : Prog.run σ (withdraw a) = .ok o) (hs : ownerOf σ = σ.tx.selfAddress) : o.st = σ := by
  obtain ⟨⟨ho, -⟩, he⟩ := withdraw_state h
  rw [he, ho, hs]; simp only [State.pay, if_true]

/-! ## Total specifications -/

/-- `requires` of `withdraw`: the caller is the owner, and the payment, run alone, returns. -/
def withdrawReq : Fml EtherWallet [.val .uint] :=
  cdlIn![uint se1]{ msg.sender == owner ∧ ⟨ msg.sender.transfer(se1); ⟩ true }

/-- `msg.sender == owner`, read in a state. -/
theorem holds_owner (τ : State EtherWallet [.val .uint]) :
    holds τ cdlIn![uint se1]{ msg.sender == owner } ↔ τ.tx.msgSender = ownerOf τ := by
  show Tm.denote τ (.app0 (.env .msgSender)) = Tm.denote τ (.app2 .find (.app0 .storage)
    (.app0 (.root "owner" rfl))) ↔ _
  rw [show Tm.denote τ _ = _ from Tm.agreeB_sound (.app0 (.env .msgSender)) rfl τ,
    show Tm.denote τ _ = _ from Tm.agreeB_sound (.app2 .find (.app0 .storage)
    (.app0 (.root "owner" rfl))) rfl τ]
  have hf := find_word τ.storage (p := .ofRoot "owner" rfl) rfl
  show some τ.tx.msgSender = (τ.storage.find (.ofRoot "owner" rfl)).bind (some ·.view) ↔ _
  rw [hf]; exact ⟨Option.some.inj, congrArg some⟩

/-- `withdrawReq` is the condition of the run. -/
theorem withdrawReq_iff (τ : State EtherWallet [.val .uint]) :
    holds τ withdrawReq ↔ Allowed τ τ.env.1 := by
  refine and_congr (holds_owner τ) ?_
  rw [holds_modal_cons_iff]
  have ht : Stmt.run τ (.transfer (.simple (.env .msgSender rfl)) (.simple (.local .here))) = _ :=
    transfer_run τ (.env .msgSender rfl) (.local .here)
  unfold Stmt.runSt; rw [ht]
  show _ ↔ τ.canPay (Simple.evalT τ (.env .msgSender rfl)) (Simple.evalT τ (.local .here)) = true
  split
  · exact iff_of_true ⟨⟨trivial, fun h => nomatch h⟩, fun h => nomatch h⟩ (by assumption)
  · exact iff_of_false (fun h => nomatch h.1) (by assumption)

/-- `requires true; ensures owner == msg.sender;` of the constructor, the ledger kept. -/
theorem constructor_total :
    TotalSpec (call_part% 1 ctorCall) (call_part% 2 ctorCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet]{ find(storage, owner) = msg.sender }
      cdlIn![old, oldNet]{ ∀ uint k; net(k) = net(oldNet, k) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 ctorCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-- `requires true; ensures \result == address(this).balance;` of `getBalance`, the owner and the
ledger kept.  The balance is read after the call, since a specification has no snapshot of it;
`getBalance_run` says that the call keeps it. -/
theorem getBalance_total :
    TotalSpec (call_part% 1 balanceCall) (call_part% 2 balanceCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ res = address(this).balance }
      cdlIn![old, oldNet, uint res]{ find(storage, owner) = find(old, owner) ∧
        (∀ uint k; net(k) = net(oldNet, k)) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 balanceCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `getBalance` returns in every state with the balance as its result and nothing else changed. -/
theorem getBalance_run (τ : State EtherWallet [.val .uint]) :
    Prog.run τ (call_part% 2 balanceCall) =
      .ok ⟨τ.withEnv (τ.selfBalance, ()), List.prefix_refl _⟩ := rfl

/-- **`withdraw` as a total specification**: `requires` is `withdrawReq`; an owner that is not the
contract has the amount booked to it, and the owner and every other entry are kept.  Where
`requires` fails, the call reverts. -/
theorem withdraw_total :
    TotalSpec (call_part% 1 withdrawCall) withdrawBody withdrawReq
      cdlIn![uint se1, old, oldNet]{ owner != this → net(owner) = net(oldNet, owner) - se1 }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = find(old, owner) ∧
        (∀ uint k; (k != owner → net(k) = net(oldNet, k))) } := by
  have box : FunContract (call_part% 1 withdrawCall) withdrawBody withdrawReq
      (.and cdlIn![uint se1, old, oldNet]{ owner != this → net(owner) = net(oldNet, owner) - se1 }
        cdlIn![uint se1, old, oldNet]{ find(storage, owner) = find(old, owner) ∧
          (∀ uint k; (k != owner → net(k) = net(oldNet, k))) }) .box := by
    refine FunContract.ofValid' (args := call_part% 0 withdrawCall) ?_
    sol_symex; sol_close
  refine ⟨fun τ hq => ?_, fun τ hq => ⟨.revert, ?_, .inl rfl⟩⟩
  · have hb := box τ hq
    unfold FunContract at *
    have hr : Prog.run (CallRet.enterT (call_part% 1 withdrawCall) τ).st withdrawBody = _ :=
      (body_run τ).trans (if_pos ((withdrawReq_iff τ).1 hq))
    rw [hr] at hb ⊢; exact hb
  · exact (body_run τ).trans (if_neg fun h => hq ((withdrawReq_iff τ).2 h))

/-! ## The port's runs -/

/-- What the constructor and the 100 wei after it leave of the state the port's runs start in. -/
theorem deployed_facts : ∃ σ, deployed = some σ ∧ ownerOf σ = ⟨7, rfl⟩ ∧
    σ.tx = { msgSender := ⟨7, rfl⟩ } ∧ σ.selfBalance = ⟨100, rfl⟩ ∧ netAt σ ⟨7, rfl⟩ = 0 := by
  have h : Ends (State.deploy EtherWallet { msgSender := ⟨7, rfl⟩ }) (Prog.runC ctorCore) True
      fun t => ownerOf t = ⟨7, rfl⟩ ∧ t.tx = { msgSender := ⟨7, rfl⟩ } ∧ netAt t ⟨7, rfl⟩ = 0 := by
    unfold ctorCore; simp only [Prog.runC, Stmt.runC]
    exact .call (args := .nil) rfl (.assign (.ofRoot "owner" rfl) fun t hs =>
      .nil trivial fun _ => ⟨Subtype.ext (read_save hs), rfl, rfl⟩)
  obtain ⟨o, hr⟩ := h.of_steps.iff.2 trivial
  obtain ⟨-, ho, ht, hn⟩ := h.of_steps.ok hr
  refine ⟨{ o.st with selfBalance := ⟨100, rfl⟩ }, ?_, ho, ht, rfl, hn⟩
  have e : Contract.deployT EtherWallet ctorCore { msgSender := ⟨7, rfl⟩ } = .ok o.st := by
    show (Prog.run _ _ >>= _) = _; rw [hr]; rfl
  unfold deployed; rw [e]; rfl

/-- `withdrawRunNet` of the port: `7` withdraws 30 of 100. -/
theorem runNet : (deployed.bind fun σ => (Prog.run σ withdrawCore).toOption.map fun o =>
    ((lookupBy (⟨7, rfl⟩ : PrimTy.uint.Denote) o.st.net).getD 0, o.st.selfBalance.1)) =
      some (-30, 70) := by
  obtain ⟨σ, hd, ho, ht, hb, hn⟩ := deployed_facts
  obtain ⟨o, hr⟩ := (withdraw_returns_iff_funded (σ := σ) (lit ⟨30, rfl⟩)).2
    ⟨by rw [ht, ho], by rw [hb]; exact (by decide : (30 : Int) ≤ 100),
      by unfold RecipientAccepts; rw [ht]; rfl⟩
  obtain ⟨-, he, hv, -⟩ := withdraw_effect hr (by
    rw [ho, ht]; exact fun e => absurd (congrArg Subtype.val e) (by decide : (7 : Int) ≠ 0))
  rw [ho, hn] at he; rw [hb] at hv
  rw [hd, Option.bind_some, show Prog.run σ withdrawCore = .ok o from hr]
  exact congrArg some (Prod.ext he hv)

/-- `withdrawRunOverdrawn` of the port: 130 of 100. -/
theorem runOverdrawn :
    (deployed.map fun σ => (Prog.run σ overdrawCore).halt?) = some (some .revert) := by
  obtain ⟨σ, hd, -, -, hb, -⟩ := deployed_facts
  have hr := withdraw_reverts (σ := σ) (lit ⟨130, rfl⟩) fun h =>
    absurd ((canPay_iff _ _ _).1 h.2).1 (by rw [hb]; exact (by decide : ¬ (130 : Int) ≤ 100))
  rw [hd, Option.map_some, show Prog.run σ overdrawCore = _ from hr]; rfl

/-- `withdrawRunOther` of the port: `3` is not the owner. -/
theorem runOther : (deployed.map fun σ => (Prog.run { σ with tx := { msgSender := ⟨3, rfl⟩ } }
    withdrawCore).halt?) = some (some .revert) := by
  obtain ⟨σ, hd, ho, -⟩ := deployed_facts
  have hr := withdraw_reverts (σ := { σ with tx := { msgSender := ⟨3, rfl⟩ } }) (lit ⟨30, rfl⟩)
    fun h => absurd (congrArg Subtype.val (h.1.trans ho)) (by decide : (3 : Int) ≠ 7)
  rw [hd, Option.map_some, show Prog.run _ withdrawCore = _ from hr]; rfl

/-! ## Two withdrawals -/

/-- Two payments to one account are one payment of the sum. -/
theorem pay_pay {k x y : Word} (hx : x.1 ≤ σ.selfBalance.1) :
    (σ.pay k x.1).pay k y.1 = σ.pay k (x.1 + y.1) := by
  by_cases hs : k.1 = σ.tx.selfAddress.1
  · simp only [State.pay, if_pos hs]
  · have hb := word_bounds σ.selfBalance; have h0 := word_bounds x
    unfold Semantics.uintBound at hb
    simp only [State.pay, if_neg hs, Semantics.lookupBy_setBy_self, Option.getD_some,
      Semantics.setBy_setBy_self, uintOfNat_val (show (σ.selfBalance.1 - x.1).toNat < _ by omega)]
    congr 2 <;> omega

/-- `withdraw(x); withdraw(y);`. -/
abbrev withdrawTwo (x y : Word) : Prog EtherWallet Γ Γ :=
  .cons (withdrawStmt (lit x)) (withdraw (lit y))

/-- Two withdrawals that return: each was allowed where it started. -/
theorem withdrawTwo_state {x y : Word} {o} (h : Prog.run σ (withdrawTwo x y) = .ok o) :
    Allowed σ x ∧ Allowed (σ.pay σ.tx.msgSender x.1) y ∧
      o.st = (σ.pay σ.tx.msgSender x.1).pay σ.tx.msgSender y.1 := by
  by_cases hx : Allowed σ x
  · rw [Prog.run_cons_ok ((withdrawStmt_run (lit x)).trans (if_pos hx))] at h
    cases hy : Prog.run (σ.pay σ.tx.msgSender x.1) (withdraw (lit y)) with
    | error e => erw [hy] at h; cases h
    | ok o' =>
      erw [hy] at h; cases h
      exact ⟨hx, withdraw_state hy⟩
  · rw [run_cons_error ((withdrawStmt_run (lit x)).trans (if_neg hx))] at h; cases h

/-- **Withdrawing `x` and then `y` has the effect of withdrawing `x + y`**, if both ways return:
the same state, whether or not the owner is the contract. -/
theorem withdraw_add {x y z : Word} (hz : z.1 = x.1 + y.1) {o₂ o}
    (h₂ : Prog.run σ (withdrawTwo x y) = .ok o₂)
    (h : Prog.run σ (withdraw (lit z)) = .ok o) : o₂.st = o.st := by
  obtain ⟨hx, -, e₂⟩ := withdrawTwo_state h₂
  rw [e₂, (withdraw_state h).2, pay_pay ((canPay_iff _ _ _).1 hx.2).1, ← hz]; rfl

/-- Where two withdrawals return, for an owner that is not the contract, the single one, from the
same state, returns exactly when the recipient accepts `x + y`: the balance covers it. -/
theorem withdraw_add_returns_iff {x y z : Word} (hz : z.1 = x.1 + y.1) {o₂}
    (h₂ : Prog.run σ (withdrawTwo x y) = .ok o₂) (hs : ownerOf σ ≠ σ.tx.selfAddress) :
    (∃ o, Prog.run σ (withdraw (lit z)) = .ok o) ↔ RecipientAccepts σ σ.tx.msgSender z := by
  obtain ⟨hx, hy, -⟩ := withdrawTwo_state h₂
  have hb := ((canPay_iff _ _ _).1 hy.2).1
  rw [pay_balance ((canPay_iff _ _ _).1 hx.2).1, hx.1, if_neg hs] at hb
  rw [withdraw_returns_iff_funded]
  exact ⟨fun h => h.2.2, fun h => ⟨hx.1, by show z.1 ≤ _; omega, h⟩⟩

/-! ## Controls -/

/-- The owner 0 calls the wallet at `self`, which holds 5; it refuses a payment of 5. -/
def refusing (self : Word) : State EtherWallet [] :=
  { State.init EtherWallet with
    selfBalance := ⟨5, rfl⟩
    tx := { selfAddress := self, ext := [(sendKey ⟨0, rfl⟩ ⟨5, rfl⟩, .error [])] } }

/-- From `refusing self`, `withdraw(x); withdraw(y);` returns and `withdraw(z);` reverts. -/
abbrev OnlyTwo (self x y z : Word) : Prop :=
  (Prog.run (refusing self) (withdrawTwo x y)).halt? = none ∧
    (Prog.run (refusing self) (withdraw (lit z))).halt? = some .revert

/-- **The premise of `withdraw_add` that the single call returns is needed**: 2 and then 3 are
paid, and 5, which the recipient refuses, reverts. -/
theorem add_refused : OnlyTwo ⟨9, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ ⟨5, rfl⟩ := by decide +kernel

/-- An owner that is the contract withdraws 3 of 5 twice, and cannot withdraw 6. -/
theorem add_self : OnlyTwo ⟨0, rfl⟩ ⟨3, rfl⟩ ⟨3, rfl⟩ ⟨6, rfl⟩ := by decide +kernel

/-- **The owner and the funds alone are not enough**, whatever is ensured: a recipient that refuses
the payment makes the call revert. -/
theorem withdraw_not_total_funded {ens frame : Fml EtherWallet (Olds ++ [.val .uint])} :
    ¬ TotalSpec (call_part% 1 withdrawCall) withdrawBody
      cdlIn![uint se1]{ msg.sender == owner ∧ se1 <= address(this).balance } ens frame := by
  let τ : State EtherWallet [.val .uint] := (refusing ⟨9, rfl⟩).withEnv (⟨5, rfl⟩, ())
  refine TotalSpec.not_of_reverts τ ⟨(holds_owner τ).2 (by decide +kernel), ?_⟩
    ⟨.revert, (body_run τ).trans (if_neg fun h => absurd h.2 (by decide +kernel)), .inl rfl⟩
  exact (rfl : Tm.denote τ _ = _)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_reverts
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_effect
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_self
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.constructor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_total
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.getBalance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getBalance_total
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_total
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.runNet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runNet
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.runOverdrawn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runOverdrawn
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.runOther' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runOther
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_add
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_add_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_add_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.add_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms add_refused
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.add_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms add_self
/-- info: 'Solidity.Examples.TotalSpecs.EtherWallet.withdraw_not_total_funded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_not_total_funded

end Solidity.Examples.TotalSpecs.EtherWallet
