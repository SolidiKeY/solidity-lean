import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Examples.Benchmark.SolkeyGames.EtherStore

/-!
# EtherStore: the contract's funds cover the sum of all credits

`Solvent`: `sum(balances)`, the exact `MapSlot.sum`, is at most the contract's own funds
(`State.selfBalance`). It is an inequality because Ether can reach a contract without `deposit`.
The port `Benchmark/SolkeyGames/EtherStore.lean` and its verdicts are unchanged. Each theorem is
about one call; no sequence of calls is defined here.

**The re-entrancy of this contract is not covered.** `withdraw` pays before it zeroes the credit,
which is what the published attack uses. The statements read the default payment (`Prog.run`), in
which the receiver runs no code. Nothing here says that the contract is safe with callbacks.

**How the port books `msg.value`.** Not in the body of `deposit`, which raises the caller's credit
and leaves the funds alone (`deposit_exact`), but in the update that `deposit_obligation` puts
before the call: `net := store(net, at(msg.sender), net(msg.sender) + msg.value) ‖
selfBalance := selfBalance + msg.value`. `port_books` states the `selfBalance` part, and
`deposit_keeps` goes from the state before that booking to the state after the call
(`port_deposit_keeps` puts the two together). The booking credits every sender alike. For the
contract calling its own `deposit` that is wrong, since no Ether moves: there `deposit_keeps` holds
only by that credit, and `deposit_solvent_iff` is the exact premise without it.

**The contract withdrawing from itself.** A payment to oneself books nothing (`State.pay`): the sum
falls by the credit and the funds stay (`withdraw_keeps_self`). For any other caller both fall by
the credit (`withdraw_keeps_other`).

**Control.** `Uncleared` has only a `withdraw` that pays and leaves the credit;
`uncleared_breaks` is a run of it from a solvent state to one that is not, and `cleared_keeps` runs
the port on the same numbers.
-/

namespace Solidity.Examples.SumInvariants.EtherStore
open MappingSum MappingSum.Runs Operations Solidity.Examples.Benchmark.SolkeyGames.EtherStore
attribute [local irreducible] bsum
attribute [local semireducible] Path.append Path.index

/-! ## Solvency, for any contract with this mapping -/
section Any
variable {C : Contract} {Γ : Ctx} {σ τ : State C Γ}
/-- `balances`. -/
abbrev credits (hm : C.rootType "balances" = some MapTy) : MapSlot C := ⟨_, hm⟩
variable {hm : C.rootType "balances" = some MapTy}
/-- **The invariant**: the sum of all credits is at most the contract's own funds. -/
def Solvent (hm : C.rootType "balances" = some MapTy) (σ : State C Γ) : Prop :=
  (credits hm).sum σ.storage ≤ σ.selfBalance.val
/-- What `balances[k]` holds. -/
abbrev credit (hm : C.rootType "balances" = some MapTy) (σ : State C Γ) (k : Word) : Word :=
  (credits hm).entry σ.storage k
/-- **A single credit is at most the contract's funds.** -/
theorem credit_le_funds (h : Solvent hm σ) (k : Word) :
    (credit hm σ k).val ≤ σ.selfBalance.val := Int.le_trans ((credits hm).le_sum _ k) h
/-- **The funds always suffice for the caller's credit**: if paying it out fails, the receiver
refused it. -/
theorem caller_funded (h : Solvent hm σ) :
    (credit hm σ σ.tx.msgSender).val ≤ σ.selfBalance.val ∧
    (σ.canPay σ.tx.msgSender (credit hm σ σ.tx.msgSender) = false →
      ∃ r, Semantics.lookupBy (sendKey σ.tx.msgSender (credit hm σ σ.tx.msgSender)) σ.tx.ext =
        some r ∧ ∀ v, r ≠ .ok v) := by
  have hf := credit_le_funds h σ.tx.msgSender
  refine ⟨hf, fun hp => ?_⟩
  unfold State.canPay at hp; rw [decide_eq_true hf, Bool.true_and] at hp
  split at hp
  · cases hp
  · cases hp
  · rename_i r hn e; exact ⟨r, e, fun v hv => hn v hv⟩
/-- A `send`, by its flag: `true` after a funded and accepted payment, `false` with nothing paid. -/
theorem sendPaid {R : State C Γ → Prop} {pv : Idx Γ (.val .bool)} {r a : Val C Γ .uint}
    (h : ∀ addr amt, r.evalT σ = .ok addr → a.evalT σ = .ok amt → σ.canPay addr amt = true →
      R ((σ.pay addr amt.1).setLocal pv (true : Bool)))
    (refused : R (σ.setLocal pv (false : Bool))) : After σ (TRun.send pv r a) R := by
  intro o hr; obtain ⟨addr, h₁, hr⟩ := tbind_ok_inv hr; obtain ⟨amt, h₂, hr⟩ := tbind_ok_inv hr
  cases hr; unfold Solidity.sendT
  cases hp : σ.canPay addr amt with
  | true => exact h _ _ h₁ h₂ hp
  | false => exact refused
end Any

/-! ## What a committed call did -/
/-- `deposit();`. -/ abbrev depositCall := sumCall[EtherStore]{ deposit }
/-- `withdraw();`. -/ abbrev withdrawCall := sumCall[EtherStore]{ withdraw }
/-- The body of `deposit` leaves the funds alone; the caller's credit and the sum both rise by
`msg.value`. -/
theorem deposit_exact {σ : State EtherStore _} {o} (run : Prog.run σ depositCall = .ok o) :
    o.st.selfBalance = σ.selfBalance ∧
    (credits rfl).sum o.st.storage = (credits rfl).sum σ.storage + σ.tx.msgValue.val ∧
    (credit rfl o.st σ.tx.msgSender).val =
      (credit rfl σ σ.tx.msgSender).val + σ.tx.msgValue.val := by
  refine runs (Q := fun t => t.selfBalance = σ.selfBalance ∧
    (credits rfl).sum t.storage = (credits rfl).sum σ.storage + σ.tx.msgValue.val ∧
    (credit rfl t σ.tx.msgSender).val =
      (credit rfl σ σ.tx.msgSender).val + σ.tx.msgValue.val) ?_ run
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply invokeAt; intro a ha
  apply seq; apply mapOp; intro v t hc hs
  apply MappingSum.done; intro x; apply MappingSum.done
  refine ⟨rfl, ((credits rfl).sum_save _ _ _ _ hs).trans ?_,
    (read_save hs).trans (Accounting.checked hc)⟩
  rw [Accounting.checked hc]
  show (credits rfl).sum σ.storage - ?x + (?x + σ.tx.msgValue.val) = _; omega
/-- What a `withdraw` that returned did to the caller's credit, the sum and the funds. -/
structure Withdrew {Γ Δ : Ctx} (σ : State EtherStore Γ) (t : State EtherStore Δ) : Prop where
  positive : 0 < (credit rfl σ σ.tx.msgSender).val
  funded : (credit rfl σ σ.tx.msgSender).val ≤ σ.selfBalance.val
  cleared : (credit rfl t σ.tx.msgSender).val = 0
  sum : (credits rfl).sum t.storage =
    (credits rfl).sum σ.storage - (credit rfl σ σ.tx.msgSender).val
  funds : t.selfBalance.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
    else σ.selfBalance.val - (credit rfl σ σ.tx.msgSender).val
/-- Every `withdraw` that returns. -/
theorem withdraw_exact {σ : State EtherStore _} {o} (run : Prog.run σ withdrawCall = .ok o) :
    Withdrew σ o.st := by
  refine runs (Q := Withdrew σ) ?_ run
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply invokeAt; intro a ha
  apply seq; apply declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  apply seq; apply requireTrue; intro hpos
  apply seq; apply MappingSum.decl; intro s
  apply seq; apply sendPaid
  · intro addr amt hr ha hp; cases hr; cases ha
    have hf := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1
    apply seq; apply requireTrue; intro _
    apply seq; apply assignVal; intro r v t hr hv hs; cases hr; cases hv
    apply MappingSum.done; intro x; apply MappingSum.done
    exact ⟨of_decide_eq_true (Except.ok.inj hpos), hf, read_save hs,
      ((credits rfl).sum_save _ _ _ _ hs).trans (Int.add_zero _), pay_balance hf⟩
  · apply seq; apply requireTrue; intro h; cases h

/-! ## Deposit -/
/-- `t` is `σ` with `msg.value` received: the funds grow by it, storage and transaction stay. -/
structure Booked {Γ Δ : Ctx} (σ : State EtherStore Γ) (t : State EtherStore Δ) : Prop where
  storage : t.storage = σ.storage
  tx : t.tx = σ.tx
  funds : t.selfBalance.val = σ.selfBalance.val + σ.tx.msgValue.val
/-- **How the port books the received value**: `deposit_obligation` is an update `U` before the
call, and every state `U` leads to has `msg.value` booked. -/
theorem port_books : ∃ pre U post,
    deposit_obligation = .imp pre (.upd .box U (.modal .box depositCall .nil post)) ∧
    ∀ (σ : State EtherStore []) g t, U.Lands σ g t → Booked σ t := by
  refine ⟨_, _, _, rfl, fun σ g t h => ?_⟩
  obtain ⟨hg, hl, _⟩ := h
  obtain ⟨b, hb, hg⟩ := Option.bind_eq_some_iff.mp (show Option.bind _ _ = some g from hg)
  cases hg
  exact ⟨congrArg State.storage hl, congrArg State.tx hl,
    (congrArg (fun t : State EtherStore [] => t.selfBalance.val) hl).trans
      (Accounting.checked hb)⟩
/-- **The exact premise of `deposit`**: when the body starts, the funds cover the credits and
`msg.value`. -/
theorem deposit_solvent_iff {σ : State EtherStore _} {o}
    (run : Prog.run σ depositCall = .ok o) :
    Solvent rfl o.st ↔ (credits rfl).sum σ.storage + σ.tx.msgValue.val ≤ σ.selfBalance.val := by
  obtain ⟨hb, hs, _⟩ := deposit_exact run; unfold Solvent; rw [hb, hs]
/-- **`deposit` keeps the invariant**, from the state `σ` before the value is booked. -/
theorem deposit_keeps {Γ : Ctx} {σ : State EtherStore Γ} {t : State EtherStore _} {o}
    (h : Solvent rfl σ) (booked : Booked σ t) (run : Prog.run t depositCall = .ok o) :
    Solvent rfl o.st := by
  rw [deposit_solvent_iff run, booked.storage, booked.tx, booked.funds]
  exact Int.add_le_add_right h _
/-- `deposit_keeps` at the update of `deposit_obligation`. -/
theorem port_deposit_keeps : ∃ pre U post,
    deposit_obligation = .imp pre (.upd .box U (.modal .box depositCall .nil post)) ∧
    ∀ (σ : State EtherStore []) g t o, Solvent rfl σ → U.Lands σ g t →
      Prog.run t depositCall = .ok o → Solvent rfl o.st :=
  let ⟨pre, U, post, e, h⟩ := port_books
  ⟨pre, U, post, e, fun σ g t _ hi hl run => deposit_keeps hi (h σ g t hl) run⟩

/-! ## Withdraw -/
/-- **The contract withdrawing its own credit**: the funds stay and the sum falls
by the credit. -/
theorem withdraw_keeps_self {σ : State EtherStore _} {o} (h : Solvent rfl σ)
    (self : σ.tx.msgSender = σ.tx.selfAddress) (run : Prog.run σ withdrawCall = .ok o) :
    Solvent rfl o.st ∧ o.st.selfBalance.val = σ.selfBalance.val ∧
    (credits rfl).sum o.st.storage =
      (credits rfl).sum σ.storage - (credit rfl σ σ.tx.msgSender).val := by
  have w := withdraw_exact run; have hf := w.funds; rw [if_pos self] at hf
  have := w.positive; have := w.sum; unfold Solvent at *; exact ⟨by omega, hf, w.sum⟩
/-- **Anyone else withdrawing**: the funds and the sum both fall by the credit. -/
theorem withdraw_keeps_other {σ : State EtherStore _} {o} (h : Solvent rfl σ)
    (other : σ.tx.msgSender ≠ σ.tx.selfAddress) (run : Prog.run σ withdrawCall = .ok o) :
    Solvent rfl o.st ∧
    o.st.selfBalance.val = σ.selfBalance.val - (credit rfl σ σ.tx.msgSender).val ∧
    (credits rfl).sum o.st.storage =
      (credits rfl).sum σ.storage - (credit rfl σ σ.tx.msgSender).val := by
  have w := withdraw_exact run; have hf := w.funds; rw [if_neg other] at hf
  have := w.sum; unfold Solvent at *; exact ⟨by omega, hf, w.sum⟩
/-- **`withdraw` keeps the invariant whenever it returns.** -/
theorem withdraw_keeps : KeepsState (Solvent (C := EtherStore) rfl) withdrawCall :=
  fun σ _ h run => if e : σ.tx.msgSender = σ.tx.selfAddress
    then (withdraw_keeps_self h e run).1 else (withdraw_keeps_other h e run).1

/-! ## Control: paying without clearing the credit -/
/-- Only the mapping and `withdraw` of `EtherStore`, without `balances[msg.sender] = 0` and without
specifications. -/
def Uncleared : Contract := contract!{
  mapping(address => uint256) public balances;
  function withdraw() public {
    uint256 bal = balances[msg.sender];
    require(bal > 0);
    (bool sent, ) = msg.sender.call{value: bal}("");
    require(sent);
  }
}
/-- `withdraw();` of `Uncleared`. -/ abbrev unclearedCall := sumCall[Uncleared]{ withdraw }
/-- Every such `withdraw` that returns: the storage stays, and the funds fall unless the caller
is the contract. -/
theorem uncleared_exact {σ : State Uncleared _} {o} (run : Prog.run σ unclearedCall = .ok o) :
    o.st.storage = σ.storage ∧
    o.st.selfBalance.val = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
      else σ.selfBalance.val - (credit rfl σ σ.tx.msgSender).val := by
  refine runs (Q := fun t => t.storage = σ.storage ∧ t.selfBalance.val =
    if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.val
      else σ.selfBalance.val - (credit rfl σ σ.tx.msgSender).val) ?_ run
  simp only [Prog.runC, Stmt.runC]
  apply seq; apply invokeAt; intro a ha
  apply seq; apply declVal; intro v hv; rw [MapSlot.evalEntry] at hv; cases hv
  apply seq; apply requireTrue; intro _
  apply seq; apply MappingSum.decl; intro s
  apply seq; apply sendPaid
  · intro addr amt hr ha hp; cases hr; cases ha
    apply seq; apply requireTrue; intro _
    apply MappingSum.done; intro x; apply MappingSum.done
    exact ⟨rfl, pay_balance (of_decide_eq_true (Bool.and_eq_true_iff.1 hp).1)⟩
  · apply seq; apply requireTrue; intro h; cases h
/-- The address `7` withdraws from the contract at `9`, which holds `5` and owes `5` to `7`. -/
def owing (C : Contract) (hm : C.rootType "balances" = some MapTy) (Γ : Ctx)
    (env : TEnv C [] Γ) : State C Γ :=
  { storage := ((Storage.init C).save ((credits hm).cell ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)).getD
      (Storage.init C), H := [], heap := Heap.empty, env, selfBalance := ⟨5, rfl⟩,
    tx := { msgSender := ⟨7, rfl⟩, selfAddress := ⟨9, rfl⟩ } }
/-- The sum in it is `5`, all of it the credit of `7`. -/
theorem owing_sum {C : Contract} {hm : C.rootType "balances" = some MapTy} {Γ : Ctx}
    {env : TEnv C [] Γ} : (credits hm).sum (owing C hm Γ env).storage = 5 ∧
      (credit hm (owing C hm Γ env) ⟨7, rfl⟩).val = 5 := by
  obtain ⟨t, ht⟩ := Storage.save_of_find
    ((credits hm).find_entry (Storage.init C) ⟨7, rfl⟩) (.prim ⟨5, rfl⟩)
  have h₀ := (credits hm).le_sum (Storage.init C) ⟨7, rfl⟩
  have h₁ := (bounds (Storage.init C) ((credits hm).cell ⟨7, rfl⟩)).1
  have h := (credits hm).sum_save _ _ _ _ ht; rw [(credits hm).initial] at h h₀
  have e : (owing C hm Γ env).storage = t := by unfold owing; dsimp only; rw [ht]; rfl
  unfold credit; rw [e]; refine ⟨h.trans ?_, read_save ht⟩; show 0 - _ + (5 : Int) = 5; omega
theorem owing_solvent {C : Contract} {hm : C.rootType "balances" = some MapTy} {Γ : Ctx}
    {env : TEnv C [] Γ} : Solvent hm (owing C hm Γ env) := Int.le_of_eq owing_sum.1
/-- **Without the clearing, solvency breaks**: from a solvent state the call returns, the contract
holds nothing and still owes `5`. -/
theorem uncleared_breaks : Solvent rfl (owing Uncleared rfl [] ()) ∧
    ∃ o, Prog.run (owing Uncleared rfl [] ()) unclearedCall = .ok o ∧ o.st.selfBalance.val = 0 ∧
      (credits rfl).sum o.st.storage = 5 ∧ ¬ Solvent rfl o.st := by
  have ok : (Prog.run (owing Uncleared rfl [] ()) unclearedCall).isOk = true := by decide +kernel
  refine ⟨owing_solvent, ?_⟩
  cases hr : Prog.run (owing Uncleared rfl [] ()) unclearedCall with
  | error => rw [hr] at ok; cases ok
  | ok o =>
    obtain ⟨hs, hb⟩ := uncleared_exact hr
    have h5 := owing_sum (C := Uncleared) (hm := rfl) (Γ := []) (env := ())
    have hs' := (congrArg (credits rfl).sum hs).trans h5.1
    have hb' : o.st.selfBalance.val = 0 := by
      rw [hb, if_neg (by decide)]
      show 5 - (credit rfl (owing Uncleared rfl [] ()) ⟨7, rfl⟩).val = 0; rw [h5.2]; rfl
    refine ⟨o, rfl, hb', hs', fun h => ?_⟩
    unfold Solvent at h; rw [hs', hb'] at h; exact absurd h (by decide)
/-- The port from the same numbers. -/
abbrev owingPort : State EtherStore [.oldNet, .old] :=
  owing EtherStore rfl _ ([], Storage.init EtherStore, ())
/-- The port on the same numbers: the call returns, and the contract holds and owes nothing. -/
theorem cleared_keeps : ∃ o, Prog.run owingPort withdrawCall = .ok o ∧
    o.st.selfBalance.val = 0 ∧ (credits rfl).sum o.st.storage = 0 := by
  have ok : (Prog.run owingPort withdrawCall).isOk = true := by decide +kernel
  cases hr : Prog.run owingPort withdrawCall with
  | error => rw [hr] at ok; cases ok
  | ok o =>
    have w := withdraw_exact hr
    have h5 := owing_sum (C := EtherStore) (hm := rfl) (Γ := [.oldNet, .old])
      (env := ([], Storage.init EtherStore, ()))
    have hc : (credit rfl owingPort owingPort.tx.msgSender).val = 5 := h5.2
    refine ⟨o, rfl, ?_, ?_⟩
    · rw [w.funds, if_neg (by decide), hc]; rfl
    · rw [w.sum, hc]; exact congrArg (· - (5 : Int)) h5.1
/-- Uses every theorem it names, so that one pin covers their axioms. -/
theorem pinned : True := by
  have := @credit_le_funds; have := @caller_funded; have := @deposit_exact; have := @port_books
  have := @port_deposit_keeps
  have := @deposit_solvent_iff; have := @deposit_keeps; have := @withdraw_exact
  have := @withdraw_keeps_self; have := @withdraw_keeps_other; have := @withdraw_keeps
  have := uncleared_breaks; have := cleared_keeps; trivial
/-- info: 'Solidity.Examples.SumInvariants.EtherStore.pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pinned
end Solidity.Examples.SumInvariants.EtherStore
