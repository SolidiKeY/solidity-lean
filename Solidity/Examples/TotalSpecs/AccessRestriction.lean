import Solidity.Examples.Benchmark.SolkeyBench.AccessRestriction
import Solidity.Examples.TotalSpecs.Support
import Solidity.Tools.Counterexample
import Solidity.Calculus.PaymentConditions
import Solidity.Calculus.LifetimeMachine

/-! Total specifications of the time and payment guards of the benchmark port `AccessRestriction`.

* `changeOwner_total`, `disown_total`: the call returns exactly where `requires` holds, else it
  reverts.  `disown_not_total` drops the overflow bound of `disown_total`; `disown_ge_bound` is
  the spelling that implies it.  `disown_obligation_of_total`: the port's `disown_obligation`.
* `forceOwnerChange` is specified on its runs, where the recipient's reply can be named:
  `band_zero_never` (the dead branch), `force_returns_iff`, `force_reverts` (the success condition),
  `force_exact`, `force_above` (the effects), `force_refund_refused` (a failed refund reverts), and
  with the payment booked by `World.enter`, `force_entry_returns_iff` and `force_entry_net`.
* The port's `forceOwnerChange_obligation` holds for a caller other than the contract
  (`forceOwnerChange_of_other`) and fails for the contract calling itself
  (`forceOwnerChange_self_fails`, `forceOwnerChange_refuted`).
* The runs above let no callee call back.  `refund_callback_iff` lets it, for the refund statement
  alone and not for the whole body, with the named premise `CallbackKeeps`. -/

namespace Solidity.Examples.TotalSpecs.AccessRestriction

open Solidity.Examples.Benchmark.SolkeyBench.AccessRestriction
open Solidity.Examples.TotalSpecs.Support
open PaymentConditions
open scoped Scoped

local instance : InContract := ⟨AccessRestriction⟩

def changeCall : Fml AccessRestriction [] := dl!{ [ changeOwner(newOwner); ] true }
def disownCall : Fml AccessRestriction [] := dl!{ [ disown(); ] true }
def forceCall : Fml AccessRestriction [] := dl!{ [ forceOwnerChange(newOwner); ] true }

def forceBody := call_part% 2 forceCall

/-- The storage `timeNow = t; owner = o; creationTime = c;`. -/
abbrev store (t o c : PrimTy.uint.Denote) : Storage AccessRestriction :=
  .cons (.prim t) (.cons (.prim o) (.cons (.prim c) .nil))

theorem exists_store : (s : Storage AccessRestriction) → ∃ t o c, s = store t o c
  | .cons (.prim t) (.cons (.prim o) (.cons (.prim c) .nil)) => ⟨t, o, c, rfl⟩

section Guards

variable {C : Contract} {Γ Γ' : Ctx} {σ : State C Γ}

/-- `if (c) { revert(); } P` where `c` holds reverts. -/
theorem runSt_guard_true {c : Val C Γ .bool} (h : c.evalT σ = .ok true) (P : Prog C Γ Γ') :
    Prog.runSt σ (.cons (.ite c (.cons .revert .nil) .nil) P) = .error .revert := by
  rw [Prog.runSt_cons, Stmt.runSt_ite, h]; rfl

/-- …and runs as `P` where it does not. -/
theorem runSt_guard_false {c : Val C Γ .bool} (h : c.evalT σ = .ok false) (P : Prog C Γ Γ') :
    Prog.runSt σ (.cons (.ite c (.cons .revert .nil) .nil) P) = Prog.runSt σ P := by
  rw [Prog.runSt_cons, Stmt.runSt_ite, h]; rfl

theorem reverts_of_runSt {P : Prog C Γ Γ'} (h : Prog.runSt σ P = .error .revert) :
    ∃ e, Prog.run σ P = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) := by
  unfold Prog.runSt at h
  revert h
  cases Prog.run σ P with
  | ok o => exact nofun
  | error e => exact fun h => ⟨e, rfl, .inl (by cases h; rfl)⟩

end Guards

/-! ## `changeOwner` -/

/-- `requires msg.sender == owner; ensures \old(owner) == msg.sender && owner == newOwner;
assignable owner;`, a revert otherwise, of
`if (msg.sender != owner) { revert(); } owner = newOwner;`. -/
theorem changeOwner_total :
    TotalSpec (call_part% 1 changeCall) (call_part% 2 changeCall)
      cdlIn![uint se1]{ msg.sender == owner }
      cdlIn![uint se1, old, oldNet]{ find(old, owner) = msg.sender ∧ find(storage, owner) = se1 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, timeNow) = find(old, timeNow) ∧
          find(storage, creationTime) = find(old, creationTime) } := by
  constructor
  · refine FunContract.ofValid' (args := call_part% 0 changeCall) ?_
    sol_symex; sol_close
  · rintro ⟨st, H, hp, env, net, sb, tx⟩ hn
    obtain ⟨t, o, c, rfl⟩ := exists_store st
    have h : tx.msgSender.1 ≠ o.1 := fun h => hn (congrArg some (Subtype.ext h))
    exact reverts_of_runSt (runSt_guard_true
      (by exact congrArg (fun b => Except.ok (!b)) (decide_eq_false h)) _)

/-! ## `disown` -/

/-- `msg.sender == owner && creationTime <= type(uint).max - 6 weeks &&
!(timeNow < creationTime + 6 weeks)`, the bound the literal `2^256 - 1 - 3628800`, so that no
clause overflows in it. -/
abbrev disownRequires : Fml AccessRestriction [] :=
  cdlIn![]{ msg.sender == owner ∧
    creationTime <= 115792089237316195423570985008687907853269984665640564039457584007913126011135 ∧
    ¬(timeNow < creationTime + 3628800) }

/-- `\old(owner) == msg.sender && timeNow >= creationTime + 6 weeks && owner == address(0)` -/
abbrev disownEnsures : Fml AccessRestriction [.oldNet, .old] :=
  cdlIn![old, oldNet]{ (find(old, owner) = msg.sender ∧
    find(storage, timeNow) >= find(storage, creationTime) + 3628800) ∧ find(storage, owner) = 0 }

/-- `assignable owner` -/
abbrev disownFrame : Fml AccessRestriction [.oldNet, .old] :=
  cdlIn![old, oldNet]{ find(storage, timeNow) = find(old, timeNow) ∧
    find(storage, creationTime) = find(old, creationTime) }

/-- `disown()` returns with `disownEnsures`, only `owner` changed, exactly where `disownRequires`
holds; elsewhere it reverts.  `ensures` repeats the guards since the box use rule
(`useTotalBoxC`) gives a caller `ensures` alone. -/
theorem disown_total :
    TotalSpec (call_part% 1 disownCall) (call_part% 2 disownCall)
      disownRequires disownEnsures disownFrame := by
  constructor
  · refine FunContract.ofValid' (args := call_part% 0 disownCall) ?_
    sol_symex; sol_close
  · rintro ⟨st, H, hp, env, net, sb, tx⟩ hn
    obtain ⟨t, o, c, rfl⟩ := exists_store st
    refine reverts_of_runSt ?_
    by_cases h : tx.msgSender.1 = o.1
    · refine (runSt_guard_false
        (by exact congrArg (fun b => Except.ok (!b)) (decide_eq_true h)) _).trans ?_
      cases ha : PrimTy.uint.ofInt? (c.1 + 3628800) with
      | none =>
        rw [Prog.runSt_cons, Stmt.runSt_ite]
        show Except.bind (Except.bind (Except.bind (TRes.ofOpt (PrimTy.uint.ofInt? (c.1 + 3628800))) _) _) _ = _
        rw [ha]; rfl
      | some s =>
        refine runSt_guard_true ?_ _
        show Except.bind (TRes.ofOpt (PrimTy.uint.ofInt? (c.1 + 3628800))) _ = _
        rw [ha]
        refine congrArg Except.ok (decide_eq_true (p := t.1 < s.1) (Classical.byContradiction
          fun hge => hn ⟨congrArg some (Subtype.ext h), congrArg some (decide_eq_true ?_), fun hh => ?_⟩))
        · have := Decide.uint_lt s
          show c.1 ≤ 115792089237316195423570985008687907853269984665640564039457584007913126011135
          have : s.1 = c.1 + 3628800 := Decide.ofInt?_ival ha
          omega
        · have hh : (PrimTy.uint.ofInt? (c.1 + 3628800)).bind (fun s => some (decide (t.1 < s.1))) =
            some true := hh
          rw [ha] at hh
          exact hge (of_decide_eq_true (Option.some.inj hh))
    · exact runSt_guard_true (by exact congrArg (fun b => Except.ok (!b)) (decide_eq_false h)) _

/-- The port's `disown_obligation`, by `disown_total` at its call (`LeafExport`'s `disown_proved`
derives it directly). -/
theorem disown_obligation_of_total : ⊨ᶠ disown_obligation := by
  have h : TotalSpec (Γ := [.old]) (ps := []) (.rets .nil) _ _ _ _ :=
    ⟨disown_total.normal, disown_total.revert⟩
  unfold disown_obligation
  total_contract .nonpayable h
  all_goals (sol_symex; sol_close)

/-- The owner `1` calls at time `0`; `creationTime` is `type(uint).max`. -/
def lateState : State AccessRestriction [] :=
  { State.ofStorage (store (uintOfNat 0) (uintOfNat 1) (uintOfNat (2 ^ 256 - 1))) with
    tx := { msgSender := uintOfNat 1 } }

/-- Without the overflow bound `disown_total` fails: at `lateState` the sum overflows, so
`timeNow < creationTime + 6 weeks` is not true and `requires` holds, but the body reverts. -/
theorem disown_not_total :
    ¬ TotalSpec (call_part% 1 disownCall) (call_part% 2 disownCall)
      cdlIn![]{ msg.sender == owner ∧ ¬(timeNow < creationTime + 3628800) }
      disownEnsures disownFrame :=
  TotalSpec.not_of_reverts lateState ⟨rfl, nofun⟩ ⟨.revert, rfl, .inl rfl⟩

/-- With the elapsed time written `timeNow >= creationTime + 6 weeks`, false where the sum
overflows, the guards imply the bound: it is `!(timeNow < …)` that needs it. -/
theorem disown_ge_bound : ⊨ᶠ (Fml.imp
    cdlIn![]{ msg.sender == owner ∧ timeNow >= creationTime + 3628800 } disownRequires) := by
  sol_close

/-! ## `forceOwnerChange`: its runs -/

/-- `owner = newOwner;` -/
def setOwner : Stmt AccessRestriction [.val .uint] [.val .uint] :=
  .assign (.root "owner" rfl) (.val (.simple (.local .here)))

/-- `uint se2 = owner % 2^160;`, the capture of `uint160(owner)`. -/
def low160 : Stmt AccessRestriction [.val .uint] [.val .uint, .val .uint] :=
  .declLocal .uint (.fresh "se" 2) (some (.binop .mod rfl rfl (.read (.root "owner" rfl))
    (.simple (.lit 1461501637330902918203684832716283019655932542976 rfl))))

/-- `x & 0 == 1` -/
def bandGuard {C : Contract} {Γ : Ctx} (i : Idx Γ (.val .uint)) : Val C Γ .bool :=
  .binop .eqB rfl rfl (.binop .band rfl rfl (.simple (.local i)) (.simple (.lit 0 rfl)))
    (.simple (.lit 1 rfl))

/-- `msg.sender.transfer(msg.value - 200 ether);` -/
def refund {Γ : Ctx} : Stmt AccessRestriction Γ Γ :=
  .transfer (.simple (.env .msgSender rfl)) (.binop .sub rfl rfl (.simple (.env .msgValue rfl))
    (.simple (.lit 200000000000000000000 rfl)))

/-- `if (msg.value > 200 ether) { refund }` -/
def refundIf {Γ : Ctx} : Prog AccessRestriction Γ Γ :=
  .cons (.ite (.binop .gt rfl rfl (.simple (.env .msgValue rfl))
    (.simple (.lit 200000000000000000000 rfl))) (.cons refund .nil) .nil) .nil

/-- The port's body; `if (c) { return; } P` is elaborated to `if (c) { } else { P }`. -/
theorem forceBody_eq : forceBody =
    .cons (.ite (.binop .lt rfl rfl (.simple (.env .msgValue rfl))
      (.simple (.lit 200000000000000000000 rfl))) (.cons .revert .nil) .nil)
    (.cons setOwner (.cons low160 (.cons (.ite (bandGuard .here) .nil refundIf) .nil))) := rfl

/-- **The branch on `x & 0 == 1` is never taken**, whatever `x` holds. -/
theorem band_zero_never {C : Contract} {Γ : Ctx} (σ : State C Γ) (i : Idx Γ (.val .uint)) :
    (bandGuard i).evalT σ = .ok false := by
  have h : BinOp.evalT .band (p := .uint) rfl (TEnv.get i σ.env) (PrimTy.dflt .uint) =
      some (PrimTy.dflt .uint) :=
    (congrArg PrimTy.uint.ofInt?
      (Close.uintBitwise_and_zero_right (PrimTy.ival (p := .uint) (TEnv.get i σ.env))) :)
  show TRes.ofOpt (BinOp.evalT .band (p := .uint) rfl (TEnv.get i σ.env) (PrimTy.dflt .uint)) >>= _ = _
  rw [h]
  rfl

section Force

variable {σ : State AccessRestriction [.val .uint]} {t o c : PrimTy.uint.Denote}

/-- `σ` with `owner` set to the parameter, the other variables kept. -/
abbrev owned (σ : State AccessRestriction [.val .uint]) (t c : PrimTy.uint.Denote) :
    State AccessRestriction [.val .uint] :=
  σ.withStorage (store t (TEnv.get .here σ.env) c)

theorem setOwner_run (hs : σ.storage = store t o c) :
    Stmt.run σ setOwner = .ok ⟨owned σ t c, List.prefix_refl _⟩ := by
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  cases hs; rfl

theorem low160_run (σ : State AccessRestriction [.val .uint]) (t c : PrimTy.uint.Denote) :
    ∃ m : PrimTy.uint.Denote, Stmt.run (owned σ t c) low160 =
      .ok ⟨(owned σ t c).push (t := .val .uint) m, List.prefix_refl _⟩ := by
  have hm : ∃ m, BinOp.evalT .mod (p := .uint) rfl (TEnv.get .here σ.env)
      (PrimTy.ofLit .uint 1461501637330902918203684832716283019655932542976 rfl) = some m := by
    refine Option.isSome_iff_exists.1 (Decide.ofInt?_isSome rfl ?_ ?_)
    · exact Int.tmod_nonneg _ (PrimTy.uint_nonneg _)
    · exact Int.le_trans (Int.le_of_lt (Int.tmod_lt_of_pos _ (by decide))) (by decide)
  obtain ⟨m, hm⟩ := hm
  refine ⟨m, ?_⟩
  show (TRes.ofOpt (BinOp.evalT .mod (p := .uint) rfl (TEnv.get .here σ.env)
    (PrimTy.ofLit .uint 1461501637330902918203684832716283019655932542976 rfl)) >>= _) = _
  rw [hm]
  rfl

/-- The state the body ends in, its locals dropped. -/
def after (σ : State AccessRestriction [.val .uint]) :
    TRes (State AccessRestriction [.val .uint]) :=
  (Prog.runSt σ forceBody).map (·.drop forceBody.ext)

/-- From `200 ether` on, the body sets the owner and runs the refund. -/
theorem after_ge (hs : σ.storage = store t o c) (h : 200000000000000000000 ≤ σ.tx.msgValue.1) :
    ∃ m : PrimTy.uint.Denote, after σ =
      (Prog.runSt ((owned σ t c).push (t := .val .uint) m) refundIf).map (·.drop (.push .refl)) := by
  obtain ⟨m, hm⟩ := low160_run σ t c
  refine ⟨m, ?_⟩
  rw [after, forceBody_eq,
    runSt_guard_false (by exact congrArg Except.ok (decide_eq_false (Int.not_lt.2 h))),
    Prog.runSt_cons, Stmt.runSt, setOwner_run hs]
  show Except.map _ (Prog.runSt (owned σ t c) _) = _
  rw [Prog.runSt_cons, Stmt.runSt, hm]
  show Except.map _ (Prog.runSt ((owned σ t c).push (t := .val .uint) m) _) = _
  rw [Prog.runSt_single, Stmt.runSt_ite, band_zero_never]
  show Except.map _ (Except.map _ (Prog.runSt _ refundIf)) = _
  cases Prog.runSt _ refundIf <;> rfl

/-- The refund runs where `msg.value > 200 ether`. -/
theorem refundIf_run {Γ : Ctx} (τ : State AccessRestriction Γ) : Prog.runSt τ refundIf =
    if 200000000000000000000 < τ.tx.msgValue.1 then Stmt.runSt τ refund else .ok τ := by
  rw [refundIf, Prog.runSt_single, Stmt.runSt_ite, Prog.runSt_single]
  show (if boolT (decide (200000000000000000000 < τ.tx.msgValue.1)) then _ else _) = _
  by_cases h : 200000000000000000000 < τ.tx.msgValue.1
  · rw [if_pos h, decide_eq_true h]
    show Except.map _ (Stmt.runSt τ refund) = _
    cases Stmt.runSt τ refund <;> rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-- **At `200 ether`** the body returns, the owner set and nothing else changed. -/
theorem force_exact (hs : σ.storage = store t o c) (h : σ.tx.msgValue.1 = 200000000000000000000) :
    after σ = .ok (owned σ t c) := by
  obtain ⟨m, hm⟩ := after_ge hs (Int.le_of_eq h.symm)
  rw [hm, refundIf_run, if_neg (by exact Int.not_lt.2 (Int.le_of_eq h))]
  rfl

theorem refund_run {Γ : Ctx} {τ : State AccessRestriction Γ} {r : PrimTy.uint.Denote}
    (hr : τ.tx.msgValue.1 = 200000000000000000000 + r.1) :
    Stmt.run τ refund = if τ.canPay τ.tx.msgSender r then
      .ok ⟨τ.pay τ.tx.msgSender r.1, List.prefix_refl _⟩ else .error .revert := by
  have hsub : BinOp.evalT .sub (p := .uint) rfl τ.tx.msgValue
      (PrimTy.ofLit .uint 200000000000000000000 rfl) = some r :=
    (congrArg PrimTy.uint.ofInt? (show τ.tx.msgValue.1 - 200000000000000000000 = r.1 by omega)).trans
      (Decide.uint_ofInt?_ival r)
  show (TRes.ofOpt (BinOp.evalT .sub (p := .uint) rfl τ.tx.msgValue
    (PrimTy.ofLit .uint 200000000000000000000 rfl)) >>= _) = _
  rw [hsub]
  rfl

/-- **`r` above `200 ether`** the body sets the owner and pays `r` back; where that payment is
not possible it reverts, and no state (so no new owner) is returned. -/
theorem force_above (hs : σ.storage = store t o c) {r : PrimTy.uint.Denote} (h0 : 0 < r.1)
    (hr : σ.tx.msgValue.1 = 200000000000000000000 + r.1) :
    after σ = if σ.canPay σ.tx.msgSender r then .ok ((owned σ t c).pay σ.tx.msgSender r.1)
      else .error .revert := by
  obtain ⟨m, hm⟩ := after_ge hs (by omega)
  have ht := refund_run (τ := (owned σ t c).push (t := .val .uint) m) hr
  rw [hm, refundIf_run,
    if_pos (by show _ < σ.tx.msgValue.1; omega), Stmt.runSt, ht]
  show Except.map _ (Except.map _ (if σ.canPay σ.tx.msgSender r then _ else _)) = _
  cases σ.canPay σ.tx.msgSender r <;> rfl

/-- **When `forceOwnerChange` returns**: `msg.value` is `200 ether`, or it is `r` above and the
contract holds `r`, which the caller accepts (`RecipientAccepts`). -/
def Succeeds (σ : State AccessRestriction [.val .uint]) : Prop :=
  σ.tx.msgValue.1 = 200000000000000000000 ∨ ∃ r : PrimTy.uint.Denote, 0 < r.1 ∧
    σ.tx.msgValue.1 = 200000000000000000000 + r.1 ∧ r.1 ≤ σ.selfBalance.1 ∧
      RecipientAccepts σ σ.tx.msgSender r

/-- Everywhere else it reverts. -/
theorem force_reverts (h : ¬ Succeeds σ) : after σ = .error .revert := by
  obtain ⟨t, o, c, hs⟩ := exists_store σ.storage
  rcases Int.lt_trichotomy σ.tx.msgValue.1 200000000000000000000 with hv | hv | hv
  · rw [after, forceBody_eq, runSt_guard_true (by exact congrArg Except.ok (decide_eq_true hv))]
    rfl
  · exact absurd (.inl hv) h
  · have hu := Decide.uint_lt σ.tx.msgValue
    obtain ⟨r, hr⟩ : ∃ r : PrimTy.uint.Denote, r.1 = σ.tx.msgValue.1 - 200000000000000000000 :=
      ⟨uintOfNat (σ.tx.msgValue.1 - 200000000000000000000).toNat, by
        rw [uintOfNat_val (by omega)]; omega⟩
    rw [force_above hs (r := r) (by omega) (by omega), if_neg fun hc =>
      h (.inr ⟨r, by omega, by omega, (canPay_iff ..).1 hc⟩)]

/-- **The exact success condition.** -/
theorem force_returns_iff : (∃ τ, after σ = .ok τ) ↔ Succeeds σ := by
  refine ⟨fun ⟨τ, hτ⟩ => Classical.byContradiction fun h => ?_, fun h => ?_⟩
  · rw [force_reverts h] at hτ
    cases hτ
  · obtain ⟨t, o, c, hs⟩ := exists_store σ.storage
    rcases h with h | ⟨r, h0, hv, hc⟩
    · exact ⟨_, force_exact hs h⟩
    · exact ⟨_, by rw [force_above hs h0 hv, if_pos ((canPay_iff ..).2 hc)]⟩

/-- A refund the caller refuses reverts the whole call, whatever the contract holds. -/
theorem force_refund_refused {r : PrimTy.uint.Denote} (h0 : 0 < r.1)
    (hr : σ.tx.msgValue.1 = 200000000000000000000 + r.1)
    (h : ¬ RecipientAccepts σ σ.tx.msgSender r) : after σ = .error .revert := by
  obtain ⟨t, o, c, hs⟩ := exists_store σ.storage
  rw [force_above hs h0 hr, if_neg fun hc => h ((canPay_iff ..).1 hc).2]

/-! ## `forceOwnerChange` with its payment booked on entry -/

/-- `net(a)` in a ledger. -/
def netOf (l : Ledger) (a : PrimTy.uint.Denote) : Int := (Semantics.lookupBy a l).getD 0

variable {s : Lifetime.World AccessRestriction} {tx : TTx} {σ₀ : State AccessRestriction []}

/-- Entry credits `msg.value` to the contract's funds and to the caller's ledger entry. -/
theorem enter_facts (he : s.enter tx = .ok σ₀) :
    σ₀.tx = tx ∧ σ₀.selfBalance.1 = s.balance.1 + tx.msgValue.1 ∧
      netOf σ₀.net tx.msgSender = netOf s.net tx.msgSender + tx.msgValue.1 := by
  obtain ⟨b, hb, rfl⟩ := Lifetime.World.enter_ok he
  refine ⟨rfl, hb, ?_⟩
  show netOf (if _ then _ else _) _ = _
  split
  · omega
  · unfold netOf; rw [Semantics.lookupBy_setBy_self]; rfl

/-- The payment funds its own refund: after entry only the caller's refusal is left. -/
theorem force_entry_returns_iff (he : s.enter tx = .ok σ₀) (newOwner : PrimTy.uint.Denote) :
    (∃ τ, after (σ₀.push (t := .val .uint) newOwner) = .ok τ) ↔
      tx.msgValue.1 = 200000000000000000000 ∨ ∃ r : PrimTy.uint.Denote, 0 < r.1 ∧
        tx.msgValue.1 = 200000000000000000000 + r.1 ∧ RecipientAccepts σ₀ tx.msgSender r := by
  obtain ⟨rfl, hb, -⟩ := enter_facts he
  have := PrimTy.uint_nonneg s.balance
  refine force_returns_iff.trans (or_congr Iff.rfl (exists_congr fun r =>
    and_congr_right fun h0 => and_congr_right fun hv => ?_))
  have hv : σ₀.tx.msgValue.1 = _ := hv
  exact and_iff_right (show r.1 ≤ σ₀.selfBalance.1 by omega)

/-- **The net clause, decided on runs**: the caller's entry grows by `200 ether`, but by the
whole of `msg.value` where the caller is the contract, whose refund to itself books nothing.  That
caller is no top-level one (`World.accepts` excludes it). -/
theorem force_entry_net (he : s.enter tx = .ok σ₀) {newOwner : PrimTy.uint.Denote} {τ}
    (h : after (σ₀.push (t := .val .uint) newOwner) = .ok τ) :
    netOf τ.net tx.msgSender = netOf s.net tx.msgSender +
      if tx.msgSender.1 = tx.selfAddress.1 then tx.msgValue.1 else 200000000000000000000 := by
  obtain ⟨rfl, -, hn⟩ := enter_facts he
  obtain ⟨t, o, c, hs⟩ := exists_store σ₀.storage
  rcases force_returns_iff.1 ⟨τ, h⟩ with hv | ⟨r, h0, hv, hc⟩
  · rw [force_exact hs hv] at h
    cases h
    show netOf σ₀.net _ = _
    have hv : σ₀.tx.msgValue.1 = 200000000000000000000 := hv
    split <;> omega
  · rw [force_above hs h0 hv, if_pos ((canPay_iff ..).2 hc)] at h
    cases h
    have hv : σ₀.tx.msgValue.1 = 200000000000000000000 + r.1 := hv
    show netOf (if σ₀.tx.msgSender.1 = σ₀.tx.selfAddress.1 then σ₀.net else
      Semantics.setBy σ₀.tx.msgSender (netOf σ₀.net σ₀.tx.msgSender - r.1) σ₀.net) _ = _
    split
    · exact hn
    · rw [netOf, Semantics.lookupBy_setBy_self]
      show _ - _ = _
      omega

end Force

/-! ## The port's `forceOwnerChange_obligation` -/

/-- **For a caller other than the contract** the port's obligation holds, its net clause included. -/
theorem forceOwnerChange_of_other :
    ⊨ᶠ (Fml.imp cdlIn![]{ msg.sender != this } forceOwnerChange_obligation) := by
  unfold forceOwnerChange_obligation
  sol_symex
  all_goals sol_close

/-- The contract `2` calls itself with `200 ether + 1`: a state the obligation ranges over, though
no transaction enters it (`World.accepts`). -/
def selfCall : State AccessRestriction [] :=
  { State.ofStorage (store (uintOfNat 0) (uintOfNat 0) (uintOfNat 0)) with
    tx := { msgSender := uintOfNat 2, selfAddress := uintOfNat 2,
            msgValue := uintOfNat 200000000000000000001 } }

/-- **It fails for the contract calling itself**: at `selfCall` the entry `net(2)` grows by
`200 ether + 1` and the refund of `1` to itself books nothing. -/
theorem forceOwnerChange_self_fails : ¬ holds selfCall forceOwnerChange_obligation := by
  have key := Fml.not_holds_of_peelC [(.user "newOwner", .uint (uintOfNat 1))] selfCall
    forceOwnerChange_obligation
  rw [← Fml.peel_eq] at key
  refine key (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel))
  repeat
    first
    | sol_decl_facts
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

theorem forceOwnerChange_refuted : ¬ (⊢ forceOwnerChange_obligation) :=
  Proves.not_of_not_valid fun h => forceOwnerChange_self_fails (h selfCall)

/-! ## A callback in the refund -/

/-- **The premise on a caller that calls back** from the refund: in every storage and ledger it
may leave with the invariant `J` kept, `post` holds. -/
def CallbackKeeps {C : Contract} {Γ : Ctx} (J : StateInv C) (paid : State C Γ)
    (post : Storage C → Ledger → Prop) : Prop :=
  ∀ st nt sb, J.at (paid.havoc st nt sb) → post st nt

/-- **The refund, the caller calling back** (`J.pay`): every run of `refund` returns with `post`
exactly where the refund `r` can be paid, `J` holds as control leaves (KeY's "invariant on
exit") and `CallbackKeeps J _ post`.  `transfer_callback_conditions_iff` is the same for operands
without an operator.  The refund is the body's last statement and its only call out. -/
theorem refund_callback_iff {J : StateInv AccessRestriction} (hJ : J.pay = true) {Γ : Ctx}
    {τ : State AccessRestriction Γ} {r : PrimTy.uint.Denote}
    (hr : τ.tx.msgValue.1 = 200000000000000000000 + r.1)
    (post : Storage AccessRestriction → Ledger → Prop) :
    (∀ o, ExecS J τ refund o → o.after .diamond fun υ => post υ.storage υ.net) ↔
      τ.canPay τ.tx.msgSender r = true ∧ J.at (τ.pay τ.tx.msgSender r.1) ∧
        CallbackKeeps J (τ.pay τ.tx.msgSender r.1) post := by
  have ht := refund_run hr
  by_cases hc : τ.canPay τ.tx.msgSender r = true
  · replace ht := ht.trans (if_pos hc)
    refine ⟨fun h => ?_, fun ⟨_, exit, keeps⟩ o he => ?_⟩
    · have exit := Classical.byContradiction fun hn => h _ (.transferViolated hJ ht hn)
      exact ⟨hc, exit, fun _ _ _ hj => h _ (.transferResume hJ ht exit hj)⟩
    · cases he with
      | det h => cases hJ.symm.trans h
      | transferHalt _ h => cases h.symm.trans ht
      | transferViolated _ h hn => cases h.symm.trans ht; exact absurd exit hn
      | transferResume _ h _ hj => cases h.symm.trans ht; exact keeps _ _ _ hj
  · exact ⟨fun h => (nomatch (h _ (.transferHalt hJ (ht.trans (if_neg hc)))).1),
      fun h => absurd h.1 hc⟩

/-! ## Axioms: the standard ones only -/

/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.changeOwner_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms changeOwner_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.disown_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms disown_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.disown_obligation_of_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms disown_obligation_of_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.disown_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms disown_not_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.disown_ge_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms disown_ge_bound
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.force_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms force_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.force_entry_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms force_entry_net
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.forceOwnerChange_of_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forceOwnerChange_of_other
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.forceOwnerChange_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forceOwnerChange_refuted
/-- info: 'Solidity.Examples.TotalSpecs.AccessRestriction.refund_callback_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refund_callback_iff

end Solidity.Examples.TotalSpecs.AccessRestriction
