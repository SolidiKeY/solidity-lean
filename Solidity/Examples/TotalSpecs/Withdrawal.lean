import Solidity.Calculus.PaymentConditions
import Solidity.Calculus.ReadRealization
import Solidity.Examples.Benchmark.Patterns.Withdrawal
import Solidity.Examples.TotalSpecs.Support
import Solidity.Tools.Counterexample

/-!
# Total specifications of the pull-payment pattern

`WithdrawalContract` of `Examples/Benchmark/Patterns/Withdrawal.lean`:

* `becomeRichest_total`: a total specification of `becomeRichest()`;
* `becomeRichest_valid`: its ported obligation, listed there as unknown, is
  valid, by that specification;
* `becomeRichest_needs_fit`: without the overflow condition it is no total
  specification;
* `withdraw_returns_iff`, `withdraw_diamond_iff`, `withdraw_reverts`: when
  `withdraw()` returns under the model's `transfer`, and with what.
  Acceptance by the recipient is no formula of the calculus, so these are
  statements about the typed run.
-/

namespace Solidity.Examples.TotalSpecs.Withdrawal

open Solidity.Examples.Benchmark.Patterns.Withdrawal
open Solidity.PaymentConditions (RecipientAccepts canPay_iff)
open scoped Scoped

local instance : InContract := ⟨WithdrawalContract⟩

/-! ## `becomeRichest()` -/

def richCall : Fml WithdrawalContract [] := dl!{ [ becomeRichest(); ] true }

/-- `requires msg.value > mostSent && pendingWithdrawals[richest] + msg.value
<= type(uint).max;` -/
abbrev richReq : Fml WithdrawalContract [] := cdlIn![]{
  msg.value > mostSent ∧ pendingWithdrawals[richest] + msg.value <=
    115792089237316195423570985008687907853269984665640564039457584007913129639935 }

/-- `ensures richest == msg.sender && mostSent == msg.value && msg.value >
\old(mostSent)`, and the old richest is credited `msg.value`. -/
abbrev richEns : Fml WithdrawalContract Olds := cdlIn![old, oldNet]{
  find(storage, richest) = msg.sender ∧ find(storage, mostSent) = msg.value ∧
    msg.value > find(old, mostSent) ∧
    find(storage, pendingWithdrawals[find(old, richest)]) =
      find(old, pendingWithdrawals[find(old, richest)]) + msg.value }

/-- Every credit but the old richest's is kept. -/
abbrev richFrame : Fml WithdrawalContract Olds := cdlIn![old, oldNet]{
  ∀ uint k; (¬ k = find(old, richest) →
    find(storage, pendingWithdrawals[k]) = find(old, pendingWithdrawals[k])) }

/-- A sequence halts only by a revert where its parts do. -/
theorem run_cons_revertOnly {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (hs : ∀ σ, (s.run σ).RevertOnly) (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have h : (s.runR σ).RevertOnly := hs σ
  unfold TRun.seq
  revert h
  cases s.runR σ with
  | ok o => exact fun _ => TRes.RevertOnly.map' (hP o.st) _
  | error e => intro h e' he; cases he; exact h _ rfl

/-- An assignment to storage halts only by a revert. -/
theorem run_assign_revertOnly {C : Contract} {Γ : Ctx} {T : Ty} (l : Loc C Γ T) (r : Src C Γ T)
    (σ : State C Γ) : (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- `becomeRichest()`'s body halts only by a revert.  It branches, so
`Prog.revOnly` refuses it. -/
theorem becomeRichest_revertOnly (σ : State WithdrawalContract []) :
    (Prog.run σ (call_part% 2 richCall)).RevertOnly := by
  refine run_cons_revertOnly (fun σ => ?_) (run_cons_revertOnly (fun σ => ?_)
    (run_cons_revertOnly (Stmt.run_revertOnly _ rfl) (run_cons_revertOnly
      (run_assign_revertOnly _ _) (run_cons_revertOnly (run_assign_revertOnly _ _)
        (Prog.run_revertOnly .nil rfl))))) σ
  · refine (Val.evalT_revertOnly σ _).bind fun v => ?_
    show (if boolT v then _ else _ : TRes _).RevertOnly
    split
    · exact TRes.RevertOnly.map' (Prog.run_revertOnly (.cons .revert .nil) rfl σ) _
    · exact TRes.RevertOnly.map' (Prog.run_revertOnly .nil rfl σ) _
  · exact (Val.evalT_revertOnly σ _).bind fun _ => TRes.RevertOnly.ok _

/-- Where `richReq` holds `becomeRichest()` returns with `richEns` and
`richFrame`, otherwise it reverts. -/
theorem becomeRichest_total : TotalSpec (call_part% 1 richCall) (call_part% 2 richCall)
    richReq richEns richFrame := by
  have hr : FunContract (call_part% 1 richCall) (call_part% 2 richCall)
      (.not richReq) .ff .box := by
    refine FunContract.ofValid' (args := call_part% 0 richCall) ?_
    sol_symex; sol_close
  refine ⟨FunContract.ofValid' (args := call_part% 0 richCall) ?_, fun σ hq => ?_⟩
  · sol_symex; sol_close
  · have h := hr σ hq
    have ho := becomeRichest_revertOnly (CallRet.none.enterT (Γ := []) σ).st
    revert h ho
    generalize Prog.run _ _ = t
    cases t with
    | ok o => exact fun h _ => (h.1 trivial).elim
    | error e => exact fun _ ho => ⟨e, rfl, .inl (ho e rfl)⟩

/-! ## Its ported obligation -/

/-- The credit equation at `\old(richest)`, at every `a == \old(richest)`. -/
theorem credit_at_old (τ : State WithdrawalContract [.old])
    (h : holds τ cdlIn![old]{ find(storage, pendingWithdrawals[find(old, richest)]) =
      find(old, pendingWithdrawals[find(old, richest)]) + msg.value }) :
    holds τ cdlIn![old]{ ∀ uint a; (a = find(old, richest) →
      find(storage, pendingWithdrawals[a]) = find(old, pendingWithdrawals[a]) + msg.value) } := by
  intro v hv
  let r : Tm WithdrawalContract [.old] (.val .uint) :=
    .app2 .find (.pvS .here) (.app0 (.root "richest" rfl))
  obtain ⟨w, hw⟩ := (Tm.declB_totB_sound r).2 rfl τ
  have hd : r.denote τ = some w := Tm.denote_eval τ r w hw
  obtain rfl : v = w := Option.some.inj (hv.trans hd)
  simp only [r, Tm.denote] at hd hw
  simp only [holds_eq, Tm.denote, Tm.eval_app2, hw, hd] at h
  exact h

/-- **The obligation the port lists as unknown is valid**, by
`becomeRichest_total` at the box. -/
theorem becomeRichest_valid : ⊨ᶠ becomeRichest_obligation := by
  unfold becomeRichest_obligation
  have ht {Γ : Ctx} : TotalSpec (CallRet.rets (Γ := Γ) RetBinders.nil) (call_part% 2 richCall)
      richReq richEns richFrame := ⟨becomeRichest_total.normal, becomeRichest_total.revert⟩
  total_contract .nonpayable ht
  case pre => sol_symex; sol_close
  sol_symex
  intro σ _
  refine Upd.afterT_intro (fun _ => trivial) fun _ τ l =>
    Upd.afterT_intro (fun _ => trivial) fun _ τ' l' => ?_
  rintro st nt sb ⟨⟨h1, h2, h3, h4⟩, _⟩
  refine Upd.afterT_intro (fun _ => trivial) fun _ τ'' l'' => ?_
  -- the caller's `old` and the callee's are one storage
  have e1 : σ.storage = TEnv.get .here τ.env := Option.some.inj (l.2.2 .here)
  have e2 : τ.storage = σ.storage := by
    refine (congrArg State.storage l.2.1).trans ?_
    obtain ⟨_, _, b⟩ := Option.bind_eq_some_iff.1 l.1
    cases Option.some.inj b
    rfl
  have e3 : τ.storage = TEnv.get (.there .here) τ'.env :=
    Option.some.inj (l'.2.2 (.there .here))
  have e4 : TEnv.get (.there (.there .here)) τ'.env = TEnv.get .here τ.env :=
    l'.2.2 (.there (.there .here))
  have e5 : (τ'.havoc st nt sb).thin (.drop (.drop .refl)) =
      (τ'.havoc st nt sb).thin (.drop (.keep (.drop .refl))) :=
    congrArg (fun x => (τ'.havoc st nt sb).withEnv (Δ := [.old])
      ((x, ()) : TEnv WithdrawalContract _ [.old])) (e4.trans (e1.symm.trans (e2.symm.trans e3)))
  obtain rfl := l''.eq (Upd.lands_drop_nil _ _)
  rw [e5]
  exact ⟨⟨⟨h1, h2⟩, h3⟩, credit_at_old _ h4⟩

/-! ## The overflow condition is needed -/

/-- `msg.value == 1`, and the richest, `0`, holds a credit of
`type(uint).max`. -/
def fullCredit : State WithdrawalContract [] :=
  { storage := .cons (.prim (uintOfNat 0)) (.cons (.prim (uintOfNat 0))
      (.cons (.map (.cons (uintOfNat 0) (.prim (uintOfNat (2 ^ 256 - 1))) .nil)
        (.prim (uintOfNat 0))) .nil)),
    H := [], heap := Heap.empty, env := (), tx := { msgValue := uintOfNat 1 } }

/-- A credit of `type(uint).max` leaves no room for `1` more. -/
theorem fullCredit_overflows : ⊨ᶠ dl!{
    (msg.value = 1 ∧ pendingWithdrawals[richest] =
      115792089237316195423570985008687907853269984665640564039457584007913129639935) →
    ¬ (pendingWithdrawals[richest] + msg.value <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935) } := by
  sol_close

/-- **Control**: `requires msg.value > mostSent;` alone is no total
specification: it holds at `fullCredit`, where the credit overflows and the
call reverts. -/
theorem becomeRichest_needs_fit : ¬ TotalSpec (call_part% 1 richCall) (call_part% 2 richCall)
    cdlIn![]{ msg.value > mostSent } richEns richFrame :=
  TotalSpec.not_of_reverts fullCredit
    (Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel))
    (becomeRichest_total.revert fullCredit fun h => fullCredit_overflows fullCredit
      (Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)) h.2)

/-! ## `withdraw()` -/

def withdrawCall : Fml WithdrawalContract [] := dl!{ [ withdraw(); ] true }

/-- The storage reference `pendingWithdrawals[a]`. -/
abbrev creditRef (a : PrimTy.uint.Denote) : SRef WithdrawalContract (.prim .uint) :=
  (SRef.ofRoot "pendingWithdrawals" (T := .ref (.mapping .uint (.prim .uint))) rfl).index .map a

theorem creditRef_declared (a : PrimTy.uint.Denote) : (creditRef a).Declared :=
  Path.Declared.append .nil (by rw [Path.index_map]; exact .key _ .nil)

/-- The location `pendingWithdrawals[msg.sender]`. -/
abbrev creditLoc (Γ : Ctx) : Loc WithdrawalContract Γ (.prim .uint) :=
  .index .map (.loc (.root "pendingWithdrawals" rfl)) (.simple (.env .msgSender rfl))

theorem creditLoc_resolves {Γ : Ctx} (τ : State WithdrawalContract Γ) :
    (creditLoc Γ).resolveT τ = .ok (creditRef τ.tx.msgSender) := rfl

/-- The caller's credit: the value of `pendingWithdrawals[msg.sender]`
(`credit_eq`: the read always returns). -/
def credit (σ : State WithdrawalContract []) : PrimTy.uint.Denote :=
  match (Val.read (creditLoc [])).evalT σ with
  | .ok v => v
  | .error _ => PrimTy.dflt .uint

theorem credit_eq (σ : State WithdrawalContract []) :
    (Val.read (creditLoc [])).evalT σ = .ok (credit σ) := by
  have h : ∃ v, (Val.read (creditLoc [])).evalT σ = .ok v := by
    obtain ⟨w, hw⟩ := (creditRef_declared σ.tx.msgSender).find σ.storage
    refine ⟨w.view, ?_⟩
    show (do let r ← (creditLoc []).resolveT σ
             let v ← TRes.ofOpt (σ.storage.find r); pure v.view : TRes _) = _
    rw [creditLoc_resolves]
    show (do let v ← TRes.ofOpt (σ.storage.find (creditRef σ.tx.msgSender)); pure v.view :
      TRes _) = _
    rw [hw]
    rfl
  obtain ⟨v, hv⟩ := h
  unfold credit
  rw [hv]

/-- The run of `withdraw()`'s body: it pays the credit, or reverts where the
contract cannot. -/
theorem withdraw_run (σ : State WithdrawalContract []) :
    ∃ st, Prog.run σ (call_part% 2 withdrawCall) =
      if σ.canPay σ.tx.msgSender (credit σ) then
        .ok ⟨((σ.push (t := .val .uint) (credit σ)).withStorage st).pay σ.tx.msgSender
          (credit σ).1, List.prefix_refl _⟩
      else .error .revert := by
  obtain ⟨st, hst⟩ := (creditRef_declared σ.tx.msgSender).save_exists σ.storage
    (.prim (PrimTy.ofLit .uint 0 rfl))
  refine ⟨st, ?_⟩
  show TRun.seq (TRun.declLocal .uint (some (.read (creditLoc []))))
    (TRun.seq (TRun.assign _ _) (TRun.seq (TRun.transfer _ _) TRun.nil)) σ = _
  unfold TRun.seq
  have h1 : TRun.declLocal .uint (some (.read (creditLoc []))) σ =
      .ok ⟨σ.push (t := .val .uint) (credit σ), List.prefix_refl _⟩ := by
    show (do let v ← (Val.read (creditLoc [])).evalT σ; pure _ : TRes _) = _
    rw [credit_eq]
    rfl
  rw [h1]
  dsimp only
  have h2 : TRun.assign (creditLoc _) (.val (.simple (.lit 0 rfl)))
      (σ.push (t := .val .uint) (credit σ)) =
      .ok ⟨(σ.push (t := .val .uint) (credit σ)).withStorage st, List.prefix_refl _⟩ := by
    unfold TRun.assign
    rw [creditLoc_resolves]
    show (do let st ← TRes.ofOpt (σ.storage.write (creditRef σ.tx.msgSender)
               (.prim (PrimTy.ofLit .uint 0 rfl)))
             pure _ : TRes _) = _
    rw [Storage.write_prim, hst]
    rfl
  rw [h2]
  dsimp only
  have h3 : TRun.transfer (.simple (.env .msgSender rfl)) (.simple (.local .here))
      ((σ.push (t := .val .uint) (credit σ)).withStorage st) =
      if σ.canPay σ.tx.msgSender (credit σ) then
        .ok ⟨((σ.push (t := .val .uint) (credit σ)).withStorage st).pay σ.tx.msgSender
          (credit σ).1, List.prefix_refl _⟩
      else .error .revert := PaymentWitness.transfer_run _ _ _
  rw [h3]
  cases σ.canPay σ.tx.msgSender (credit σ) <;> rfl

/-- **`withdraw()` returns exactly where** the contract's funds cover the
caller's credit and the caller accepts it. -/
theorem withdraw_returns_iff (σ : State WithdrawalContract []) :
    (∃ o, Prog.run σ (call_part% 2 withdrawCall) = .ok o) ↔
      (credit σ).1 ≤ σ.selfBalance.1 ∧ RecipientAccepts σ σ.tx.msgSender (credit σ) := by
  obtain ⟨st, h⟩ := withdraw_run σ
  rw [h, ← canPay_iff]
  cases σ.canPay σ.tx.msgSender (credit σ) with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
  | false => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => (nomatch h)⟩

/-- …and reverts elsewhere. -/
theorem withdraw_reverts (σ : State WithdrawalContract [])
    (hn : ¬ ((credit σ).1 ≤ σ.selfBalance.1 ∧ RecipientAccepts σ σ.tx.msgSender (credit σ))) :
    Prog.run σ (call_part% 2 withdrawCall) = .error .revert := by
  obtain ⟨st, h⟩ := withdraw_run σ
  rw [h, if_neg fun hp => hn ((canPay_iff ..).1 hp)]

/-- `ensures pendingWithdrawals[msg.sender] == 0 && richest == \old(richest)
&& mostSent == \old(mostSent)`, every other credit kept. -/
abbrev withdrawEns : Fml WithdrawalContract Olds := cdlIn![old, oldNet]{
  (find(storage, pendingWithdrawals[msg.sender]) = 0 ∧
    find(storage, richest) = find(old, richest) ∧
    find(storage, mostSent) = find(old, mostSent)) ∧
  (∀ uint k; (¬ k = msg.sender →
    find(storage, pendingWithdrawals[k]) = find(old, pendingWithdrawals[k]))) }

/-- Where `withdraw()` returns, `withdrawEns` holds. -/
theorem withdraw_box : FunContract (call_part% 1 withdrawCall) (call_part% 2 withdrawCall)
    .tt withdrawEns .box := by
  refine FunContract.ofValid' (args := call_part% 0 withdrawCall) ?_
  sol_symex; sol_close

/-- **The diamond of `withdraw()`, exactly**: it returns with the caller's
credit cleared, `richest`, `mostSent` and every other credit kept, if and
only if the funds cover the credit and the caller accepts it. -/
theorem withdraw_diamond_iff (σ : State WithdrawalContract []) :
    Modality.diamond.afterRunTR (fun τ => holds (τ.withOlds [] σ.net σ.storage) withdrawEns)
        ((Prog.run σ (call_part% 2 withdrawCall)).map
          fun o => o.st.drop (Prog.ext (call_part% 2 withdrawCall))) ↔
      (credit σ).1 ≤ σ.selfBalance.1 ∧ RecipientAccepts σ σ.tx.msgSender (credit σ) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    rw [withdraw_reverts σ hn] at h
    exact nomatch h.1
  · intro hc
    have hb := withdraw_box σ trivial
    obtain ⟨o, ho⟩ := (withdraw_returns_iff σ).2 hc
    change Modality.box.afterRunTR _ ((Prog.run σ (call_part% 2 withdrawCall)).map _) at hb
    rw [ho] at hb ⊢
    exact hb

/-- info: 'Solidity.Examples.TotalSpecs.Withdrawal.becomeRichest_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms becomeRichest_total

/-- info: 'Solidity.Examples.TotalSpecs.Withdrawal.becomeRichest_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms becomeRichest_valid

/-- info: 'Solidity.Examples.TotalSpecs.Withdrawal.becomeRichest_needs_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms becomeRichest_needs_fit

/-- info: 'Solidity.Examples.TotalSpecs.Withdrawal.withdraw_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_returns_iff

/-- info: 'Solidity.Examples.TotalSpecs.Withdrawal.withdraw_diamond_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_diamond_iff

end Solidity.Examples.TotalSpecs.Withdrawal
