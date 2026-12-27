import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.SolkeyBench.WithdrawalContract
import Solidity.Examples.SumInvariants.RefundEscrow
import Solidity.Examples.TotalSpecs.Support
import Solidity.Tools.Counterexample

/-!
# Total specifications of `WithdrawalContract`: a credited payment and its withdrawal

The port `Benchmark/SolkeyBench/WithdrawalContract.lean` is unchanged; it records both functions'
obligations as unknown.

* `becomeRichest_total`: where `msg.value` is above `mostSent` and the old richest account's credit
  plus `msg.value` is a `uint`, `becomeRichest` meets its diamond contract; elsewhere it reverts.
  Without the second condition this is false (`becomeRichest_unbounded_refuted`).
* `withdraw_total`: the same of `withdraw`, where the transfer of the caller's credit returns.  That
  transfer's diamond is the `requires`, since whether the callee accepts is no term of the logic;
  `canWithdraw_iff` reads it as `State.canPay`.  `withdraw_returns_iff` is the exact condition for a
  return and `withdraw_run` the whole final state.  A credit of zero needs no funds, but still an
  accepting callee (`withdraw_zero`).
* `becomeRichest_spec` proves the port's `becomeRichest_obligation`.
* `withdraw_refuted` refutes the port's `withdraw_obligation`: a payment to oneself books nothing
  (`State.pay`), so the `net` clause fails when the contract, with a credit of `5` and
  funds to pay it, calls itself (`netClause_refuted`).  For any other caller the whole obligation
  holds (`withdraw_spec_other`).

**Payment on entry.**  `msg.value` is booked before the body runs, by the obligation's update or by
`World.enter`; no total specification here speaks of that booking.  A transfer's callee is taken to
change nothing (`Prog.run`): callbacks are not covered.
-/

namespace Solidity.Examples.TotalSpecs.WithdrawalContract

open Solidity.Examples.Benchmark.SolkeyBench.WithdrawalContract
open MappingSum PaymentConditions
open scoped Scoped
attribute [local semireducible] Path.append Path.index

local instance : InContract := ⟨WithdrawalContract⟩

def becomeRichestCall : Fml WithdrawalContract [] := dl!{ [ becomeRichest(); ] true }
def withdrawCall : Fml WithdrawalContract [] := dl!{ [ withdraw(); ] true }

/-! ## Runs of a sequence -/

section Runs
variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : TStep C Γ Γ₁} {P : TStep C Γ₁ Γ₂} {σ : State C Γ}

/-- `TRun.seq_ok` where the rest returns too. -/
theorem seq_ok_ok {o : Out C σ.H Γ₁} {o' : Out C o.st.H Γ₂} (h : s σ = .ok o)
    (h' : P o.st = .ok o') : TRun.seq s P σ = .ok ⟨o'.st, o.ext.trans o'.ext⟩ := by
  rw [TRun.seq_ok h, h']; rfl

/-- `TRun.seq_ok` where the rest halts. -/
theorem seq_ok_error {o : Out C σ.H Γ₁} {e : THalt} (h : s σ = .ok o) (h' : P o.st = .error e) :
    TRun.seq s P σ = .error e := by
  rw [TRun.seq_ok h, h']; rfl

theorem seq_revertOnly (hs : (s σ).RevertOnly) (hP : ∀ τ, (P τ).RevertOnly) :
    (TRun.seq s P σ).RevertOnly := by
  intro e he
  cases h : s σ with
  | error e' => rw [TRun.seq_err h] at he; cases he; exact hs _ h
  | ok o =>
    cases h' : P o.st with
    | error e' => rw [seq_ok_error h h'] at he; cases he; exact hP _ _ h'
    | ok o' => rw [seq_ok_ok h h'] at he; cases he

theorem assign_revertOnly {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    (TRun.assign l r σ).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

end Runs

section Halves
variable {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
  {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}

/-- `TotalSpec.ofValid'` for a body shown to halt only by a revert, `Prog.revOnly` or not. -/
theorem total_of_revertOnly (hn : FunContract ret body req (.and ens frame) .diamond)
    (hr : FunContract ret body (.not req) .ff .box)
    (hb : ∀ σ : State C ps, (Prog.run (ret.enterT σ).st body).RevertOnly) :
    TotalSpec ret body req ens frame := by
  refine ⟨hn, fun σ hσ => ?_⟩
  have h := hr σ hσ
  cases hP : Prog.run (ret.enterT σ).st body with
  | ok o => rw [hP] at h; exact absurd h.1 (fun hf => hf trivial)
  | error e => exact ⟨e, rfl, .inl (hb σ e hP)⟩

/-- A total specification from a box contract and the runs that return. -/
theorem total_of_box (hn : FunContract ret body req (.and ens frame) .box)
    (hok : ∀ σ : State C ps, holds σ req → ∃ o, Prog.run (ret.enterT σ).st body = .ok o)
    (hr : RevertSpec ret body req) : TotalSpec ret body req ens frame := by
  refine ⟨fun σ hσ => ?_, hr⟩
  have h := hn σ hσ
  obtain ⟨o, ho⟩ := hok σ hσ
  rw [ho] at h ⊢
  exact h

end Halves

/-! ## `becomeRichest` -/

/-- `becomeRichest` halts only by a revert without data. -/
theorem becomeRichest_revertOnly (σ : State WithdrawalContract []) :
    (Prog.run σ (call_part% 2 becomeRichestCall)).RevertOnly := by
  unfold Prog.run; rw [Prog.runR_eq]
  refine seq_revertOnly (s := Stmt.runC _) ?_ fun _ => seq_revertOnly (s := Stmt.runC _) ?_ fun _ =>
    seq_revertOnly (s := Stmt.runC _) ?_ fun _ => seq_revertOnly (s := Stmt.runC _) ?_ fun _ =>
    seq_revertOnly (s := Stmt.runC _) ?_ fun _ => TRes.RevertOnly.ok _
  · refine (Val.evalT_revertOnly _ _).bind fun v => ?_
    split
    · exact TRes.RevertOnly.map' (fun _ he => by cases he; rfl) _
    · exact TRes.RevertOnly.map' (TRes.RevertOnly.ok _) _
  · exact (Val.evalT_revertOnly _ _).bind fun _ => TRes.RevertOnly.ok _
  · exact (Val.evalT_revertOnly _ _).bind (OpLoc.storeT_revertOnly _ _ _)
  · exact assign_revertOnly _ _ _
  · exact assign_revertOnly _ _ _

/-- `requires mostSent < msg.value && pendingWithdrawals[richest] <= type(uint).max - msg.value;
ensures pendingWithdrawals[\old(richest)] == \old(pendingWithdrawals[richest]) + msg.value &&
richest == msg.sender && mostSent == msg.value;` every other credit kept; a revert otherwise.
The bound is a difference, which cannot overflow. -/
theorem becomeRichest_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 becomeRichestCall)
      cdlIn![]{ mostSent < msg.value ∧ pendingWithdrawals[richest] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value }
      cdlIn![old, oldNet]{
        find(storage, pendingWithdrawals[find(old, richest)]) =
            find(old, pendingWithdrawals[find(old, richest)]) + msg.value ∧
          find(storage, richest) = msg.sender ∧ find(storage, mostSent) = msg.value }
      cdlIn![old, oldNet]{ ∀ uint k; (¬ (k = find(old, richest)) →
        find(storage, pendingWithdrawals[k]) = find(old, pendingWithdrawals[k])) } := by
  refine total_of_revertOnly (FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_)
    (FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_) becomeRichest_revertOnly <;>
  (sol_symex; sol_close)

/-- The port's obligation, recorded there as unknown. -/
theorem becomeRichest_spec : ⊢ becomeRichest_obligation := by
  unfold becomeRichest_obligation
  sol_auto

/-- Account `1` is the richest, with a credit of `2^256 - 1`; account `2` sends `1`. -/
def fullCredit : State WithdrawalContract [] :=
  { State.ofStorage (.cons (.prim (uintOfNat 1)) (.cons (.prim (uintOfNat 0))
      (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat (2 ^ 256 - 1))) .nil)
        (.prim (uintOfNat 0))) .nil))) with
    tx := { msgSender := uintOfNat 2, msgValue := uintOfNat 1 } }

/-- **Control**: without the overflow bound there is no total specification, whatever it ensures:
from `fullCredit` the credit overflows and the call reverts. -/
theorem becomeRichest_unbounded_refuted {Γ : Ctx}
    {ens frame : Fml WithdrawalContract ([] ++ (Olds ++ []))} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 becomeRichestCall)
      cdlIn![]{ mostSent < msg.value } ens frame :=
  TotalSpec.not_of_reverts fullCredit
    (Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel))
    ⟨.revert, by with_unfolding_all rfl, .inl rfl⟩

/-! ## `withdraw` -/

/-- `pendingWithdrawals`. -/
abbrev credits : MapSlot WithdrawalContract := ⟨"pendingWithdrawals", rfl⟩

/-- `pendingWithdrawals[msg.sender]`. -/
abbrev credit (σ : State WithdrawalContract []) : Word := credits.entry σ.storage σ.tx.msgSender

/-- **The run of `withdraw`**: where the credit can be paid it returns, the caller's entry cleared
and the credit paid (`State.pay`: funds and ledger) and nothing else changed; where it cannot be
paid it reverts without data. -/
theorem withdraw_run (σ : State WithdrawalContract []) :
    ∃ t, σ.storage.save (credits.cell σ.tx.msgSender) (.prim ⟨0, rfl⟩) = some t ∧
      (σ.canPay σ.tx.msgSender (credit σ) = true →
        ∃ o, Prog.run σ (call_part% 2 withdrawCall) = .ok o ∧
          o.st.withEnv (Δ := []) () = (σ.withStorage t).pay σ.tx.msgSender (credit σ).val) ∧
      (σ.canPay σ.tx.msgSender (credit σ) = false →
        Prog.run σ (call_part% 2 withdrawCall) = .error .revert) := by
  obtain ⟨t, ht⟩ := Storage.save_of_find (credits.find_entry σ.storage σ.tx.msgSender)
    (.prim ⟨0, rfl⟩)
  let τ := σ.push (t := .val .uint) (credit σ)
  have hd : TRun.declLocal .uint (some (.read (.index .map (.loc (.root "pendingWithdrawals" rfl))
      (.simple (.env .msgSender rfl))))) σ = .ok ⟨τ, List.prefix_refl _⟩ := by
    show (Val.evalT _ _ >>= _) = _
    rw [MapSlot.evalEntry]; rfl
  have ha : TRun.assign (.index .map (.loc (.root "pendingWithdrawals" rfl))
      (.simple (.env .msgSender rfl))) (.val (.simple (.lit 0 rfl))) τ =
        .ok ⟨τ.withStorage t, List.prefix_refl _⟩ := by
    show (TRes.ofOpt (σ.storage.save (credits.cell σ.tx.msgSender) (.prim ⟨0, rfl⟩)) >>= _) = _
    rw [ht]; rfl
  have hp : TRun.transfer (.simple (.env .msgSender rfl)) (.simple (.local .here))
      (τ.withStorage t) = if σ.canPay σ.tx.msgSender (credit σ) then
        .ok ⟨(τ.withStorage t).pay σ.tx.msgSender (credit σ).val, List.prefix_refl _⟩
      else .error .revert := rfl
  refine ⟨t, ht, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hp <;> unfold Prog.run <;>
    rw [Prog.runR_eq]
  · exact ⟨_, seq_ok_ok hd (seq_ok_ok ha (seq_ok_ok hp rfl)), rfl⟩
  · exact seq_ok_error hd (seq_ok_error ha (TRun.seq_err hp))

/-- The transfer of the caller's credit returns. -/
def canWithdraw : Fml WithdrawalContract [] :=
  cdlIn![]{ ⟨ msg.sender.transfer(pendingWithdrawals[msg.sender]); ⟩ true }

/-- …exactly when the contract can pay it: funded, and accepted by the callee. -/
theorem canWithdraw_iff (σ : State WithdrawalContract []) :
    holds σ canWithdraw ↔ σ.canPay σ.tx.msgSender (credit σ) = true := by
  have hp : TRun.transfer (.simple (.env .msgSender rfl)) (.read (.index .map
      (.loc (.root "pendingWithdrawals" rfl)) (.simple (.env .msgSender rfl)))) σ =
      if σ.canPay σ.tx.msgSender (credit σ) then
        .ok ⟨σ.pay σ.tx.msgSender (credit σ).val, List.prefix_refl _⟩ else .error .revert := by
    unfold TRun.transfer; rw [MapSlot.evalEntry]; rfl
  unfold canWithdraw
  rw [holds_modal_iff, Prog.runSt_single]
  change Modality.afterRunTR _ _ (((TRun.transfer _ _ σ).map _).bind _) ↔ _
  rw [hp]
  cases σ.canPay σ.tx.msgSender (credit σ)
  · exact ⟨fun h => (nomatch (show THalt.revert = .exhausted from h.1)), nofun⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨trivial, nofun⟩⟩

/-- `requires` the transfer of `pendingWithdrawals[msg.sender]` returns; `ensures` the entry is `0`
and the caller's ledger entry falls by the credit, or stays when the caller is the contract; every
other credit and ledger entry, `richest` and `mostSent` are kept; a revert otherwise. -/
theorem withdraw_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 withdrawCall) canWithdraw
      cdlIn![old, oldNet]{
        find(storage, pendingWithdrawals[msg.sender]) = 0 ∧
          (msg.sender != this → net(msg.sender) =
            net(oldNet, msg.sender) - find(old, pendingWithdrawals[msg.sender])) ∧
          (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)) }
      cdlIn![old, oldNet]{
        (∀ uint k; (k != msg.sender →
          find(storage, pendingWithdrawals[k]) = find(old, pendingWithdrawals[k]) ∧
            net(k) = net(oldNet, k))) ∧
          find(storage, richest) = find(old, richest) ∧
          find(storage, mostSent) = find(old, mostSent) } := by
  refine total_of_box (FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_)
    (fun σ hσ => ?_) (fun σ hσ => ?_)
  · unfold canWithdraw; sol_symex; sol_close
  · obtain ⟨_, _, hok, _⟩ := withdraw_run σ
    exact (hok ((canWithdraw_iff σ).1 hσ)).imp fun _ => And.left
  · obtain ⟨_, _, _, hrev⟩ := withdraw_run σ
    exact ⟨.revert, hrev (Bool.eq_false_iff.2 fun h => hσ ((canWithdraw_iff σ).2 h)), .inl rfl⟩

/-- `withdraw` returns exactly when the funds cover the credit and the callee accepts it. -/
theorem withdraw_returns_iff (σ : State WithdrawalContract []) :
    (∃ o, Prog.run σ (call_part% 2 withdrawCall) = .ok o) ↔
      (credit σ).val ≤ σ.selfBalance.val ∧ RecipientAccepts σ σ.tx.msgSender (credit σ) := by
  rw [← canPay_iff]
  obtain ⟨_, _, hok, hrev⟩ := withdraw_run σ
  refine ⟨fun ⟨o, ho⟩ => ?_, fun h => (hok h).imp fun _ => And.left⟩
  cases h : σ.canPay σ.tx.msgSender (credit σ) with
  | true => rfl
  | false => rw [hrev h] at ho; cases ho

/-- With no credit, only the callee decides. -/
theorem withdraw_zero (σ : State WithdrawalContract []) (h : (credit σ).val = 0) :
    (∃ o, Prog.run σ (call_part% 2 withdrawCall) = .ok o) ↔
      RecipientAccepts σ σ.tx.msgSender (credit σ) := by
  rw [withdraw_returns_iff, h]
  exact and_iff_right (PrimTy.uint_nonneg _)

/-! ## `withdraw_obligation` -/

/-- **For any caller but the contract itself** the port's whole obligation holds. -/
theorem withdraw_spec_other :
    ⊢ .imp cdlIn![]{ msg.sender != this } withdraw_obligation := by
  unfold withdraw_obligation
  sol_auto

/-- The port's `net` clause alone. -/
def netClause : Fml WithdrawalContract [] := dl!{ { old := storage ‖ oldNet := net } [ withdraw(); ]
  net(msg.sender) = net(oldNet, msg.sender) - find(old, pendingWithdrawals[msg.sender]) }

theorem netClause_other : ⊢ .imp cdlIn![]{ msg.sender != this } netClause := by
  unfold netClause
  sol_auto

/-- The contract, account `2`, calls itself with a credit of `5` and funds `5`. -/
def selfCaller : State WithdrawalContract [] :=
  { State.ofStorage (.cons (.prim (uintOfNat 1)) (.cons (.prim (uintOfNat 0))
      (.cons (.map (.cons (uintOfNat 2) (.prim (uintOfNat 5)) .nil)
        (.prim (uintOfNat 0))) .nil))) with
    selfBalance := uintOfNat 5, tx := { msgSender := uintOfNat 2, selfAddress := uintOfNat 2 } }

/-- From `selfCaller` the `net` clause fails: the call returns, the ledger entry stays `0`. -/
theorem netClause_refuted : ¬ (⊢ netClause) :=
  Proves.not_of_not_valid (Fml.not_valid_of_peel [] selfCaller
    (Fml.eval3_ff (dom := Tools.poolDom []) (by decide +kernel)))

private theorem credits_nonneg : ⊨ᶠ dl!{ ∀ uint a; pendingWithdrawals[a] >= 0 } := by sol_close

/-- **The port's obligation is false** at `selfCaller`, where its premises hold. -/
theorem withdraw_refuted : ¬ (⊢ withdraw_obligation) := by
  refine Proves.not_of_not_valid (Fml.not_valid_of_peel [] selfCaller
    (Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ (by decide +kernel)))
  repeat
    first
    | sol_decl_facts
    | exact credits_nonneg selfCaller
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | apply Fml.holds_and_intro

/-! ## Uses at calls -/

/-- `becomeRichest_total` at the diamond: the call returns, the old richest account `c` credited. -/
theorem creditReturns : ⊨ᶠ dl!{ mostSent == 3 → msg.value == 5 → c == richest →
    pendingWithdrawals[richest] == 7 →
    ⟨ becomeRichest(); ⟩ (pendingWithdrawals[c] == 12 ∧ mostSent == 5 ∧ richest == msg.sender) } := by
  total_contract .nonpayable becomeRichest_total
  all_goals (sol_symex; sol_close)

/-- `withdraw_total` at the diamond: the call returns where the transfer does. -/
theorem withdrawReturns : ⊨ᶠ dl!{ ⟨ msg.sender.transfer(pendingWithdrawals[msg.sender]); ⟩ true →
    ⟨ withdraw(); ⟩ pendingWithdrawals[msg.sender] == 0 } := by
  total_contract .nonpayable withdraw_total
  case pre => exact fun σ h => ⟨h, nofun⟩
  case post => sol_symex; sol_close

/-- The richest account outbids itself, so the payment is credited to the caller
(`becomeRichest_total` at the box), who withdraws it (the body inlined) in the same transaction.
A box: a run where either call reverts is accepted. -/
theorem creditThenWithdraw : ⊨ᶠ dl!{ richest == msg.sender → [ becomeRichest(); withdraw(); ]
    (pendingWithdrawals[msg.sender] == 0 ∧ richest == msg.sender ∧ mostSent == msg.value) } := by
  total_contract .nonpayable becomeRichest_total
  all_goals (sol_symex; sol_close)

/-- Every result above, for one axiom pin. -/
def facts :=
  And.intro (@becomeRichest_total []) <| And.intro becomeRichest_spec <|
  And.intro (@becomeRichest_unbounded_refuted [] .tt .tt) <| And.intro withdraw_run <|
  And.intro canWithdraw_iff <| And.intro (@withdraw_total []) <| And.intro withdraw_returns_iff <|
  And.intro withdraw_zero <| And.intro withdraw_spec_other <| And.intro netClause_other <|
  And.intro netClause_refuted <| And.intro withdraw_refuted <| And.intro creditReturns <|
  And.intro withdrawReturns creditThenWithdraw

/--
info: 'Solidity.Examples.TotalSpecs.WithdrawalContract.facts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms facts

end Solidity.Examples.TotalSpecs.WithdrawalContract
