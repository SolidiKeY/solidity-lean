import Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the Ether time lock

Total specifications (`TotalSpec`) of the three functions of the port
`Examples/Benchmark/SolkeyMisc/TimeLock.lean`: `deposit_total`,
`increase_total`, `withdraw_total`.  A specification is of the body, run from
the state its call enters: the credit of `msg.value` to the ledger and to the
funds comes before it, so `deposit`'s frame leaves the ledger alone.

Every bound is a subtraction from the largest `uint`, which cannot overflow.

`withdraw`'s `requires` names its own transfer,
`⟨ msg.sender.transfer(balances[msg.sender]); ⟩ true`: whether a payment is
taken is the transaction's (`State.canPay`, `pays_iff`), which no first-order
clause reads.  The calculus closes a diamond over a payment to `false`
(`LeanTaclet.transferDiamond`), so when `withdraw` returns is read off the
typed run (`withdraw_ends`), and its effects are proved at the box.

The snapshots of a contract are the storage and the ledger (`Olds`), so no
clause compares the contract's funds with those before the call; what
`withdraw` does to them is `withdraw_ends`.
-/

namespace Solidity.Examples.TotalSpecs.EtherTimeLock

open scoped Scoped
open Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
open MappingSum (MapSlot)
open SumInvariants.Withdrawal (word find_word eval_read pay_balance Ends)
local instance : InContract := ⟨TimeLock⟩
attribute [local semireducible] Path.append Path.index

/-- The calls whose returns and bodies the specifications are of. -/
def depositCall : Fml TimeLock [] := dl!{ [ deposit(); ] true }
def increaseCall : Fml TimeLock [] := dl!{ [ increaseLockTime(s); ] true }
def withdrawCall : Fml TimeLock [] := dl!{ [ withdraw(); ] true }

/-! ## `deposit` -/

/-- A sequence halts only by a revert if its parts do. -/
theorem seq_revertOnly {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {s : TStep C Γ Γ₁} {P : TStep C Γ₁ Γ₂}
    {σ : State C Γ} (hs : (s σ).RevertOnly) (hP : ∀ τ, (P τ).RevertOnly) :
    (TRun.seq s P σ).RevertOnly := by
  unfold TRun.seq
  cases h : s σ with
  | ok o => exact (hP o.st).map' _
  | error e => intro e' he; cases he; exact hs _ h

/-- `TotalSpec.ofValid'`, of any body whose runs halt only by a revert. -/
theorem ofValidRun {C : Contract} {Γ rs Γ' ps Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hb : ∀ σ, (Prog.run σ body).RevertOnly)
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box))) :
    TotalSpec ret body req ens frame := by
  refine ⟨FunContract.ofValid' hn, fun σ hq => ?_⟩
  have h := FunContract.ofValid' hr σ hq
  have hb := hb (ret.enterT σ).st
  revert h hb
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h _ => absurd h.1 fun hf => hf trivial
  | error e => exact fun _ hb => ⟨e, rfl, .inl (hb e rfl)⟩

/-- A specification of a call that leaves no result holds in every caller's
context. -/
theorem atCtx {C : Contract} {Γ Δ ps Γf : Ctx} {body : Prog C ([] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([] ++ (Olds ++ ps))}
    (h : TotalSpec (CallRet.none (Γ := Γ)) body req ens frame) :
    TotalSpec (CallRet.none (Γ := Δ)) body req ens frame :=
  ⟨fun σ hq => h.normal σ hq, fun σ hq => h.revert σ hq⟩

/-- `deposit`'s body halts only by a revert: `Prog.revOnly` has no case for
its storage assignment `lockTime[msg.sender] = timeNow + 1 weeks;`. -/
theorem deposit_revertOnly (σ : State TimeLock []) :
    (Prog.run σ (call_part% 2 depositCall)).RevertOnly :=
  seq_revertOnly ((Val.evalT_revertOnly σ _).bind (OpLoc.storeT_revertOnly σ _ _)) fun τ =>
    seq_revertOnly ((Src.valueT_revertOnly τ _).bind fun _ => (Loc.resolveT_revertOnly τ _).bind
      fun _ => (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _)
      fun _ => TRes.RevertOnly.ok _

/-- `requires balances[msg.sender] + msg.value` and `timeNow + 1 weeks` within
`uint`, a revert otherwise, of
`function deposit() { balances[msg.sender] += msg.value; lockTime[msg.sender] = timeNow + 1 weeks; }`:
the caller's balance grows by `msg.value` and its lock ends in a week; every
other entry, `timeNow` and the ledger are kept. -/
theorem deposit_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 depositCall)
      cdlIn![]{
        msg.value <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - balances[msg.sender] ∧
          timeNow <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - 604800 }
      cdlIn![old, oldNet]{
        find(storage, balances[msg.sender]) = find(old, balances[msg.sender]) + msg.value ∧
          find(storage, lockTime[msg.sender]) = find(old, timeNow) + 604800 }
      cdlIn![old, oldNet]{
        find(storage, timeNow) = find(old, timeNow) ∧
          ((∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k]))) ∧
          ((∀ uint k; (k != msg.sender → find(storage, lockTime[k]) = find(old, lockTime[k]))) ∧
          (∀ uint k; net(k) = net(oldNet, k)))) } := by
  refine atCtx (ofValidRun (args := call_part% 0 depositCall) deposit_revertOnly ?_ ?_) <;> (sol_symex; sol_close)

/-! ## `increaseLockTime` -/

/-- `requires lockTime[msg.sender] + _secondsToIncrease` within `uint`, a
revert otherwise, of
`function increaseLockTime(uint256 _secondsToIncrease) { lockTime[msg.sender] += _secondsToIncrease; }`.
Unchecked, this addition wraps, and the original attack withdraws at once. -/
theorem increase_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 increaseCall)
      cdlIn![uint se1]{
        se1 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - lockTime[msg.sender] }
      cdlIn![uint se1, old, oldNet]{
        find(storage, lockTime[msg.sender]) = find(old, lockTime[msg.sender]) + se1 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, timeNow) = find(old, timeNow) ∧
          ((∀ uint k; find(storage, balances[k]) = find(old, balances[k])) ∧
          ((∀ uint k; (k != msg.sender → find(storage, lockTime[k]) = find(old, lockTime[k]))) ∧
          (∀ uint k; net(k) = net(oldNet, k)))) } := by
  refine atCtx (Γ := [.val .uint]) (TotalSpec.ofValid' (args := call_part% 0 increaseCall) ?_ ?_) <;> (sol_symex; sol_close)

/-- The caller `0`, locked until the largest `uint`, adds a second. -/
private def atMax : State TimeLock [.val .uint] :=
  { storage := .cons (.map .nil (.prim (uintOfNat 0)))
      (.cons (.map .nil (.prim (uintOfNat (2 ^ 256 - 1)))) (.cons (.prim (uintOfNat 0)) .nil)),
    H := [], heap := Heap.empty, env := (uintOfNat 1, ()) }

/-- Control: `increaseLockTime` has no total specification with `requires
true`, whatever it ensures: from `atMax` the addition reverts. -/
theorem increase_not_total {ens frame : Fml TimeLock ([] ++ (Olds ++ [.val .uint]))} :
    ¬ TotalSpec (call_part% 1 increaseCall) (call_part% 2 increaseCall) .tt ens frame := by
  refine TotalSpec.not_of_reverts atMax trivial ⟨.revert, ?_, .inl rfl⟩
  have h : (Prog.run atMax (call_part% 2 increaseCall)).halt? = some .revert := by decide +kernel
  change Prog.run atMax _ = _
  revert h
  cases Prog.run atMax (call_part% 2 increaseCall) with
  | ok o => exact nofun
  | error e => exact fun h => congrArg _ (Option.some.inj h)

/-! ## `withdraw`: when it returns -/

/-- `balances` and `lockTime`. -/
abbrev balances : MapSlot TimeLock := ⟨"balances", rfl⟩
abbrev locks : MapSlot TimeLock := ⟨"lockTime", rfl⟩

/-- `balances[msg.sender]`, `lockTime[msg.sender]` and `timeNow` of a state. -/
abbrev balance {Γ : Ctx} (σ : State TimeLock Γ) : MappingSum.Word :=
  word σ.storage (balances.cell σ.tx.msgSender)
abbrev lock {Γ : Ctx} (σ : State TimeLock Γ) : MappingSum.Word := word σ.storage (locks.cell σ.tx.msgSender)
abbrev now {Γ : Ctx} (σ : State TimeLock Γ) : MappingSum.Word := word σ.storage (.ofRoot "timeNow" rfl)

/-- The program expression `m[msg.sender]` reads the caller's entry. -/
theorem read_cell {Γ : Ctx} (σ : State TimeLock Γ) (m : MapSlot TimeLock) :
    (Val.read (.index .map (.loc (.root m.name m.typed)) (.simple (.env .msgSender rfl)))).evalT σ =
      .ok (word σ.storage (m.cell σ.tx.msgSender)) :=
  eval_read rfl rfl

/-- The term `find(storage, m[msg.sender])` reads the caller's entry. -/
theorem eval_cell {Γ : Ctx} (σ : State TimeLock Γ) (m : MapSlot TimeLock) :
    (Tm.app2 .find (.app0 .storage)
      (.app2 (.at .map) (.app0 (.root m.name m.typed)) (.app0 (.env .msgSender)))).eval σ =
      some (word σ.storage (m.cell σ.tx.msgSender)) := by
  rw [Tm.eval_find]
  show ((σ.storage.find (m.cell σ.tx.msgSender)).bind fun w => some w.view) = _
  rw [find_word _ rfl]; rfl

/-- The term `find(storage, timeNow)` reads the time. -/
theorem eval_now {Γ : Ctx} (σ : State TimeLock Γ) :
    (Tm.app2 .find (.app0 .storage) (.app0 (.root "timeNow" rfl))).eval σ = some (now σ) := by
  rw [Tm.eval_find]
  show ((σ.storage.find (.ofRoot "timeNow" rfl)).bind fun w => some w.view) = _
  rw [find_word _ rfl]; rfl

/-- `balances[msg.sender] > 0 ∧ lockTime[msg.sender] < timeNow`. -/
def unlocked : Fml TimeLock [] :=
  cdlIn![]{ balances[msg.sender] > 0 ∧ lockTime[msg.sender] < timeNow }

/-- `msg.sender.transfer(balances[msg.sender]);` returns. -/
def pays : Fml TimeLock [] :=
  cdlIn![]{ ⟨ msg.sender.transfer(balances[msg.sender]); ⟩ true }

/-- `unlocked`, on the values. -/
theorem unlocked_iff (σ : State TimeLock []) :
    holds σ unlocked ↔ 0 < (balance σ).1 ∧ (lock σ).1 < (now σ).1 := by
  refine and_congr
    ((holds_eq_of_eval (p := .bool) (x := (decide ((balance σ).1 > 0) : Bool))
      (y := (true : Bool)) ?_ rfl).trans decide_eq_true_iff)
    ((holds_eq_of_eval (p := .bool) (x := (decide ((lock σ).1 < (now σ).1) : Bool))
      (y := (true : Bool)) ?_ rfl).trans decide_eq_true_iff)
  · rw [Tm.eval_binop, eval_cell σ balances]; rfl
  · rw [Tm.eval_binop, eval_cell σ locks, eval_now]; rfl

/-- The transfer returns exactly where the contract's funds cover the caller's
balance and the caller accepts it (`State.canPay`, `PaymentConditions.canPay_iff`). -/
theorem pays_iff (σ : State TimeLock []) :
    holds σ pays ↔ σ.canPay σ.tx.msgSender (balance σ) = true := by
  unfold pays
  rw [holds_modal_iff, Prog.runSt_single]
  show Modality.diamond.afterRunTR (fun _ => True)
    (((TRun.transfer _ _ σ).map (·.st)).bind (Frames.runSt · .nil)) ↔ _
  simp only [TRun.transfer, read_cell σ balances, ok_bind,
    show (Val.simple (C := TimeLock) (Γ := []) (.env .msgSender rfl)).evalT σ =
      .ok σ.tx.msgSender from rfl]
  cases σ.canPay σ.tx.msgSender (balance σ) with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨trivial, nofun⟩⟩
  | false => exact ⟨fun h => absurd (show THalt.revert = .exhausted from h.1) nofun, nofun⟩

/-- `require(a > b);`, run, for `a` and `b` that return. -/
theorem require_gt {σ : State TimeLock []} {a b : Val TimeLock [] .uint} {x y : MappingSum.Word}
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y) :
    TRun.require (.binop .gt rfl rfl a b) σ =
      if y.1 < x.1 then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
  simp only [TRun.require, Val.evalT.eq_3, ha, hb, ok_bind]
  show (if decide (_ > _) = true then _ else _) = _
  simp only [decide_eq_true_eq]; rfl

/-- **All that `withdraw`'s body does to the funds and when it returns**: it
returns exactly with a balance, after the lock, where the transfer is taken,
and then the funds are debited by the balance (not for a payment to the
contract itself); otherwise it reverts. -/
theorem withdraw_ends (σ : State TimeLock []) :
    Ends σ (fun σ => Prog.run σ (call_part% 2 withdrawCall))
      ((0 < (balance σ).1 ∧ (lock σ).1 < (now σ).1) ∧
        σ.canPay σ.tx.msgSender (balance σ) = true)
      fun t => t.selfBalance.1 = if σ.tx.msgSender = σ.tx.selfAddress then σ.selfBalance.1
        else σ.selfBalance.1 - (balance σ).1 := by
  refine Ends.of_steps ?_
  have r1 := require_gt (σ := σ) (read_cell σ balances)
    (show (Val.simple (.lit 0 rfl)).evalT σ = .ok (PrimTy.ofLit .uint 0 rfl) from rfl)
  have r2 := require_gt (σ := σ) (a := .read (.root "timeNow" rfl)) (eval_read rfl rfl)
    (read_cell σ locks)
  by_cases h1 : 0 < (balance σ).1
  · refine Ends.seq (r1.trans (if_pos h1)) ?_
    by_cases h2 : (lock σ).1 < (now σ).1
    · refine Ends.seq (r2.trans (if_pos h2)) ?_
      rw [show ((0 < (balance σ).1 ∧ (lock σ).1 < (now σ).1) ∧ _) = _ from
        propext (and_iff_right ⟨h1, h2⟩)]
      refine .declRead (balances.cell σ.tx.msgSender) (.assign (balances.cell σ.tx.msgSender)
        fun t _ => .transfer fun hp => ?_)
      exact pay_balance (σ := (σ.push (t := .val .uint) (balance σ)).withStorage t)
        (PaymentConditions.canPay_iff _ _ _ |>.1 hp).1
    · exact Ends.stop (r2.trans (if_neg h2)) fun h => h2 h.1.2
  · exact Ends.stop (r1.trans (if_neg h1)) fun h => h1 h.1.1

/-- The condition of `withdraw_ends`, as a formula. -/
theorem withdraw_when (σ : State TimeLock []) : holds σ (.and unlocked pays) ↔
    (0 < (balance σ).1 ∧ (lock σ).1 < (now σ).1) ∧ σ.canPay σ.tx.msgSender (balance σ) = true :=
  and_congr (unlocked_iff σ) (pays_iff σ)

/-! ## `withdraw`: its effects -/

/-- What `withdraw()` ensures where it returns: the port's first and third clauses,
the third with the case of the contract itself. -/
theorem withdraw_effects :
    FunContract (call_part% 1 withdrawCall) (call_part% 2 withdrawCall) .tt
      cdlIn![old, oldNet]{
        (find(old, balances[msg.sender]) > 0 ∧ find(old, lockTime[msg.sender]) < find(old, timeNow)) ∧
          (find(storage, balances[msg.sender]) = 0 ∧
          ((msg.sender != this → net(msg.sender) = net(oldNet, msg.sender) - find(old, balances[msg.sender])) ∧
          (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)))) } .box := by
  refine FunContract.ofValid' (args := call_part% 0 withdrawCall) ?_
  sol_symex; sol_close

/-- What `withdraw()` keeps where it returns. -/
theorem withdraw_frame :
    FunContract (call_part% 1 withdrawCall) (call_part% 2 withdrawCall) .tt
      cdlIn![old, oldNet]{
        find(storage, timeNow) = find(old, timeNow) ∧
          ((∀ uint k; find(storage, lockTime[k]) = find(old, lockTime[k])) ∧
          ((∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k]))) ∧
          (∀ uint k; (k != msg.sender → net(k) = net(oldNet, k))))) } .box := by
  refine FunContract.ofValid' (args := call_part% 0 withdrawCall) ?_
  sol_symex; sol_close

/-- `requires balances[msg.sender] > 0 && lockTime[msg.sender] < timeNow` and
the transfer taken, a revert otherwise, of `withdraw()`: the caller's balance
is cleared and paid out, its ledger entry down by it (a contract that
withdraws from itself books nothing); every lock, every other balance and
ledger entry, and `timeNow` are kept. -/
theorem withdraw_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 withdrawCall)
      cdlIn![]{
        (balances[msg.sender] > 0 ∧ lockTime[msg.sender] < timeNow) ∧
          ⟨ msg.sender.transfer(balances[msg.sender]); ⟩ true }
      cdlIn![old, oldNet]{
        (find(old, balances[msg.sender]) > 0 ∧ find(old, lockTime[msg.sender]) < find(old, timeNow)) ∧
          (find(storage, balances[msg.sender]) = 0 ∧
          ((msg.sender != this → net(msg.sender) = net(oldNet, msg.sender) - find(old, balances[msg.sender])) ∧
          (msg.sender == this → net(msg.sender) = net(oldNet, msg.sender)))) }
      cdlIn![old, oldNet]{
        find(storage, timeNow) = find(old, timeNow) ∧
          ((∀ uint k; find(storage, lockTime[k]) = find(old, lockTime[k])) ∧
          ((∀ uint k; (k != msg.sender → find(storage, balances[k]) = find(old, balances[k]))) ∧
          (∀ uint k; (k != msg.sender → net(k) = net(oldNet, k))))) } := by
  refine ⟨fun σ hq => ?_, fun σ hq =>
    ⟨.revert, (withdraw_ends σ).reverts fun h => hq ((withdraw_when σ).2 h), .inl rfl⟩⟩
  obtain ⟨o, ho⟩ := (withdraw_ends σ).iff.2 ((withdraw_when σ).1 hq)
  change Prog.run σ _ = .ok o at ho
  have h1 := withdraw_effects σ trivial
  have h2 := withdraw_frame σ trivial
  change Modality.box.afterRunTR _ ((Prog.run σ _).map _) at h1 h2
  change Modality.diamond.afterRunTR _ ((Prog.run σ _).map _)
  rw [ho] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, nofun⟩

/-- The port's clause
`ensures net(msg.sender) == \old(net(msg.sender)) - \old(balances[msg.sender]);`
of `withdraw()`, for a caller other than the contract; for the contract
itself the port refutes it (`Examples/BenchmarkCorpus/Refutations/TimeLock.lean`). -/
theorem withdraw_net : ⊨ᶠ dl!{ msg.sender != this →
    { old := storage ‖ oldNet := net } [ withdraw(); ]
      net(msg.sender) = net(oldNet, msg.sender) - find(old, balances[msg.sender]) } := by
  sol_symex; sol_close

/-! ## The attack -/

/-- `timeNow <= lockTime[msg.sender] → [ increaseLockTime(s); withdraw(); ] false`:
a caller whose lock is not over does not get at its balance through
`increaseLockTime`. -/
theorem increase_then_withdraw : ⊨ᶠ dl!{ timeNow <= lockTime[msg.sender] →
    [ increaseLockTime(s); withdraw(); ] false } := by
  sol_symex; sol_close

/-- Nor in the other order, by the total specification of `withdraw`. -/
theorem withdraw_then_increase : ⊨ᶠ dl!{ timeNow <= lockTime[msg.sender] →
    [ withdraw(); increaseLockTime(s); ] false } := by
  total_contract .nonpayable withdraw_total
  all_goals (sol_symex; sol_close)

/-- `requires` and `ensures timeNow <= lockTime[msg.sender];` of
`increaseLockTime`. -/
theorem increase_keeps_lock :
    FunContract (call_part% 1 increaseCall) (call_part% 2 increaseCall)
      cdlIn![uint se1]{ timeNow <= lockTime[msg.sender] }
      cdlIn![uint se1, old, oldNet]{ timeNow <= lockTime[msg.sender] } .box := by
  refine FunContract.ofValid' (args := call_part% 0 increaseCall) ?_
  sol_symex; sol_close

/-- The same over two transactions: from `σ`, where the lock is not over,
`increaseLockTime` returns in `o`; a `withdraw` by the same caller from that
same storage (so at the same `timeNow`), whatever its other transaction data,
funds and ledger, reverts. -/
theorem increase_withdraw_reverts {σ : State TimeLock [.val .uint]} (h : (now σ).1 ≤ (lock σ).1)
    {o : Out TimeLock σ.H [.val .uint]} (ho : Prog.run σ (call_part% 2 increaseCall) = .ok o)
    {τ : State TimeLock []} (hs : τ.storage = o.st.storage)
    (ha : τ.tx.msgSender = o.st.tx.msgSender) :
    Prog.run τ (call_part% 2 withdrawCall) = .error .revert := by
  refine (withdraw_ends τ).reverts fun hu => ?_
  have hle {Γ : Ctx} (υ : State TimeLock Γ) := (holds_eq_of_eval (σ := υ) (p := .bool)
    (a := .app2 (.binop .le rfl) (.app2 .find (.app0 .storage) (.app0 (.root "timeNow" rfl)))
      (.app2 .find (.app0 .storage) (.app2 (.at .map) (.app0 (.root "lockTime" rfl))
        (.app0 (.env .msgSender))))) (b := .app0 (.lit (true : Bool)))
    (x := (decide ((now υ).1 ≤ (lock υ).1) : Bool)) (y := (true : Bool))
    (by rw [Tm.eval_binop, eval_cell υ locks, eval_now]; rfl) rfl).trans decide_eq_true_iff
  have hk := increase_keeps_lock σ ((hle σ).2 h)
  change Modality.box.afterRunTR _ ((Prog.run σ _).map _) at hk
  rw [ho] at hk
  have hl := (hle _).1 hk.1
  have hu := hu.1.2
  dsimp only [lock, now] at hu
  rw [hs, ha] at hu
  exact absurd (show (now o.st).1 ≤ (lock o.st).1 from hl) (Int.not_le.2 hu)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.deposit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deposit_total

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.increase_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms increase_total

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.increase_not_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms increase_not_total

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.withdraw_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_ends

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.pays_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pays_iff

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.withdraw_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_total

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.withdraw_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_net

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.increase_then_withdraw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms increase_then_withdraw

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.withdraw_then_increase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms withdraw_then_increase

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.increase_withdraw_reverts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms increase_withdraw_reverts

end Solidity.Examples.TotalSpecs.EtherTimeLock
