import Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the Ether time lock

Total specifications (`TotalSpec`) of the three functions of the port
`Examples/Benchmark/SolkeyMisc/TimeLock.lean`: `deposit_total`,
`increase_total`, `withdraw_total`.  A specification is of the body, run from
the state its call enters: the credit of `msg.value` to the ledger and to the
funds comes before it, so `deposit`'s frame leaves the ledger alone.

Every bound is a subtraction from the largest `uint`, which cannot overflow.  Whether a payment is taken is the transaction's
(`State.canPay`), which no first-order clause reads; `withdraw`'s `requires`
says it by the transfer itself, `⟨ msg.sender.transfer(balances[msg.sender]); ⟩ true`
(`pays_iff`).  The calculus has no diamond rule for a payment
(`LeanTaclet.transferDiamond`), so when `withdraw` returns is read off the
typed run (`withdraw_run`), and its effects are proved at the box.
-/

namespace Solidity.Examples.TotalSpecs.EtherTimeLock

open scoped Scoped
open Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
local instance : InContract := ⟨TimeLock⟩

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

/-- The slot `m[msg.sender]` of a mapping `m` of the contract. -/
abbrev cellRef {Γ : Ctx} (σ : State TimeLock Γ) (m : Name)
    (h : TimeLock.rootType m = some (.ref (.mapping .uint .uint))) : SRef TimeLock .uint :=
  (SRef.ofRoot m h).index .map σ.tx.msgSender

/-- A mapping takes every key: the slot has a value. -/
theorem cellRef_total {Γ : Ctx} (σ : State TimeLock Γ) (m : Name)
    (h : TimeLock.rootType m = some (.ref (.mapping .uint .uint))) :
    (cellRef σ m h).path.total = true := by
  simp only [SRef.index, SRef.append, SRef.ofRoot, Path.append, Path.index, Path.total]

/-- The caller's entry `m[msg.sender]`. -/
def cell {Γ : Ctx} (σ : State TimeLock Γ) (m : Name)
    (h : TimeLock.rootType m = some (.ref (.mapping .uint .uint))) : PrimTy.uint.Denote :=
  ((σ.storage.find (cellRef σ m h)).map SVal.view).getD (PrimTy.dflt .uint)

/-- `balances[msg.sender]`, `lockTime[msg.sender]` and `timeNow` of a state. -/
abbrev balance {Γ : Ctx} (σ : State TimeLock Γ) : PrimTy.uint.Denote := cell σ "balances" rfl
abbrev lock {Γ : Ctx} (σ : State TimeLock Γ) : PrimTy.uint.Denote := cell σ "lockTime" rfl
def now {Γ : Ctx} (σ : State TimeLock Γ) : PrimTy.uint.Denote :=
  (SFields.get (f := "timeNow") σ.storage rfl).view

/-- The slot of the caller holds its entry… -/
theorem find_cell {Γ : Ctx} (σ : State TimeLock Γ) (m : Name)
    (h : TimeLock.rootType m = some (.ref (.mapping .uint .uint))) :
    ∃ v, σ.storage.find (cellRef σ m h) = some v ∧ v.view = cell σ m h := by
  unfold cell
  cases hf : σ.storage.find (cellRef σ m h) with
  | none => exact absurd hf (Storage.find_ne_none_total _ _ (cellRef_total σ m h))
  | some v => exact ⟨v, rfl, rfl⟩

/-- …which the program expression `m[msg.sender]` reads… -/
theorem evalT_cell {Γ : Ctx} (σ : State TimeLock Γ) (m : Name)
    (h : TimeLock.rootType m = some (.ref (.mapping .uint .uint))) :
    (Val.read (.index .map (.loc (.root m h)) (.simple (.env .msgSender rfl)))).evalT σ =
      .ok (cell σ m h) := by
  obtain ⟨v, hv, e⟩ := find_cell σ m h
  show (TRes.ofOpt (σ.storage.find (cellRef σ m h)) >>= fun v => pure v.view) = _
  rw [hv, ← e]; rfl

/-- …and so does the term `find(storage, m[msg.sender])`. -/
theorem eval_cell {Γ : Ctx} (σ : State TimeLock Γ) (m : Name)
    (h : TimeLock.rootType m = some (.ref (.mapping .uint .uint))) :
    (Tm.app2 .find (.app0 .storage)
      (.app2 (.at .map) (.app0 (.root m h)) (.app0 (.env .msgSender)))).eval σ =
      some (cell σ m h) := by
  obtain ⟨v, hv, e⟩ := find_cell σ m h
  rw [Tm.eval_find]
  show ((σ.storage.find (cellRef σ m h)).bind fun w => some w.view) = _
  rw [hv, ← e]; rfl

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
      (y := (true : Bool)) ?_ rfl).trans decide_eq_true_iff) <;>
  · rw [Tm.eval_binop, eval_cell]; rfl

/-- The transfer returns exactly where the contract's funds cover the
caller's balance and the caller accepts it. -/
theorem pays_iff (σ : State TimeLock []) :
    holds σ pays ↔ σ.canPay σ.tx.msgSender (balance σ) = true := by
  unfold pays
  rw [holds_modal_iff, Prog.runSt_single]
  show Modality.diamond.afterRunTR (fun _ => True)
    (((TRun.transfer _ _ σ).map (·.st)).bind (Frames.runSt · .nil)) ↔ _
  simp only [TRun.transfer, evalT_cell, ok_bind, show (Val.simple (C := TimeLock) (Γ := [])
    (.env .msgSender rfl)).evalT σ = .ok σ.tx.msgSender from rfl]
  cases σ.canPay σ.tx.msgSender (balance σ) with
  | true => exact ⟨fun _ => rfl, fun _ => ⟨trivial, nofun⟩⟩
  | false => exact ⟨fun h => absurd (show THalt.revert = .exhausted from h.1) nofun, nofun⟩

/-- `require(balances[msg.sender] > 0);`, run. -/
theorem require_balance (σ : State TimeLock []) :
    TRun.require (.binop .gt rfl rfl (.read (.index .map (.loc (.root "balances" rfl))
      (.simple (.env .msgSender rfl)))) (.simple (.lit 0 rfl))) σ =
      if 0 < (balance σ).1 then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
  simp only [TRun.require, Val.evalT.eq_3, evalT_cell, ok_bind]
  show (if decide (_ > _) = true then _ else _) = _
  simp only [decide_eq_true_eq]; rfl

/-- `require(timeNow > lockTime[msg.sender]);`, run. -/
theorem require_lock (σ : State TimeLock []) :
    TRun.require (.binop .gt rfl rfl (.read (.root "timeNow" rfl)) (.read (.index .map
      (.loc (.root "lockTime" rfl)) (.simple (.env .msgSender rfl))))) σ =
      if (lock σ).1 < (now σ).1 then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert := by
  simp only [TRun.require, Val.evalT.eq_3, evalT_cell, ok_bind, show (Val.read (C := TimeLock)
    (Γ := []) (p := .uint) (.root "timeNow" rfl)).evalT σ = .ok (now σ) from rfl]
  show (if decide (_ > _) = true then _ else _) = _
  simp only [decide_eq_true_eq]; rfl

/-- Without a balance or before the lock is over, `withdraw` reverts. -/
theorem withdraw_locked (σ : State TimeLock [])
    (h : ¬ (0 < (balance σ).1 ∧ (lock σ).1 < (now σ).1)) :
    Prog.run σ (call_part% 2 withdrawCall) = .error .revert := by
  have hr : Prog.run σ (call_part% 2 withdrawCall) =
    TRun.seq (TRun.require _) (TRun.seq (TRun.require _) _) σ := rfl
  simp only [TRun.seq] at hr
  rw [require_balance] at hr
  by_cases h1 : 0 < (balance σ).1
  · rw [if_pos h1] at hr
    dsimp only at hr
    rw [require_lock, if_neg fun h2 => h ⟨h1, h2⟩] at hr
    exact hr
  · rw [if_neg h1] at hr; exact hr

/-- With a balance and after the lock, `withdraw` ends as its transfer does. -/
theorem withdraw_unlocked (σ : State TimeLock []) (h1 : 0 < (balance σ).1)
    (h2 : (lock σ).1 < (now σ).1) :
    if σ.canPay σ.tx.msgSender (balance σ) = true
      then ∃ o, Prog.run σ (call_part% 2 withdrawCall) = .ok o
      else Prog.run σ (call_part% 2 withdrawCall) = .error .revert := by
  obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1 (Storage.write_ne_none_total σ.storage
    (cellRef σ "balances" rfl) (cellRef_total σ _ rfl) (.prim (PrimTy.ofLit .uint 0 rfl)))
  have ha : TRun.assign (C := TimeLock) (Γ := [.val .uint])
      (.index .map (.loc (.root "balances" rfl)) (.simple (.env .msgSender rfl)))
      (.val (.simple (.lit 0 rfl))) (σ.push (t := .val .uint) (balance σ)) =
      .ok ⟨(σ.push (t := .val .uint) (balance σ)).withStorage st, List.prefix_refl _⟩ := by
    show (TRes.ofOpt (σ.storage.write (cellRef σ "balances" rfl)
      (.prim (PrimTy.ofLit .uint 0 rfl))) >>= _) = _
    rw [hst]; rfl
  have hp : TRun.transfer (C := TimeLock) (Γ := [.val .uint]) (.simple (.env .msgSender rfl))
      (.simple (.local .here)) ((σ.push (t := .val .uint) (balance σ)).withStorage st) =
      if σ.canPay σ.tx.msgSender (balance σ) = true then
        .ok ⟨((σ.push (t := .val .uint) (balance σ)).withStorage st).pay σ.tx.msgSender
          (balance σ).1, List.prefix_refl _⟩
      else .error .revert := rfl
  have hr : Prog.run σ (call_part% 2 withdrawCall) =
    TRun.seq (TRun.require _) (TRun.seq (TRun.require _) (TRun.seq (TRun.declLocal _ _)
      (TRun.seq (TRun.assign _ _) (TRun.seq (TRun.transfer _ _) TRun.nil)))) σ := rfl
  simp only [TRun.seq] at hr
  rw [require_balance, if_pos h1] at hr
  dsimp only at hr
  rw [require_lock, if_pos h2] at hr
  simp only [TRun.declLocal, evalT_cell, ok_bind, pure, Except.pure] at hr
  rw [ha] at hr
  dsimp only at hr
  rw [hp] at hr
  split
  · next h3 => rw [if_pos h3] at hr; exact ⟨_, hr⟩
  · next h3 => rw [if_neg h3] at hr; exact hr

/-- **When `withdraw` returns**: `requires balances[msg.sender] > 0`, the lock
over, and the transfer taken; it reverts otherwise. -/
theorem withdraw_run (σ : State TimeLock []) :
    (holds σ (.and unlocked pays) → ∃ o, Prog.run σ (call_part% 2 withdrawCall) = .ok o) ∧
    (¬ holds σ (.and unlocked pays) →
      Prog.run σ (call_part% 2 withdrawCall) = .error .revert) := by
  have e : holds σ (.and unlocked pays) ↔ _ := and_congr (unlocked_iff σ) (pays_iff σ)
  rw [e]
  by_cases h : 0 < (balance σ).1 ∧ (lock σ).1 < (now σ).1
  · have hr := withdraw_unlocked σ h.1 h.2
    split at hr
    · next h3 => exact ⟨fun _ => hr, fun hn => absurd ⟨h, h3⟩ hn⟩
    · next h3 => exact ⟨fun hq => absurd hq.2 h3, fun _ => hr⟩
  · exact ⟨fun hq => absurd hq.1 h, fun _ => withdraw_locked σ h⟩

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
  refine ⟨fun σ hq => ?_, fun σ hq => ⟨.revert, (withdraw_run σ).2 hq, .inl rfl⟩⟩
  obtain ⟨o, ho⟩ := (withdraw_run σ).1 hq
  have h1 := withdraw_effects σ trivial
  have h2 := withdraw_frame σ trivial
  change Modality.box.afterRunTR _ ((Prog.run σ _).map _) at h1 h2
  change Modality.diamond.afterRunTR _ ((Prog.run σ _).map _)
  rw [ho] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, nofun⟩

/-- The port's clause
`ensures net(msg.sender) == \old(net(msg.sender)) - \old(balances[msg.sender]);`
of `withdraw()`, for a caller other than the contract; for the contract
itself the port refutes it (`BenchmarkCorpus/Refutations/TimeLock.lean`). -/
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
`increaseLockTime` returns in `o`; any later `withdraw` by the same caller
from that storage, whatever its other transaction data, funds and ledger,
reverts. -/
theorem increase_withdraw_reverts {σ : State TimeLock [.val .uint]} (h : (now σ).1 ≤ (lock σ).1)
    {o : Out TimeLock σ.H [.val .uint]} (ho : Prog.run σ (call_part% 2 increaseCall) = .ok o)
    {τ : State TimeLock []} (hs : τ.storage = o.st.storage)
    (ha : τ.tx.msgSender = o.st.tx.msgSender) :
    Prog.run τ (call_part% 2 withdrawCall) = .error .revert := by
  refine withdraw_locked τ fun hu => ?_
  have hle {Γ : Ctx} (υ : State TimeLock Γ) := (holds_eq_of_eval (σ := υ) (p := .bool)
    (a := .app2 (.binop .le rfl) (.app2 .find (.app0 .storage) (.app0 (.root "timeNow" rfl)))
      (.app2 .find (.app0 .storage) (.app2 (.at .map) (.app0 (.root "lockTime" rfl))
        (.app0 (.env .msgSender))))) (b := .app0 (.lit (true : Bool)))
    (x := (decide ((now υ).1 ≤ (lock υ).1) : Bool)) (y := (true : Bool))
    (by rw [Tm.eval_binop, eval_cell]; rfl) rfl).trans decide_eq_true_iff
  have hk := increase_keeps_lock σ ((hle σ).2 h)
  change Modality.box.afterRunTR _ ((Prog.run σ _).map _) at hk
  rw [ho] at hk
  have hl := (hle _).1 hk.1
  have e : lock τ = cell o.st "lockTime" rfl := by
    show cell τ "lockTime" rfl = _
    unfold cell cellRef; rw [hs, ha]
  have e' : now τ = now o.st := by unfold now; rw [hs]
  rw [e, e'] at hu
  exact absurd (show (now o.st).1 ≤ (cell o.st "lockTime" rfl).1 from hl) (Int.not_le.2 hu.2)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.deposit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deposit_total

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.increase_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms increase_total

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.increase_not_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms increase_not_total

/-- info: 'Solidity.Examples.TotalSpecs.EtherTimeLock.withdraw_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_run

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
