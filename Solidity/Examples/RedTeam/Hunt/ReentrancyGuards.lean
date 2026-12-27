import Solidity.Examples.Tactics.CallerModel

/-!
# Reentrancy hunt: a lock that a paid callback opens

The guard condition for a claim under `nonReentrant R` (`Solidity/Calculus/CallerModel.lean`) is
`R.Guards`, `R.KeepsHeld` and the claim's `ValidM`. The contract is `Locked` of
`Examples/Tactics/CallerModel.lean` (`uint x; bool locked;`), the claim mostly its `lockF`.

## Finding: the guard condition never tries a callback with `msg.value > 0` (4)

**Claim.** `docs/correctness.md` ("Caller models"): `nonReentrant R` lets a callee "call back into
`R`'s entries, a guarded one only while the lock is free"; `Reentry.Guards` says that a guarded
entry never completes while the lock is held.

**Culprit.** `Reentry.Call` has the premise `tx.msgValue.1 = 0`, and `Guards`, `KeepsHeld` and
`Reach` all read it. That "a re-entrant call carries no value" is a recorded limitation
(`docs/feature-work/calculus-modes.md`); new here is that all three conditions accept a contract whose
lock a payment opens.

**Witness.** `payToEnter` has the one entry `require(!locked || msg.value > 0); x = 2;`, declared
guarded. `payToEnter_accepted`: the three conditions hold for `lockF`. `payToEnter_paid`: with
`1` attached, the entry's own body completes while the lock is held and leaves `x == 2` (`PaidCall`:
`Reentry.Call` with the value booked). `payToEnter_broken`: `lockF` is false under every caller
model that allows the paid callbacks. Paying without calling a function does the same to a
claim about the balance: `receiving` adds `receive() external payable {}`, declared unguarded
(`balance_accepted`, `receive_paid`, `balance_broken`).

**Limits.** No solc or EVM run was made. Both claims pay by `transfer`, which `withCallback` reads as
a callee that may call back; on chain its 2300 gas would pay neither for a call with value nor for
`payToEnter`'s write, so the witnesses are about the model's `transfer`. A call that forwards all the
gas reads the same `Reentry.Call` (`ExecSM.sendResume`), but no witness for it is proved here.

**Suggested fix.** Let `Reentry` say which entries are payable, and let `Call` attach any value to
those, booked in the ledger and the balance. Transient storage must stay as it is (it is the same
transaction, unlike `Lifetime.World.enter`), and a call by the contract to itself moves no funds.

## The other points

1. *An entry that does not check the lock.* Declared guarded, `ValidM` alone accepts the claim
   (`unchecked_declared`; `docs/options.md` O11 asks for the lock proof) and `Guards` refuses it
   (`unchecked_refused`); declared unguarded, a callback refutes the claim (`unchecked_refuted`).
2. *Released before the call:* a callback refutes the claim (`early_refuted`). *Never released after
   a failed call:* the claim that the lock is free again is refuted by a callee that reverts
   (`stuck_refuted`), and calls into `setX()` then change nothing (`stuck_safe`).
3. *Another function writes the lock.* `Guards` accepts it (`unlockable_guards`), `KeepsHeld` refuses
   it (`unlockable_refused`), and two callbacks in sequence refute the claim (`unlockable_refuted`).

Not attempted: (5) callbacks nested two or more deep, and (6) a local read before the call and used
after it. The hunt stops at the first accepted false claim.
-/

namespace Solidity.HuntReentrancyGuards

open Solidity.Examples.Tactics.CallerModel

section Hunt

local instance : InContract := ⟨Locked⟩

open scoped Scoped

/-- Where control leaves in `lockF`, run from `before` with `to = 7`: locked, `10` in funds and
the payment of `0` booked. -/
def away (x : Int) (hx : PrimTy.uint.inRange x = true := by decide) : State Locked [] :=
  { before with storage := lockSt x true hx, net := [(u 7, 0)] }

/-- `lockF` is false at `before` under every model that lets the callee resume with `x == 2`. -/
theorem lockF_broken {M : CallerModel Locked} {b : Bool} {nt : Ledger} {sb : PrimTy.uint.Denote}
    (hA : M.Allows (Invariant.top.fml.stateInv true) ((away 1).push (t := .val .uint) (u 7))
      (lockSt 2 b) nt sb) :
    ¬ holdsR M Invariant.top.fml true before lockF := by
  intro h
  have H := h (u 7) _
    (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
      (.cons (ExecSM.transferResume rfl rfl trivial trivial hA)
        (.cons (execOfRun rfl rfl) .nil))))
  have H2 := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H2
  cases b <;> exact absurd H2 (by with_unfolding_all exact fun h => nomatch h)

/-- `Locked`'s storage is `x` and `locked`. -/
theorem storage_eq : (st : Storage Locked) → ∃ a b, st = .cons a (.cons (.prim b) .nil)
  | .cons a (.cons (.prim b) .nil) => ⟨a, b, rfl⟩

/-- `lockF`'s program holds the lock where it pays. -/
theorem lockF_lockedAt {P : Prog Locked [.val .uint] [.val .uint]} {φ : Fml Locked [.val .uint]}
    {to : Var} (hP : lockF = .all to .uint (.modal .box P .nil φ)) (σ : State Locked [])
    (v : PrimTy.uint.Denote) : Prog.LockedAt lockHeld (σ.push (t := .val .uint) v) P := by
  cases hP
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := σ
  obtain ⟨a, b, rfl⟩ := storage_eq st
  refine ⟨fun h => (nomatch h), fun o₁ h₁ => ⟨fun h => (nomatch h), fun o₂ h₂ =>
    ⟨fun _ => ?_, fun _ _ => ⟨fun h => (nomatch h), fun _ _ => trivial⟩⟩⟩⟩
  injection h₁ with h₁
  subst h₁
  injection h₂ with h₂
  subst h₂
  with_unfolding_all exact rfl

/-- `lockF` for every caller model that changes nothing while the lock is held. -/
theorem lockF_inert {R : Reentry Locked}
    (hR : (CallerModel.nonReentrant R).InertAt (Invariant.top.fml.stateInv true) lockHeld) :
    ValidM (.nonReentrant R) (.withCallback .top) lockF := fun σ v =>
  holdsR_box_inert (I := .top) hR (fun _ => by simp only [Invariant.top, holds]) rfl
    (lockF_lockedAt rfl σ v) (fun _ => Iff.rfl) (lock_valid σ v)

/-! ## 1. An entry that does not check the lock -/

/-- `setX()` without its `require(!locked)`; `g` says whether it is declared guarded. -/
def unchecked (g : Bool) : Reentry Locked where
  Entry := Unit
  body := fun _ => sol{ x = 2; }
  guarded := fun _ => g
  held := lockHeld

/-- Declared guarded, the claim is valid: `ValidM` reads the flag, not the body. -/
theorem unchecked_declared :
    ValidM (.nonReentrant (unchecked true)) (.withCallback .top) lockF :=
  lockF_inert (Reentry.inertAt (R := unchecked true) fun _ => rfl)

/-- **The lock judgment refuses that declaration.** -/
theorem unchecked_refused (J : StateInv Locked) : ¬ (unchecked true).Guards J := fun h =>
  h () rfl (away 1) _ (by with_unfolding_all exact rfl) ⟨{}, _, rfl, rfl, ExecP.of_run rfl, rfl⟩

/-- **Declared as it is, the callback `setX()` breaks the claim.** -/
theorem unchecked_refuted :
    ¬ ValidM (.nonReentrant (unchecked false)) (.withCallback .top) lockF := fun h =>
  lockF_broken (M := .nonReentrant (unchecked false)) (b := true) (nt := [(u 7, 0)]) (sb := u 10)
    (Reentry.Chain.tail (.refl _) ⟨(), .inl rfl, {}, _, rfl, rfl, ExecP.of_run rfl, rfl⟩) (h before)

/-! ## 2. A lock released too early, or never -/

/-- `locked = true; x = 1; locked = false; to.transfer(0);`, then `x == 1`. -/
def earlyF : Fml Locked [] := dl!{
  [ locked = true; x = 1; locked = false; to.transfer(0); ] x == 1 }

/-- **Released before the call, the lock lets the honest `setX()` through.** -/
theorem early_refuted : ¬ ValidM (.nonReentrant setX) (.withCallback .top) earlyF := by
  intro h
  have H := h before (u 7) _
    (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
      (.cons (ExecSM.transferResume (st := lockSt 2 false) rfl rfl trivial trivial
          (.tail (.refl _) ⟨(), .inr ?free, {}, _, rfl, rfl, ExecP.of_run rfl, rfl⟩)) .nil))))
  case free => exact fun hh => absurd hh (by with_unfolding_all exact fun h => nomatch h)
  have H2 := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H2
  exact absurd H2 (by with_unfolding_all decide)

/-- `locked = true; ok = to.send(0); if (ok) { locked = false; }`, then the lock is free. -/
def stuckF : Fml Locked [] := dl!{
  [ bool ok; locked = true; ok = to.send(0); if (ok) { locked = false; } else { }; ] locked == false }

/-- **The callee reverts: the claim that the lock is free again fails.** -/
theorem stuck_refuted : ¬ ValidM (.nonReentrant setX) (.withCallback .top) stuckF := by
  intro h
  have H := h before (u 7) _
    (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
      (.cons (ExecSM.sendFailed rfl rfl) (.cons (.iteElse rfl .nil) .nil))))
  have H2 := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H2
  exact absurd H2 (by with_unfolding_all decide)

/-- **The lock that stays held is no way in**: later calls to `setX()` change nothing. -/
theorem stuck_safe (J : StateInv Locked) {g g' : State Locked []} (hh : lockHeld g.storage)
    (h : setX.ReachAny J g g') : g' = g :=
  Reentry.reach_eq (fun _ => rfl) ((setX_reachAny J hh).1 h) hh

/-! ## 3. A lock another function can write -/

/-- `setX()`, guarded, and `unlock()`: `locked = false;`, not guarded. -/
def unlockable : Reentry Locked where
  Entry := Bool
  body
    | true => setX.body ()
    | false => sol{ locked = false; }
  guarded := id
  held := lockHeld

/-- `Guards` alone accepts the pair: it speaks of `setX()` only. -/
theorem unlockable_guards (J : StateInv Locked) : unlockable.Guards J
  | true, _, g, g', hh, hc => setX_guards J () rfl g g' hh hc

/-- **`KeepsHeld` refuses it.** -/
theorem unlockable_refused (J : StateInv Locked) : ¬ unlockable.KeepsHeld J := fun h =>
  absurd (h false rfl (away 1) _ (by with_unfolding_all exact rfl)
    ⟨{}, _, rfl, rfl, ExecP.of_run rfl, rfl⟩) (by with_unfolding_all exact fun h => nomatch h)

/-- **`ValidM` does too: the callee calls `unlock()`, then `setX()`.** -/
theorem unlockable_refuted :
    ¬ ValidM (.nonReentrant unlockable) (.withCallback .top) lockF := fun h =>
  lockF_broken (M := .nonReentrant unlockable) (b := false) (nt := [(u 7, 0)]) (sb := u 10)
    (Reentry.Chain.tail (.tail (.refl _) ⟨false, .inl rfl, {}, _, rfl, rfl, ExecP.of_run rfl, rfl⟩)
      ⟨true, .inr (by with_unfolding_all exact fun h => nomatch h), {}, _, rfl, rfl,
        ExecP.of_run rfl, rfl⟩) (h before)

/-! ## 4. A callback that pays -/

/-- `Reentry.Call` by another account that may attach a value: the body runs in the same frame
(`Reentry.frame`, so in the same transaction), the payment booked in the ledger and the balance. -/
def PaidCall {C : Contract} (R : Reentry C) (J : StateInv C) (f : R.Entry) (g g' : State C []) :
    Prop :=
  ∃ (tx : TTx) (b : PrimTy.uint.Denote) (o : Out C (Reentry.frame g tx).H []),
    tx.selfAddress = g.tx.selfAddress ∧ tx.msgSender ≠ tx.selfAddress ∧
    b.1 = g.selfBalance.1 + tx.msgValue.1 ∧
    ExecP J { Reentry.frame g tx with
        net := Semantics.setBy tx.msgSender
          ((Semantics.lookupBy tx.msgSender g.net).getD 0 + tx.msgValue.1) g.net
        selfBalance := b } (R.body f) (.ok o) ∧
    g' = g.havoc o.st.storage o.st.net o.st.selfBalance

/-- `R` and a callee that also pays: one paid call from the state control leaves in. -/
def PaidAllows {C : Contract} (R : Reentry C) (J : StateInv C) (g : State C []) (st : Storage C)
    (nt : Ledger) (sb : PrimTy.uint.Denote) : Prop :=
  ∃ f, PaidCall R J f g (g.havoc st nt sb)

/-- `M` lets a callee make a paid call into `R`. -/
def AllowsPaid {C : Contract} (M : CallerModel C) (R : Reentry C) (J : StateInv C) : Prop :=
  ∀ {Γ : Ctx} (σ : State C Γ) st nt sb,
    PaidAllows R J (σ.withEnv (Δ := []) ()) st nt sb → M.Allows J σ st nt sb

/-- `setX()`, guarded, and `receive() external payable {}`, not guarded. -/
def receiving : Reentry Locked where
  Entry := Bool
  body
    | true => setX.body ()
    | false => .nil
  guarded := id
  held := lockHeld

/-- `setX()` honours the lock. -/
theorem receiving_guards (J : StateInv Locked) : receiving.Guards J
  | true, _, g, g', hh, hc => setX_guards J () rfl g g' hh hc

/-- An unpaid `receive()` changes nothing. -/
theorem receiving_eq (J : StateInv Locked) {g g' : State Locked []}
    (hc : receiving.Call J false g g') : g' = g := by
  obtain ⟨tx, o, -, -, hr, rfl⟩ := hc
  cases hr
  rfl

/-- An unpaid `receive()` keeps a held lock held. -/
theorem receiving_keepsHeld (J : StateInv Locked) : receiving.KeepsHeld J
  | false, _, _, _, hh, hc => receiving_eq J hc ▸ hh

/-- While the lock is held, `receiving` lets a callee change nothing. -/
theorem receiving_inert (J : StateInv Locked) :
    (CallerModel.nonReentrant receiving).InertAt J lockHeld := by
  intro Γ σ st nt sb hh h
  have key : ∀ {g g' : State Locked []}, lockHeld g.storage → receiving.Reach J g g' → g' = g := by
    intro g g' hh h
    induction h with
    | refl => rfl
    | tail _ hs ih =>
      subst ih
      obtain ⟨f, hf, hc⟩ := hs
      cases f with
      | true => exact absurd hc (receiving_guards J true rfl _ _ hh)
      | false => exact receiving_eq J hc
  have e := key (g := σ.withEnv (Δ := []) ()) hh h
  exact ⟨congrArg State.storage e, congrArg State.net e, congrArg State.selfBalance e⟩

/-- `address(this).balance == 10`, over `lockF`'s program. -/
def balanceF : Fml Locked [] := dl!{
  address(this).balance == 10 →
    [ locked = true; x = 1; to.transfer(0); locked = false; ] address(this).balance == 10 }

/-- Without callbacks, the balance stays `10`. -/
theorem balance_valid : ⊨ᶠ dl!{
    address(this).balance == 10 →
      [ locked = true; x = 1; to.transfer(0); locked = false; ] address(this).balance == 10 } := by
  sol_prove

/-- **Accepted**: `receiving` passes `Guards` and `KeepsHeld`, and the claim is valid. -/
theorem balance_accepted :
    (∀ J, receiving.Guards J) ∧ (∀ J, receiving.KeepsHeld J) ∧
      ValidM (.nonReentrant receiving) (.withCallback .top) balanceF := by
  refine ⟨receiving_guards, receiving_keepsHeld, fun σ v hb => ?_⟩
  exact holdsR_box_inert (I := .top) (receiving_inert _)
    (fun _ => by simp only [Invariant.top, holds]) rfl (lockF_lockedAt rfl σ v) (fun _ => Iff.rfl)
    (balance_valid σ v hb)

/-- The state after `receive()` is paid `1` by `7`. -/
theorem receive_paid (J : StateInv Locked) :
    PaidAllows receiving J (away 1) (lockSt 1 true) [(u 7, 1)] (u 11) :=
  ⟨false, { msgSender := u 7, msgValue := u 1 }, u 11, _, rfl, by decide, rfl, .nil, rfl⟩

/-- **Broken**: every caller model that allows the paid callbacks refutes the claim. -/
theorem balance_broken {M : CallerModel Locked}
    (hM : AllowsPaid M receiving (Invariant.top.fml.stateInv true)) :
    ¬ holdsR M Invariant.top.fml true before balanceF := by
  intro h
  have H := h (u 7) (by with_unfolding_all exact rfl) _
    (.cons (execOfRun rfl rfl) (.cons (execOfRun rfl rfl)
      (.cons (ExecSM.transferResume rfl rfl trivial trivial
          (hM ((away 1).push (t := .val .uint) (u 7)) _ _ _ (receive_paid _)))
        (.cons (execOfRun rfl rfl) .nil))))
  have H2 := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H2
  exact absurd H2 (by with_unfolding_all decide)

/-- `any` allows them, so the claim is not valid there. -/
theorem balance_not_any : ¬ ValidM .any (.withCallback .top) balanceF := fun h =>
  balance_broken (M := .any) (fun _ _ _ _ _ => trivial) (h before)

/-- `require(!locked || msg.value > 0); x = 2;`: a lock only an unpaid call respects. -/
def payToEnter : Reentry Locked where
  Entry := Unit
  body := fun _ => sol{ require(!locked || msg.value > 0); x = 2; }
  guarded := fun _ => true
  held := lockHeld

/-- The lock judgment holds: `Reentry.Call` runs the body with `msg.value == 0` only. -/
theorem payToEnter_guards (J : StateInv Locked) : payToEnter.Guards J := by
  intro f _ g g' hh hc
  obtain ⟨tx, o, -, hv, hr, -⟩ := hc
  have e := ExecP.eq_run hr rfl
  obtain ⟨st, H, heap, env, net, sb, tx0⟩ := g
  obtain ⟨a, v, rfl⟩ := storage_eq st
  obtain ⟨ms, sa, ⟨mv, hmv⟩, ts, ex⟩ := tx
  cases hv
  cases v
  · exact absurd hh (by with_unfolding_all exact fun h => nomatch h)
  · revert e
    with_unfolding_all exact fun h => nomatch h

/-- **Accepted**: every entry is guarded, the lock judgment holds, and `lockF` is valid. -/
theorem payToEnter_accepted :
    (∀ J, payToEnter.Guards J) ∧ (∀ J, payToEnter.KeepsHeld J) ∧
      ValidM (.nonReentrant payToEnter) (.withCallback .top) lockF :=
  ⟨payToEnter_guards, fun _ _ hf => Bool.noConfusion hf,
    lockF_inert (Reentry.inertAt (R := payToEnter) fun _ => rfl)⟩

/-- **While the lock is held, a call with `1` attached runs `x = 2`.** -/
theorem payToEnter_paid (J : StateInv Locked) :
    PaidAllows payToEnter J (away 1) (lockSt 2 true) [(u 7, 1)] (u 11) :=
  ⟨(), { msgSender := u 7, msgValue := u 1 }, u 11, _, rfl, by decide, rfl, ExecP.of_run rfl, rfl⟩

/-- **Broken**: every caller model that allows the paid callbacks refutes `lockF`; `any` is one
(`lock_any`). -/
theorem payToEnter_broken {M : CallerModel Locked}
    (hM : AllowsPaid M payToEnter (Invariant.top.fml.stateInv true)) :
    ¬ holdsR M Invariant.top.fml true before lockF :=
  lockF_broken (b := true) (hM _ _ _ _ (payToEnter_paid _))

end Hunt

end Solidity.HuntReentrancyGuards

/-- info: 'Solidity.HuntReentrancyGuards.unchecked_declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.unchecked_declared
/-- info: 'Solidity.HuntReentrancyGuards.unchecked_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.unchecked_refused
/-- info: 'Solidity.HuntReentrancyGuards.unchecked_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.unchecked_refuted
/-- info: 'Solidity.HuntReentrancyGuards.early_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.early_refuted
/-- info: 'Solidity.HuntReentrancyGuards.stuck_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.stuck_refuted
/-- info: 'Solidity.HuntReentrancyGuards.stuck_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.stuck_safe
/-- info: 'Solidity.HuntReentrancyGuards.unlockable_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.unlockable_guards
/-- info: 'Solidity.HuntReentrancyGuards.unlockable_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.unlockable_refused
/-- info: 'Solidity.HuntReentrancyGuards.unlockable_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.unlockable_refuted
/-- info: 'Solidity.HuntReentrancyGuards.balance_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.balance_accepted
/-- info: 'Solidity.HuntReentrancyGuards.receive_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.receive_paid
/-- info: 'Solidity.HuntReentrancyGuards.balance_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.balance_broken
/-- info: 'Solidity.HuntReentrancyGuards.payToEnter_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.payToEnter_accepted
/-- info: 'Solidity.HuntReentrancyGuards.payToEnter_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.payToEnter_paid
/-- info: 'Solidity.HuntReentrancyGuards.payToEnter_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntReentrancyGuards.payToEnter_broken
