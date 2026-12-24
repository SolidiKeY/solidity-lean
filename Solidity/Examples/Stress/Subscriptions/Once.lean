import Solidity.Examples.Stress.Subscriptions.Charge
import Solidity.Examples.Stress.Subscriptions.ChargeKeeps
import Solidity.Examples.Stress.Subscriptions.Keeps
import Solidity.Examples.Stress.Subscriptions.Entry

/-!
# At most one charge per period, and none after cancelling

Over every sequence of transactions of `model` (`Semantics/Lifetime.lean`):

* `once_per_period`: once `charge(q, a)` committed at time `t`, no `charge(q, a)` commits before
  `t + period`, whoever calls what in between, a cancellation and a new subscription included;
* `never_after_cancel`, `never_after_cancelFor`: once a subscription is cancelled, no `charge` of
  it commits until a new subscription of its payer does.

**What is assumed.** The time of the first charge is below `2^64`: the source casts it to
`uint64`, and past that bound the property is false (`Overflow.lean`). A run is deterministic: the
token answers but does not call back. `model` lists every external function but `chargeMany`,
the second way to charge, and the getters, which write nothing. So this is the property of the
contract without `chargeMany`: `Refusals.lean` says what stops its proof.

The window ends at `t + period`. `createPlan_spec` shows that a new plan's period is not zero; that
it stays so for every plan reached is not proved here.
-/

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped
open Semantics Lifetime
local instance inOnce : InContract := ⟨Subscriptions⟩

abbrev Word := PrimTy.uint.Denote

/-- An external call with its arguments; addresses are words. `createPlan` casts its period to
`uint64`. -/
inductive Action where
  | createPlan (price period : Word) | setPrice (plan price : Word) | closePlan (plan : Word)
  | subscribe (plan maxPrice : Word) | cancel (plan : Word) | cancelFor (plan payer : Word)
  | charge (plan payer : Word) | isDue (plan payer : Word) | setFee (bps recipient : Word)
  | setPaused (on : Bool) | transferOwnership (newOwner : Word) | acceptOwnership

/-- Two arguments as values of the locals. -/
def two (x y : Word) : Vals := { q := x, a := x, n := x, x, y }

/-- The external interface without `chargeMany`. No function is payable. -/
def model : System Subscriptions (Word × Word × Word) Action where
  deploy := fun (token, recipient, bps) =>
    deployCall.closed (Vals.env { q := bps, a := bps, n := bps, x := token, y := recipient })
  call
    | .createPlan x y => createPlanCall.closed (two x y).cast
    | .setPrice x y => setPriceCall.closed (two x y).env
    | .closePlan x => closePlanCall.closed (two x x).env
    | .subscribe x y => subscribeCall.closed (two x y).env
    | .cancel x => cancelCall.closed (two x x).env
    | .cancelFor x y => cancelForCall.closed (two x y).env
    | .charge x y => chargeCall.closed (two x y).env
    | .isDue x y => isDueCall.closed (two x y).env
    | .setFee x y => setFeeCall.closed (two x y).env
    | .setPaused b => setPausedCall.closed (Vals.env
       { two (PrimTy.dflt .uint) (PrimTy.dflt .uint) with b })
    | .transferOwnership x => transferOwnershipCall.closed (two x x).env
    | .acceptOwnership =>
      acceptOwnershipCall.closed (two (PrimTy.dflt .uint) (PrimTy.dflt .uint)).env

/-- `block.timestamp + plans[q].period == n`, where `tx` enters `s`. -/
def EndsAt (s : World Subscriptions) (tx : TTx) (q n : Word) : Prop :=
  holds { reads s.storage (Vals.env { q, a := q, n }) with tx := tx } periodEnd

/-! ## One transaction -/

theorem entered {s : World Subscriptions} {tx : TTx} {σ : State Subscriptions []}
    (h : s.enter tx = .ok σ) : σ.storage = s.storage ∧ σ.tx = tx := by
  refine ⟨(World.enter_storage h).trans (Storage.resetTransient_none _ rfl), ?_⟩
  unfold World.enter at h
  cases hb : PrimTy.ofInt? .uint (s.balance.1 + tx.msgValue.1) with
  | none => simp only [hb, TRes.ofOpt, bind, Except.bind] at h; cases h
  | some b => simp only [hb, TRes.ofOpt, bind, Except.bind] at h; cases h; rfl

theorem next_of {s t : World Subscriptions} {q a n : Word} (h : s.storage = t.storage) :
    Next s q a n ↔ Next t q a n := by unfold Next; rw [h]
theorem inactive_of {s t : World Subscriptions} {q a : Word} (h : s.storage = t.storage) :
    Inactive s q a ↔ Inactive t q a := by unfold Inactive; rw [h]

/-- No call moves the clock. -/
theorem run_stamp {act : Action} {σ : State Subscriptions []} {o : Out Subscriptions σ.H []}
    (ran : (model.call act).run σ = .ok o) : o.st.tx.timestamp = σ.tx.timestamp := by
  cases act with
  | createPlan x y =>
    let v : Vals := { q := x, a := x, n := σ.tx.timestamp, x, y }
    exact Option.some.inj
      (createPlan_post v ran rfl
      (at6 createPlan_time.fmlValid v σ (rfl : some _ = some _)))
  | setPrice => exact congrArg (·.timestamp) (setPriceCall.keeps_tx rfl rfl ran)
  | closePlan => exact congrArg (·.timestamp) (closePlanCall.keeps_tx rfl rfl ran)
  | subscribe => exact congrArg (·.timestamp) (subscribeCall.keeps_tx rfl rfl ran)
  | cancel => exact congrArg (·.timestamp) (cancelCall.keeps_tx rfl rfl ran)
  | cancelFor => exact congrArg (·.timestamp) (cancelForCall.keeps_tx rfl rfl ran)
  | charge => exact congrArg (·.timestamp) (chargeCall.keeps_tx rfl rfl ran)
  | isDue => exact congrArg (·.timestamp) (isDueCall.keeps_tx rfl rfl ran)
  | setFee => exact congrArg (·.timestamp) (setFeeCall.keeps_tx rfl rfl ran)
  | setPaused => exact congrArg (·.timestamp) (setPausedCall.keeps_tx rfl rfl ran)
  | transferOwnership => exact congrArg (·.timestamp) (transferOwnershipCall.keeps_tx rfl rfl ran)
  | acceptOwnership =>
    have k := acceptOwnershipCall.keeps_tx (v := (two (PrimTy.dflt .uint) (PrimTy.dflt .uint)).env)
      rfl rfl ran
    exact congrArg (·.timestamp) k

/-- A committed call happens at the time of its transaction. -/
theorem run_time {s t : World Subscriptions} {act : Action} {tx : TTx}
    (run : model.run s act tx = .ok t) : t.timestamp = tx.timestamp := by
  obtain ⟨σ, o, enter, ran, rfl⟩ := System.run_ok run
  show o.st.tx.timestamp = _
  rw [run_stamp ran, (entered enter).2]

section
variable {σ : State Subscriptions []} {q a n x y : Word} {b : Bool}
theorem of_next (h : Next (World.ofState σ) q a n) :
    holds (σ.withEnv (Vals.env { q, a, n, b, x, y })) next :=
  (next_iff (v := { q, a, n, b, x, y })).2 h
theorem of_inactive (h : Inactive (World.ofState σ) q a) :
    holds (σ.withEnv (Vals.env { q, a, n, b, x, y })) inactive :=
  (inactive_iff (v := { q, a, n, b, x, y })).2 h
theorem to_next {Γ : Ctx} {σ : State Subscriptions Γ}
    (h : holds (σ.withEnv (Vals.env { q, a, n, b, x, y })) next) :
    Next (World.ofState σ) q a n :=
  (next_iff (v := { q, a, n, b, x, y })).1 h
theorem to_inactive {Γ : Ctx} {σ : State Subscriptions Γ}
    (h : holds (σ.withEnv (Vals.env { q, a, n, b, x, y })) inactive) :
    Inactive (World.ofState σ) q a :=
  (inactive_iff (v := { q, a, n, b, x, y })).1 h
end

/-- Before its end, a schedule stays. -/
theorem run_next {s t : World Subscriptions} {act : Action} {tx : TTx} {q a n : Word}
    (run : model.run s act tx = .ok t) (h : Next s q a n) (time : tx.timestamp.1 < n.1) :
    Next t q a n := by
  obtain ⟨σ, o, enter, ran, rfl⟩ := System.run_ok run
  obtain ⟨hs, ht⟩ := entered enter
  rw [← next_of ((ofState_storage σ).trans hs)] at h
  rw [← ht] at time
  cases act with
  | setPrice x y =>
    exact to_next (setPriceCall.fact { q, a, n, x, y } ran rfl rfl
      setPrice_next.fmlValid (of_next h))
  | closePlan x =>
    exact to_next (closePlanCall.fact { q, a, n, x } ran rfl rfl
      closePlan_next.fmlValid (of_next h))
  | cancel x =>
    exact to_next (cancelCall.fact { q, a, n, x } ran rfl rfl cancel_next.fmlValid (of_next h))
  | cancelFor x y =>
    exact to_next (cancelForCall.fact { q, a, n, x, y } ran rfl rfl
      cancelFor_next.fmlValid (of_next h))
  | isDue x y =>
    exact to_next (isDueCall.fact { q, a, n, x, y } ran rfl rfl isDue_next.fmlValid (of_next h))
  | setFee x y =>
    exact to_next (setFeeCall.fact { q, a, n, x, y } ran rfl rfl setFee_next.fmlValid (of_next h))
  | transferOwnership x =>
    exact to_next (transferOwnershipCall.fact { q, a, n, x } ran rfl rfl
      transferOwnership_next.fmlValid (of_next h))
  | acceptOwnership =>
    exact to_next (acceptOwnershipCall.fact { q, a, n } ran rfl rfl
      acceptOwnership_next.fmlValid (of_next h))
  | setPaused b =>
    exact to_next (setPausedCall.fact { q, a, n, b } ran rfl rfl
      setPaused_next.fmlValid (of_next h))
  | createPlan x y =>
    have k := createPlan_post { q, a, n, x, y } ran rfl
      (at6 createPlan_next.fmlValid { q, a, n, x, y } σ (of_next h))
    unfold Next
    rw [ofState_storage]
    exact k
  | subscribe x y =>
    have k := subscribeCall.fact { q, a, n, x, y } ran rfl rfl subscribe_next.fmlValid (of_next h)
    exact to_next (late_or (by rw [run_stamp ran]; exact time) k)
  | charge x y =>
    by_cases hx : x = q
    · by_cases hy : y = a
      · subst hx; subst hy
        exact absurd trivial (chargeCall.fact₂ { q := x, a := y, n } ran rfl rfl
          charge_early.fmlValid (of_next h)
          ((early_iff (v := { q := x, a := y, n })).2 time))
      · exact to_next (chargeCall.fact₂ { q, a, n, x, y } ran rfl rfl
        charge_next_payer.fmlValid (of_next h)
          (otherPayer_iff.2 hy))
    · exact to_next (chargeCall.fact₂ { q, a, n, x, y } ran rfl rfl
      charge_next_plan.fmlValid (of_next h)
          (otherPlan_iff.2 hx))

/-- `a` subscribing to `q`: the only call that activates its subscription. -/
def Subscribes (act : Action) (tx : TTx) (q a : Word) : Prop :=
  (∃ m, act = .subscribe q m) ∧ tx.msgSender = a

theorem run_inactive {s t : World Subscriptions} {act : Action} {tx : TTx} {q a : Word}
    (run : model.run s act tx = .ok t) (h : Inactive s q a)
    (other : ¬ Subscribes act tx q a) : Inactive t q a := by
  obtain ⟨σ, o, enter, ran, rfl⟩ := System.run_ok run
  obtain ⟨hs, ht⟩ := entered enter
  rw [← inactive_of ((ofState_storage σ).trans hs)] at h
  cases act with
  | setPrice x y =>
    exact to_inactive (setPriceCall.fact { q, a, n := q, x, y } ran rfl rfl
      setPrice_inactive.fmlValid (of_inactive h))
  | closePlan x =>
    exact to_inactive (closePlanCall.fact { q, a, n := q, x } ran rfl rfl
      closePlan_inactive.fmlValid (of_inactive h))
  | cancel x =>
    exact to_inactive (cancelCall.fact { q, a, n := q, x } ran rfl rfl
      cancel_inactive.fmlValid (of_inactive h))
  | cancelFor x y =>
    exact to_inactive (cancelForCall.fact { q, a, n := q, x, y } ran rfl rfl
      cancelFor_inactive.fmlValid (of_inactive h))
  | isDue x y =>
    exact to_inactive (isDueCall.fact { q, a, n := q, x, y } ran rfl rfl
      isDue_inactive.fmlValid (of_inactive h))
  | setFee x y =>
    exact to_inactive (setFeeCall.fact { q, a, n := q, x, y } ran rfl rfl
      setFee_inactive.fmlValid (of_inactive h))
  | transferOwnership x =>
    exact to_inactive (transferOwnershipCall.fact { q, a, n := q, x } ran rfl rfl
      transferOwnership_inactive.fmlValid (of_inactive h))
  | acceptOwnership =>
    exact to_inactive (acceptOwnershipCall.fact { q, a, n := q } ran rfl rfl
      acceptOwnership_inactive.fmlValid (of_inactive h))
  | setPaused b =>
    exact to_inactive (setPausedCall.fact { q, a, n := q, b } ran rfl rfl
      setPaused_inactive.fmlValid (of_inactive h))
  | createPlan x y =>
    have k := createPlan_post { q, a, n := q, x, y } ran rfl
      (at6 createPlan_inactive.fmlValid { q, a, n := q, x, y } σ (of_inactive h))
    unfold Inactive
    rw [ofState_storage]
    exact k
  | subscribe x y =>
    by_cases hx : x = q
    · have hc : σ.tx.msgSender ≠ a := fun hc => other ⟨⟨y, by rw [hx]⟩, ht ▸ hc⟩
      exact to_inactive (subscribeCall.fact₂ { q, a, n := q, x, y } ran rfl rfl
        subscribe_payer.fmlValid (of_inactive h)
          (otherCaller_iff.2 hc))
    · exact to_inactive (subscribeCall.fact₂ { q, a, n := q, x, y } ran rfl rfl
      subscribe_plan.fmlValid (of_inactive h)
          (otherPlan_iff.2 hx))
  | charge x y =>
    exact to_inactive (chargeCall.fact { q, a, n := q, x, y } ran rfl rfl
      charge_keeps_inactive.fmlValid
      (of_inactive h))

/-! ## Sequences of transactions -/

variable {s t : World Subscriptions} {q a n : Word}

theorem step_time {e : Event Action} (step : Step model s e t) :
    s.timestamp.1 ≤ t.timestamp.1 :=
  match step with
  | .commit accepted _ run => run_time run ▸ accepted.2.1
  | .rollback accepted _ _ _ => accepted.2.1
  | .wait later => later

theorem trace_time : {s : World Subscriptions} → {es : List (Event Action)} →
    Trace model s es t → s.timestamp.1 ≤ t.timestamp.1
  | _, _, .nil _ => Int.le_refl _
  | _, _, .cons step rest => Int.le_trans (step_time step) (trace_time rest)

theorem step_next {e : Event Action} (step : Step model s e t) (h : Next s q a n)
    (time : t.timestamp.1 < n.1) : Next t q a n :=
  match step with
  | .commit _ _ run => run_next run h (run_time run ▸ time)
  | .rollback .. | .wait _ => (next_of rfl).1 h

theorem trace_next (time : t.timestamp.1 < n.1) : {s : World Subscriptions} →
    {es : List (Event Action)} → Trace model s es t → Next s q a n → Next t q a n
  | _, _, .nil _, h => h
  | _, _, .cons step rest, h =>
    trace_next time rest (step_next step h (Int.lt_of_le_of_lt (trace_time rest) time))

/-- An execution in which no subscription of `a` to `q` commits; reverted attempts may occur. -/
inductive Quiet (q a : Word) : World Subscriptions → List (Event Action) →
    World Subscriptions → Prop where
  | nil (s : World Subscriptions) : Quiet q a s [] s
  | cons {s t u : World Subscriptions} {e : Event Action} {es : List (Event Action)}
      (step : Step model s e t)
      (other : ∀ act tx, e = .call act tx → model.run s act tx = .ok t → ¬ Subscribes act tx q a)
      (rest : Quiet q a t es u) : Quiet q a s (e :: es) u

theorem quiet_inactive {s : World Subscriptions} {es : List (Event Action)}
    (path : Quiet q a s es t) (h : Inactive s q a) : Inactive t q a := by
  induction path with
  | nil => exact h
  | cons step other _ ih =>
    refine ih ?_
    cases step with
    | commit _ _ run => exact run_inactive run h (other _ _ rfl run)
    | rollback => exact (inactive_of rfl).1 h
    | wait => exact (inactive_of rfl).1 h

/-! ## The two properties -/

/-- `charge` does not commit before the schedule. -/
theorem charge_not_early {tx : TTx} (h : Next s q a n) (time : tx.timestamp.1 < n.1) :
    model.run s (.charge q a) tx ≠ .ok t := by
  intro run
  obtain ⟨σ, o, enter, ran, -⟩ := System.run_ok run
  obtain ⟨hs, ht⟩ := entered enter
  rw [← next_of ((ofState_storage σ).trans hs)] at h
  exact absurd trivial <| chargeCall.fact₂ { q, a, n } ran rfl rfl charge_early.fmlValid (of_next h)
          (early_iff.2 (ht ▸ time))

/-- `charge` does not commit on an inactive subscription. -/
theorem charge_not_inactive {tx : TTx} (h : Inactive s q a) :
    model.run s (.charge q a) tx ≠ .ok t := by
  intro run
  obtain ⟨σ, o, enter, ran, -⟩ := System.run_ok run
  rw [← inactive_of ((ofState_storage σ).trans (entered enter).1)] at h
  exact absurd trivial <|
    chargeCall.fact { q, a, n := q } ran rfl rfl charge_inactive.fmlValid (of_inactive h)

/-- A committed `charge` sets the schedule to the end of the period it is for. -/
theorem charge_sets_next {tx : TTx} (run : model.run s (.charge q a) tx = .ok t)
    (small : tx.timestamp.1 ≤ 18446744073709551615) (ends : EndsAt s tx q n) : Next t q a n := by
  obtain ⟨σ, o, enter, ran, rfl⟩ := System.run_ok run
  obtain ⟨hs, ht⟩ := entered enter
  unfold EndsAt at ends
  rw [← hs, ← ht] at ends
  have k := chargeCall.fact { q, a, n } ran rfl rfl charge_schedule.fmlValid
    ⟨inTime_iff.2 (ht ▸ small), ends⟩
  exact (next_iff (v := { q, a, n })).1 k

/-- **At most one charge per period.** `charge(q, a)` committed at `tx`; `n` is the end of the
period it is for; `es` is
any sequence of `model`'s calls since. Then `charge(q, a)` does not commit at
any time before `n`. -/
theorem once_per_period {s₁ s₂ s₃ : World Subscriptions} {tx tx' : TTx} {es : List (Event Action)}
    (first : model.run s (.charge q a) tx = .ok s₁) (ends : EndsAt s tx q n)
    (small : tx.timestamp.1 ≤ 18446744073709551615) (path : Trace model s₁ es s₂)
    (accepted : s₂.accepts tx') (time : tx'.timestamp.1 < n.1) :
    model.run s₂ (.charge q a) tx' ≠ .ok s₃ :=
  charge_not_early (trace_next (Int.lt_of_le_of_lt accepted.2.1 time) path
    (charge_sets_next first small ends)) time

/-- **No charge after `cancel`**, until a new subscription of the payer commits. -/
theorem never_after_cancel {s₁ s₂ s₃ : World Subscriptions} {tx tx' : TTx}
    {es : List (Event Action)} (cancelled : model.run s (.cancel q) tx = .ok s₁)
    (path : Quiet q tx.msgSender s₁ es s₂) :
    model.run s₂ (.charge q tx.msgSender) tx' ≠ .ok s₃ := by
  refine charge_not_inactive (quiet_inactive path ?_)
  obtain ⟨σ, o, enter, ran, rfl⟩ := System.run_ok cancelled
  let v : Vals := { q, a := tx.msgSender, n := q }
  have here : some σ.tx.msgSender = some tx.msgSender := by rw [(entered enter).2]
  have k := cancelCall.fact v ran rfl rfl cancel_cancels.fmlValid
  exact (inactive_iff (v := v)).1 (k here)

/-- **No charge after the merchant's `cancelFor`**, until a new subscription of the payer commits. -/
theorem never_after_cancelFor {s₁ s₂ s₃ : World Subscriptions} {tx tx' : TTx}
    {es : List (Event Action)} (cancelled : model.run s (.cancelFor q a) tx = .ok s₁)
    (path : Quiet q a s₁ es s₂) :
    model.run s₂ (.charge q a) tx' ≠ .ok s₃ := by
  refine charge_not_inactive (quiet_inactive path ?_)
  obtain ⟨σ, o, enter, ran, rfl⟩ := System.run_ok cancelled
  let v : Vals := { q, a, n := q }
  have k := cancelForCall.fact v ran rfl rfl cancelFor_cancels.fmlValid
  exact (inactive_iff (v := v)).1 (k rfl)

/-- info: 'Solidity.Examples.Stress.Subscriptions.once_per_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms once_per_period
/-- info: 'Solidity.Examples.Stress.Subscriptions.never_after_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_after_cancel
/-- info: 'Solidity.Examples.Stress.Subscriptions.never_after_cancelFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms never_after_cancelFor

end Solidity.Examples.Stress.Subscriptions
