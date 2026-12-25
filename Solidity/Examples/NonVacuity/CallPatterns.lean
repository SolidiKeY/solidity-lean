import Solidity.Examples.CallPatterns.ERC20

/-!
# The protocol premises of the call patterns can be met

`Solidity.Goals.externalCallPatterns` proves each pattern under named
protocol premises (`ProtocolProof`). Here each premise list is met at a
concrete state by a call that succeeds, and the callback premises are broken
by a concrete callback whose outcome violates the conclusion:

* SafeERC20 without callbacks: `transfer_met`, `transferFrom_met`, `approve_met`.
* SafeERC20 with callbacks: `quiet_met`, broken in `callback_breaks_safeCall`.
* Value call: `payment_met`, broken in `callback_breaks_payment`.
* Token accounting: `move_met`.

`noCallback_iff` says how strong `noCallbackDuringCall` is: where the
invariant holds at the call, the premise holds exactly when, among the states
a callee may leave (`State.havoc`), the invariant holds only of the call's.
-/

namespace Solidity.Examples.NonVacuity.CallPatterns

open Solidity.CallPatterns Semantics
open Solidity.Examples.CallPatterns.ERC20 (Holder)

variable {C : Contract} {Γ : Ctx}

/-- Every listed premise holds: what a `ProtocolProof` asks for. -/
def Met (premises : List ProtocolPremise) : Prop := ∀ premise ∈ premises, premise.claim

theorem met_one {p : ProtocolPremise} (h : p.claim) : Met [p] := by
  intro q hq
  cases List.mem_singleton.1 hq
  exact h

/-! ## The states -/

/-- `Holder`'s storage with `held = n`. -/
def holding (n : PrimTy.uint.Denote) : Storage Holder := .cons (.prim n) .nil

/-- The value of `held`. -/
def held (st : Storage Holder) : Int :=
  match (st.get (f := "held") (T := .prim .uint) rfl : SVal (.prim .uint)) with
  | .prim n => n.1

/-- Contract `1` with `held = 7`, a balance of 10 and the recorded outcomes. -/
def start (ext : List (ExtKey × ExtResult)) : State Holder [] :=
  { State.init Holder with
    storage := holding ⟨7, rfl⟩, selfBalance := ⟨10, rfl⟩
    tx := { selfAddress := ⟨1, rfl⟩, ext := ext } }

/-- The state whose transaction records `r` for the call `c`. -/
def recorded (c : SafeCall Holder []) (r : ExtResult) : State Holder [] :=
  start [(c.ext.keyT (start []), r)]

/-- The return words of `true` and `false`. -/
def yes : ExtResult := .ok [⟨1, rfl⟩]
def no : ExtResult := .ok [⟨0, rfl⟩]

/-! ## SafeERC20 without callbacks -/

/-- A call that returns `true` meets the premises and succeeds, as SafeERC20 does. -/
theorem met_of_true (c : SafeCall C Γ) (σ : State C Γ) (h : c.outcome σ = some yes) :
    Met (c.safePremises σ) ∧ c.stmt.runR σ = .ok ⟨σ, List.prefix_refl _⟩ ∧
      c.safeResult σ = .ok ⟨σ, List.prefix_refl _⟩ := by
  have met : Met (c.safePremises σ) := met_one (by
    show c.outcome σ ≠ some (.ok [])
    rw [h]; exact nofun)
  have ran : c.stmt.runR σ = .ok ⟨σ, List.prefix_refl _⟩ := by
    rw [c.run]; unfold SafeCall.resultBy; rw [h]; rfl
  exact ⟨met, ran, (c.run_safe σ met).symm.trans ran⟩

/-- A call that returns `false` meets the premises and reverts, as SafeERC20 does. -/
theorem met_of_false (c : SafeCall C Γ) (σ : State C Γ) (h : c.outcome σ = some no) :
    Met (c.safePremises σ) ∧ c.stmt.runR σ = .error .revert ∧
      c.safeResult σ = .error .revert := by
  have met : Met (c.safePremises σ) := met_one (by
    show c.outcome σ ≠ some (.ok [])
    rw [h]; exact nofun)
  have ran : c.stmt.runR σ = .error .revert := by
    rw [c.run]; unfold SafeCall.resultBy; rw [h]; rfl
  exact ⟨met, ran, (c.run_safe σ met).symm.trans ran⟩

/-- Token `7`: `transfer(2, 3)`, `transferFrom(4, 2, 3)`, `approve(2, 3)`. -/
def transferCall : SafeCall Holder [] := ⟨.lit 7 rfl, .transfer (.lit 2 rfl) (.lit 3 rfl)⟩
def transferFromCall : SafeCall Holder [] :=
  ⟨.lit 7 rfl, .transferFrom (.lit 4 rfl) (.lit 2 rfl) (.lit 3 rfl)⟩
def approveCall : SafeCall Holder [] := ⟨.lit 7 rfl, .approve (.lit 2 rfl) (.lit 3 rfl)⟩

/-- `c` meets its premises both where the token returns `true`, and the call
succeeds, and where it returns `false`, and the call reverts. -/
def MetBothWays (c : SafeCall Holder []) : Prop :=
  (Met (c.safePremises (recorded c yes)) ∧
    c.stmt.runR (recorded c yes) = .ok ⟨recorded c yes, List.prefix_refl _⟩ ∧
    c.safeResult (recorded c yes) = .ok ⟨recorded c yes, List.prefix_refl _⟩) ∧
  (Met (c.safePremises (recorded c no)) ∧
    c.stmt.runR (recorded c no) = .error .revert ∧
    c.safeResult (recorded c no) = .error .revert)

theorem transfer_met : MetBothWays transferCall :=
  ⟨met_of_true _ _ rfl, met_of_false _ _ rfl⟩

theorem transferFrom_met : MetBothWays transferFromCall :=
  ⟨met_of_true _ _ rfl, met_of_false _ _ rfl⟩

theorem approve_met : MetBothWays approveCall :=
  ⟨met_of_true _ _ rfl, met_of_false _ _ rfl⟩

/-! ## SafeERC20 with callbacks -/

/-- The callee returns `true` and leaves any state in which `J` holds: the
call ends normally there. -/
theorem exec_true (c : SafeCall C Γ) (J : StateInv C) (σ : State C Γ) (st : Storage C)
    (nt : Ledger) (sb : PrimTy.uint.Denote) (exit : J.at σ) (back : J.at (σ.havoc st nt sb)) :
    ExecS J σ c.stmt (.ok ⟨σ.havoc st nt sb, List.prefix_refl _⟩) := by
  let τ : State C (.val .bool :: Γ) :=
    (σ.havoc st nt sb).withEnv (TEnv.append [.val .bool] ((true : Bool), ()) σ.env)
  have passes : ExecS J τ (.require (.simple (.local .here))) (.ok ⟨τ, List.prefix_refl _⟩) :=
    .det rfl
  have clause : ExecP J τ SafeCall.requireOk (.ok ⟨τ, List.prefix_refl _⟩) := .cons passes .nil
  exact .tryOk (self := false) (rets := SafeCall.okBinder) (vs := [⟨1, rfl⟩]) (rest := [])
    (r := ((true : Bool), ())) exit back rfl clause nofun

/-- The invariant that the storage, the ledger and the balance are `σ`'s. -/
def unchanged (σ : State C Γ) : StateInv C :=
  ⟨fun τ => τ.storage = σ.storage ∧ τ.net = σ.net ∧ τ.selfBalance = σ.selfBalance, true⟩

theorem unchanged_at (σ : State C Γ) : (unchanged σ).at σ := ⟨rfl, rfl, rfl⟩

theorem unchanged_noCallback (σ : State C Γ) : SafeCall.NoCallback (unchanged σ) σ := by
  rintro st nt sb ⟨hst, hnt, hsb⟩
  cases hst; cases hnt; cases hsb
  rfl

/-- The strength of `noCallbackDuringCall`: with the invariant holding at the
call, it says that of the states a callee may leave, the invariant allows only
the one with the call's storage, ledger and balance. -/
theorem noCallback_iff (J : StateInv C) (σ : State C Γ) (exit : J.at σ) :
    SafeCall.NoCallback J σ ↔ ∀ st nt sb, J.at (σ.havoc st nt sb) ↔
      st = σ.storage ∧ nt = σ.net ∧ sb = σ.selfBalance := by
  constructor
  · intro quiet st nt sb
    constructor
    · intro back
      have same := quiet st nt sb back
      exact ⟨congrArg State.storage same, congrArg State.net same,
        congrArg State.selfBalance same⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact exit
  · intro only st nt sb back
    obtain ⟨rfl, rfl, rfl⟩ := (only st nt sb).1 back
    rfl

/-- The state of the calls with callbacks: the token returns `true`. -/
def calling : State Holder [] := recorded transferCall yes

/-- The callback's write: `held` becomes 8. -/
def written : State Holder [] := calling.havoc (holding ⟨8, rfl⟩) calling.net

/-- `transfer(2, 3)` under `unchanged`: the invariant holds at the call but
not of every state, the premise is met, and the call ends normally in its own
state, as `SafeCall.callbackFree` says. -/
theorem quiet_met :
    (unchanged calling).at calling ∧ ¬ (unchanged calling).at written ∧
    Met [⟨.noCallbackDuringCall, SafeCall.NoCallback (unchanged calling) calling⟩] ∧
    ExecS (unchanged calling) calling transferCall.stmt (.ok ⟨calling, List.prefix_refl _⟩) := by
  refine ⟨unchanged_at _, ?_, met_one (unchanged_noCallback _),
    exec_true _ _ calling calling.storage calling.net calling.selfBalance
      (unchanged_at _) (unchanged_at _)⟩
  rintro ⟨h, _⟩
  exact absurd (congrArg held h) (by decide)

/-- An invariant a contract might keep: `held` is at least 7. -/
def atLeast : StateInv Holder := ⟨fun τ => 7 ≤ held τ.storage, true⟩

/-- A callback that writes `held` keeps `atLeast` and breaks
`noCallbackDuringCall`; the call then ends normally in another state, so the
conclusion of `SafeCall.callbackFree` fails. -/
theorem callback_breaks_safeCall :
    atLeast.at calling ∧ ¬ SafeCall.NoCallback atLeast calling ∧
    ∃ o, ExecS atLeast calling transferCall.stmt o ∧ ¬ o.after .box (· = calling) := by
  have exit : atLeast.at calling := by show (7 : Int) ≤ 7; decide
  have back : atLeast.at written := by show (7 : Int) ≤ 8; decide
  have moved : written ≠ calling := fun h =>
    absurd (congrArg (fun τ => held τ.storage) h) (by decide)
  exact ⟨exit, fun quiet => moved (quiet _ _ _ back),
    _, exec_true _ _ calling _ _ _ exit back, moved⟩

/-! ## The value call -/

/-- `(ok, ) = address(9).call{value: 5}("")`. -/
def payment : ValueCall Holder [.val .bool] := ⟨.here, .lit 9 rfl, .lit 5 rfl⟩

/-- A balance of 10, the success local `false`. -/
def funded : State Holder [.val .bool] := (start []).push (t := .val .bool) false

/-- `funded` with the payment booked. -/
def paid : Out Holder funded.H [.val .bool] := ⟨funded.pay ⟨9, rfl⟩ 5, List.prefix_refl _⟩

theorem paid_run :
    TRun.transfer (.simple payment.recipient) (.simple payment.amount) funded = .ok paid := rfl

/-- The invariant that the payment stays booked; the storage is free. -/
def booked : StateInv Holder :=
  ⟨fun τ => τ.net = [(⟨9, rfl⟩, -5)] ∧ τ.selfBalance = ⟨5, rfl⟩, true⟩

/-- The payment under `booked`: a nonzero amount, a transfer that succeeds, an invariant that fails
before the payment, holds after it, and meets the accounting premise. The
paid branch ends normally with `held` written by the callback; in the failed
branch the callee reverts and nothing is booked. -/
theorem payment_met :
    (payment.amount.evalT funded).1 = 5 ∧
    TRun.transfer (.simple payment.recipient) (.simple payment.amount) funded = .ok paid ∧
    ¬ booked.at funded ∧
    (∀ p, TRun.transfer (.simple payment.recipient) (.simple payment.amount) funded = .ok p →
      booked.at p.st) ∧
    Met (payment.accountingPremises booked funded) ∧
    ExecS booked funded payment.stmt
      (.ok ⟨(paid.st.havoc (holding ⟨8, rfl⟩) paid.st.net paid.st.selfBalance).setLocal
        payment.success (true : Bool), List.prefix_refl _⟩) ∧
    ExecS booked funded payment.stmt
      (.ok ⟨funded.setLocal payment.success (false : Bool), List.prefix_refl _⟩) := by
  have exit : booked.at paid.st := ⟨rfl, rfl⟩
  refine ⟨rfl, paid_run, fun h => (nomatch h.1), ?_, met_one ?_,
    .sendResume rfl paid_run exit ⟨rfl, rfl⟩, .sendFailed rfl paid_run⟩
  · intro p h
    cases paid_run.symm.trans h
    exact exit
  · intro p st nt sb h back
    cases paid_run.symm.trans h
    exact back

/-- A callback that keeps `atLeast` but rewrites the ledger breaks the
accounting premise; the payment then succeeds with another amount booked, so
the conclusion of `ValueCall.callbackAccounting` fails. -/
theorem callback_breaks_payment :
    (∀ p, TRun.transfer (.simple payment.recipient) (.simple payment.amount) funded = .ok p →
      atLeast.at p.st) ∧
    ¬ Met (payment.accountingPremises atLeast funded) ∧
    ∃ o, ExecS atLeast funded payment.stmt o ∧ ¬ o.after .diamond (fun τ =>
      τ = funded.setLocal payment.success (false : Bool) ∨
      ∃ p st, TRun.transfer (.simple payment.recipient) (.simple payment.amount) funded = .ok p ∧
        τ = (p.st.havoc st p.st.net p.st.selfBalance).setLocal payment.success (true : Bool)) := by
  have exit : atLeast.at paid.st := by show (7 : Int) ≤ 7; decide
  have exits : ∀ p, TRun.transfer (.simple payment.recipient) (.simple payment.amount) funded =
      .ok p → atLeast.at p.st := by
    intro p h
    cases paid_run.symm.trans h
    exact exit
  have broken : ∃ o, ExecS atLeast funded payment.stmt o ∧ ¬ o.after .diamond (fun τ =>
      τ = funded.setLocal payment.success (false : Bool) ∨
      ∃ p st, TRun.transfer (.simple payment.recipient) (.simple payment.amount) funded = .ok p ∧
        τ = (p.st.havoc st p.st.net p.st.selfBalance).setLocal payment.success (true : Bool)) := by
    refine ⟨_, .sendResume (st := paid.st.storage) (nt := [(⟨9, rfl⟩, -4)])
      (sb := paid.st.selfBalance) rfl paid_run exit exit, ?_⟩
    rintro (h | ⟨p, st, h, same⟩)
    · exact nomatch congrArg State.net h
    · cases paid_run.symm.trans h
      exact absurd (show ([(⟨9, rfl⟩, -4)] : Ledger) = [(⟨9, rfl⟩, -5)] from
        congrArg State.net same) (by decide)
  refine ⟨exits, fun met => ?_, broken⟩
  obtain ⟨o, ran, fails⟩ := broken
  exact fails (payment.callbackAccounting atLeast funded exits met o ran)

/-! ## Token accounting -/

/-- The token's books before and after `transfer(2, 3)` from contract `1`. -/
def before : TokenLedger := fun a => if a = 1 then 10 else if a = 2 then 4 else 0
def after : TokenLedger := fun a => if a = 1 then 7 else if a = 2 then 7 else 0

def move : TokenMove := ⟨before, after, 1, 2, 3, 3⟩

/-- The movement of the accepted `transferCall`, of 3 tokens, meets the
accounting and the fee premise; the receiver gains 3 and the sender loses 3. -/
theorem move_met :
    transferCall.move calling before after 3 = some move ∧ move.amount = 3 ∧
    Met [move.accountingPremise, move.feePremise] ∧
    move.post 2 = move.pre 2 + move.amount ∧ move.post 1 = move.pre 1 - move.amount := by
  have accounting : move.Accounting := by
    refine ⟨by decide, rfl, rfl, fun a h1 h2 => ?_⟩
    have h1' : a ≠ 1 := h1
    have h2' : a ≠ 2 := h2
    simp only [move, before, after, h1', h2', if_false]
  have met : Met [move.accountingPremise, move.feePremise] := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact accounting
    · cases List.mem_singleton.1 hp
      exact rfl
  exact ⟨rfl, rfl, met, move.mirror_in 2 rfl met, move.mirror_out 1 rfl (met_one accounting)⟩

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.transfer_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer_met

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.transferFrom_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferFrom_met

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.approve_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms approve_met

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.quiet_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quiet_met

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.noCallback_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms noCallback_iff

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.callback_breaks_safeCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callback_breaks_safeCall

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.payment_met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms payment_met

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.callback_breaks_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callback_breaks_payment

/-- info: 'Solidity.Examples.NonVacuity.CallPatterns.move_met' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms move_met

end Solidity.Examples.NonVacuity.CallPatterns
