import Solidity.Calculus.CallPatterns.Sound
import Solidity.Semantics.DeferredCallback
import Solidity.Syntax.Splice

/-!
# A payout that checks, ignores or repairs the success flag

A client of `Solidity.Goals.externalCallPatterns`, used through its proof: three functions
zero `owed` and make the pattern's value call of the old amount to the caller.

* Without callbacks each run is exact (`payout_exact`, `payoutUnchecked_exact`,
  `payoutRestoring_exact`). `payout()` returns paid or reverts (`payout_returns_or_reverts`),
  `payoutUnchecked()` can return unpaid with `owed` zero (`payoutUnchecked_loses`), and
  `payoutRestoring()` returns paid, or unpaid with `owed` unchanged (`payoutRestoring_returns`).
* With callbacks, if the invariant holds where control leaves, then under `balanceAccounting`
  `payout()` reverts or returns with the payment booked
  (`payout_callbacks`); it says nothing about `owed` afterwards, as the pattern leaves the
  storage to the callee.
  Denying the premise refuses the proof (`payout_denied`), the statement fails without it
  (`payout_needs_accounting`), and an invariant meets it (`payout_accounting_met`), under which
  a run returns with `owed` nonzero (`payout_owed_open`).
-/

namespace Solidity.Examples.CallPatternClients.ValuePayout

open Solidity.CallPatterns Solidity.Semantics

/-- Three payouts of `owed` to the caller. They zero `owed`, make the same value
call, and differ in what they do with its success flag. -/
def Payouts : Contract := contract!{
  uint owed;
  function payout() public {
    uint amount = owed;
    owed = 0;
    (bool ok, ) = msg.sender.call{value: amount}("");
    require(ok);
  }
  function payoutUnchecked() public {
    uint amount = owed;
    owed = 0;
    (bool ok, ) = msg.sender.call{value: amount}("");
  }
  function payoutRestoring() public {
    uint amount = owed;
    owed = 0;
    (bool ok, ) = msg.sender.call{value: amount}("");
    if (!ok) { owed = amount; }
  }
}

/-- Reverts when the flag is false. -/
def payout : Prog Payouts [] [] := sol[Payouts]{ payout(); }
/-- Ignores the flag. -/
def payoutUnchecked : Prog Payouts [] [] := sol[Payouts]{ payoutUnchecked(); }
/-- Puts the amount back when the flag is false. -/
def payoutRestoring : Prog Payouts [] [] := sol[Payouts]{ payoutRestoring(); }

/-- The locals at the call: `ok` on top of `amount`. -/
abbrev Locals : Ctx := [.val .bool, .val .uint]

/-- The pattern's value call `(ok, ) = msg.sender.call{value: amount}("")`. -/
def call : ValueCall Payouts Locals := ⟨.here, .env .msgSender rfl, .local (.there .here)⟩

/-- The stored `owed`. -/
def owed {Γ : Ctx} (σ : State Payouts Γ) : PrimTy.uint.Denote :=
  match σ.storage with
  | .cons (.prim v) .nil => v

/-- `σ` with `owed` set. -/
def setOwed {Γ : Ctx} (σ : State Payouts Γ) (v : PrimTy.uint.Denote) : State Payouts Γ :=
  { σ with storage := .cons (.prim v) .nil }

/-- Whether the caller can be paid what is owed: funded and accepted. -/
def payable (σ : State Payouts []) : Bool := σ.canPay σ.tx.msgSender (owed σ)

/-- `owed` zeroed and the old amount paid to the caller, as `State.pay` books it (a payment to
the contract itself changes neither ledger nor balance). -/
def paid (σ : State Payouts []) : State Payouts [] :=
  (setOwed σ ⟨0, rfl⟩).pay σ.tx.msgSender (owed σ).1

/-- The state in which the value call is made. -/
def atCall (σ : State Payouts []) : State Payouts Locals :=
  ((setOwed σ ⟨0, rfl⟩).push (t := .val .uint) (owed σ)).push (t := .val .bool) false

/-- A payout's body: the value call after its setup, then the code `tail`. -/
def body (tail : Prog Payouts Locals Locals) : Prog Payouts [] Locals :=
  .cons (.declLocal .uint (.fresh "se" 1) (some (.read (.root "owed" rfl))))
    (.cons (.assign (.root "owed" rfl) (.val (.simple (.lit 0 rfl))))
      (.cons (.declLocal .bool (.fresh "se" 2) none)
        (.cons call.stmt tail)))

/-- A call of the payout `f` whose code after the value call is `tail`. -/
def withTail (f : Name) (tail : Prog Payouts Locals Locals) : Prog Payouts [] [] :=
  .cons (.call f .nil .none (body tail)) .nil

/-- `require(ok);`. -/
def checkTail : Prog Payouts Locals Locals := .cons (.require (.simple (.local .here))) .nil

/-- `if (!ok) { owed = amount; }`. -/
def restoreTail : Prog Payouts Locals Locals :=
  .cons (.ite (.unop .not rfl rfl (.simple (.local .here)))
    (.cons (.assign (.root "owed" rfl) (.val (.simple (.local (.there .here))))) .nil) .nil) .nil

theorem payout_eq : payout = withTail "payout" checkTail := rfl
theorem payoutUnchecked_eq : payoutUnchecked = withTail "payoutUnchecked" .nil := rfl
theorem payoutRestoring_eq : payoutRestoring = withTail "payoutRestoring" restoreTail := rfl

/-- The pattern's exact run of a value call, taken from the proved goal. -/
theorem valueCall_exact (σ : State Payouts Locals) : call.stmt.runR σ = .ok (call.result σ) :=
  externalCallPatterns_sound.2.2.2.2.2.2.2.1 _ _ call σ

theorem result_eq (σ : State Payouts []) : call.result (atCall σ) =
    if payable σ then ⟨((atCall σ).pay σ.tx.msgSender (owed σ).1).setLocal .here (true : Bool),
        List.prefix_refl _⟩
    else ⟨(atCall σ).setLocal .here (false : Bool), List.prefix_refl _⟩ := rfl

/-- The declarations and the assignment before the value call end in `atCall σ`. -/
theorem prefix_runs (σ : State Payouts []) :
    (Stmt.declLocal .uint (.fresh "se" 1) (some (.read (.root "owed" rfl)))).run σ =
      .ok ⟨σ.push (t := .val .uint) (owed σ), List.prefix_refl _⟩ ∧
    (Stmt.assign (.root "owed" rfl) (.val (.simple (.lit 0 rfl)))).run
        (σ.push (t := .val .uint) (owed σ)) =
      .ok ⟨(setOwed σ ⟨0, rfl⟩).push (t := .val .uint) (owed σ), List.prefix_refl _⟩ ∧
    (Stmt.declLocal .bool (.fresh "se" 2) none).run
        ((setOwed σ ⟨0, rfl⟩).push (t := .val .uint) (owed σ)) =
      .ok ⟨atCall σ, List.prefix_refl _⟩ := by
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  cases st with
  | cons v r => cases v; cases r; exact ⟨rfl, rfl, rfl⟩

/-- A payout runs its tail from the state the pattern's exact theorem gives. -/
theorem withTail_run (f : Name) (tail : Prog Payouts Locals Locals) (σ : State Payouts []) :
    (withTail f tail).run σ = (tail.run (call.result (atCall σ)).st).map fun o =>
      ⟨o.st.withEnv (Δ := []) (), (call.result (atCall σ)).ext.trans o.ext⟩ := by
  obtain ⟨e₁, e₂, e₃⟩ := prefix_runs σ
  have ran : (body tail).run σ = _ := (Prog.run_cons_ok e₁).trans (congrArg _
    ((Prog.run_cons_ok e₂).trans (congrArg _ ((Prog.run_cons_ok e₃).trans
      (congrArg _ (Prog.run_cons_ok (P := tail) (valueCall_exact (atCall σ))))))))
  have called : (Stmt.call f .nil .none (body tail)).run σ = _ :=
    (TRun.callFrom_eq (.none : CallRet [] [] []) (body tail).ext (body tail).runR σ
      ⟨σ, List.prefix_refl _⟩).trans (congrArg _ ran)
  show TRun.seq (Stmt.call f .nil .none (body tail)).runR TRun.nil σ = _
  unfold TRun.seq
  rw [show (Stmt.call f .nil .none (body tail)).runR σ = _ from called]
  cases tail.run (call.result (atCall σ)).st <;> rfl

/-! ## Without callbacks -/

/-- **`payout()`, exactly**: it returns with `owed` zero and the payment made, or it
reverts. -/
theorem payout_exact (σ : State Payouts []) :
    payout.run σ = if payable σ then .ok ⟨paid σ, List.prefix_refl _⟩ else .error .revert := by
  rw [payout_eq, withTail_run, result_eq]
  cases payable σ <;> rfl

/-- **`payoutUnchecked()`, exactly**: it always returns, paid or not. -/
theorem payoutUnchecked_exact (σ : State Payouts []) :
    payoutUnchecked.run σ = if payable σ then .ok ⟨paid σ, List.prefix_refl _⟩
      else .ok ⟨setOwed σ ⟨0, rfl⟩, List.prefix_refl _⟩ := by
  rw [payoutUnchecked_eq, withTail_run, result_eq]
  cases payable σ <;> rfl

/-- **`payoutRestoring()`, exactly**: a refused payment leaves the state it started from. -/
theorem payoutRestoring_exact (σ : State Payouts []) :
    payoutRestoring.run σ = if payable σ then .ok ⟨paid σ, List.prefix_refl _⟩
      else .ok ⟨σ, List.prefix_refl _⟩ := by
  rw [payoutRestoring_eq, withTail_run, result_eq]
  cases payable σ
  · obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
    cases st with
    | cons v r => cases v; cases r; rfl
  · rfl

/-- (2) Whenever `payout()` is called without callbacks, it returns with `owed` zero and the
payment made, or it reverts; `payout_exact` says when. -/
theorem payout_returns_or_reverts (σ : State Payouts []) :
    (∃ o, payout.run σ = .ok o ∧ (owed o.st).1 = 0 ∧ o.st = paid σ) ∨
      payout.run σ = .error .revert := by
  rw [payout_exact]
  cases payable σ
  · exact .inr rfl
  · exact .inl ⟨_, rfl, rfl, rfl⟩

/-- `owed` is 5 and the contract holds `balance`. -/
def owing (balance : PrimTy.uint.Denote) : State Payouts [] :=
  { State.ofStorage (.cons (.prim (p := .uint) ⟨5, rfl⟩) .nil) with
    selfBalance := balance, tx := { msgSender := ⟨9, rfl⟩, selfAddress := ⟨1, rfl⟩ } }

/-- (3) Ignoring the flag: owed 5 and holding 3, `payoutUnchecked()` returns with `owed` zero,
and neither the ledger nor the contract's balance has changed. -/
theorem payoutUnchecked_loses :
    (owed (owing ⟨3, rfl⟩)).1 = 5 ∧
    ∃ o, payoutUnchecked.run (owing ⟨3, rfl⟩) = .ok o ∧ (owed o.st).1 = 0 ∧
      o.st.net = (owing ⟨3, rfl⟩).net ∧ o.st.selfBalance = (owing ⟨3, rfl⟩).selfBalance :=
  ⟨rfl, _, payoutUnchecked_exact _, rfl, rfl, rfl⟩

/-- In that state `payout()` reverts, … -/
example : payout.run (owing ⟨3, rfl⟩) = .error .revert := payout_exact _

/-- … and holding 10 it pays 5: the balance falls to 5 and the caller's ledger entry is `-5`. -/
example : ∃ o, payout.run (owing ⟨10, rfl⟩) = .ok o ∧ (owed o.st).1 = 0 ∧
    o.st.selfBalance.1 = 5 ∧ (lookupBy (⟨9, rfl⟩ : PrimTy.uint.Denote) o.st.net).getD 0 = -5 :=
  ⟨_, payout_exact _, rfl, rfl, rfl⟩

/-- (4) Whenever `payoutRestoring()` returns without callbacks, the payment was made and `owed`
is zero, or nothing was paid and `owed` is unchanged. -/
theorem payoutRestoring_returns (σ : State Payouts []) (o : Out Payouts σ.H [])
    (ran : payoutRestoring.run σ = .ok o) :
    ((owed o.st).1 = 0 ∧ o.st = paid σ) ∨
      (owed o.st = owed σ ∧ o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance) := by
  rw [payoutRestoring_exact] at ran
  cases h : payable σ <;> rw [h] at ran <;> cases ran
  · exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-! ## With callbacks -/

/-- What a returning `payout()` leaves: the payment was accepted and is booked, and the storage
is whatever the callee left. -/
def Booked (σ τ : State Payouts []) : Prop :=
  payable σ = true ∧ ∃ st, τ = { paid σ with storage := st }

/-- The transfer behind the value call, when it succeeds, leaves `paid σ` and the locals. -/
theorem transfer_paid (σ : State Payouts []) {o : Out Payouts σ.H Locals}
    (ran : TRun.transfer (.simple call.recipient) (.simple call.amount) (atCall σ) = .ok o) :
    payable σ = true ∧ o.st = (atCall σ).pay σ.tx.msgSender (owed σ).1 := by
  rw [PaymentWitness.transfer_run] at ran
  change (if payable σ then _ else _) = _ at ran
  cases h : payable σ <;> rw [h] at ran <;> cases ran
  exact ⟨rfl, rfl⟩

/-- A statement that calls nobody back and runs to `o₁`, then a program: the program's callback
runs from `o₁`, and no others. -/
theorem exec_step {C : Contract} {J : StateInv C} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}
    {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {o₁ : Out C σ.H Γ₁} (quiet : s.forksIn J.pay = false)
    (ran : s.run σ = .ok o₁) (o : COut C σ.H Γ₂) :
    ExecP J σ (.cons s P) o ↔ ∃ o', ExecP J o₁.st P o' ∧ o = o'.map (Out.cat o₁) := by
  constructor
  · intro h
    cases h with
    | cons hs hp =>
      have e := hs.eq_run_of_forksIn quiet
      rw [ran] at e; cases e
      exact ⟨_, hp, rfl⟩
    | halt hs => have e := hs.eq_run_of_forksIn quiet; rw [ran] at e; cases e
    | violated hs => have e := hs.eq_run_of_forksIn quiet; rw [ran] at e; cases e
  · rintro ⟨o', hp, rfl⟩
    refine .cons ?_ hp
    have := ExecS.det (J := J) (σ := σ) quiet
    rwa [ran] at this

/-- A body's end with its locals popped, as the call leaves it. -/
def leave {H : HTy} (a : Out Payouts H Locals) : Out Payouts H [] := ⟨a.st.withEnv (), a.ext⟩

/-- The callback runs of a payout are those of its value call and tail from `atCall σ`. -/
theorem withTail_exec (J : StateInv Payouts) (f : Name) (tail : Prog Payouts Locals Locals)
    (σ : State Payouts []) (o : COut Payouts σ.H []) :
    ExecP J σ (withTail f tail) o ↔ ∃ o' : COut Payouts σ.H Locals,
      ExecP J (atCall σ) (.cons call.stmt tail) o' ∧
        o = o'.map leave := by
  obtain ⟨e₁, e₂, e₃⟩ := prefix_runs σ
  have inner (o' : COut Payouts σ.H Locals) : ExecP J σ (body tail) o' ↔
      ExecP J (atCall σ) (.cons call.stmt tail) o' := by
    unfold body
    rw [exec_step rfl e₁]
    constructor
    · rintro ⟨a, h, rfl⟩
      obtain ⟨b, h', rfl⟩ := (exec_step rfl e₂ a).1 h
      obtain ⟨c, h'', rfl⟩ := (exec_step rfl e₃ b).1 h'
      cases c <;> exact h''
    · intro h
      refine ⟨o', (exec_step rfl e₂ _).2 ⟨o', (exec_step rfl e₃ _).2 ⟨o', h, ?_⟩, ?_⟩, ?_⟩ <;>
        cases o' <;> rfl
  unfold withTail
  rw [Solidity.DeferredSource.Callback.singleton_iff]
  constructor
  · intro hs
    rcases hs.call_cases with ⟨_, he, _⟩ | ⟨_, o', _, hb, e⟩
    · cases he
    · refine ⟨o', (inner o').1 hb, ?_⟩
      cases o' <;> cases e <;> rfl
  · rintro ⟨o', h, rfl⟩
    have hs := ExecS.callBody (f := f) (args := .nil) (ret := (.none : CallRet [] [] []))
      (a := ()) rfl ((inner o').2 h)
    cases o' <;> exact hs

/-- (5) **`payout()` with callbacks**, from the pattern's callback theorem. If the invariant holds
where control leaves, then with `balanceAccounting` the only protocol premise every run reverts
or returns with the payment booked. The final storage, `owed` included, is left open. -/
theorem payout_callbacks (J : StateInv Payouts) (σ : State Payouts [])
    (exit : payable σ = true → J.at (paid σ)) :
    ProtocolProof (call.accountingPremises J (atCall σ))
      (∀ o, ExecP J σ payout o → o = .halt .revert ∨ ∃ a, o = .ok a ∧ Booked σ a.st) := by
  intro premises o run
  have pattern := externalCallPatterns_sound.2.2.2.2.2.2.2.2.1 _ _ call J (atCall σ)
    (fun p ran => by
      obtain ⟨h, e⟩ := transfer_paid σ ran
      have := exit h
      unfold StateInv.at at this ⊢
      rw [e]; exact this) premises
  obtain ⟨o, h, rfl⟩ := (withTail_exec J _ checkTail σ _).1 run
  cases h with
  | halt hs =>
    cases hs with
    | sendHalt _ ran => rw [PaymentWitness.send_run] at ran; cases ran
  | violated hs => exact (pattern _ hs).elim
  | cons hs hp =>
    rw [ExecP.eq_run hp rfl]
    rename_i o₁ _
    obtain ⟨τ, ext⟩ := o₁
    rcases pattern _ hs with e | ⟨p, st, ran, e⟩
    · cases e
      exact .inl rfl
    · obtain ⟨h, e'⟩ := transfer_paid σ ran
      obtain ⟨p, _⟩ := p
      cases e'
      cases e
      exact .inr ⟨_, rfl, h, st, rfl⟩

/-- The proof lists one protocol premise, and reports it by its key. -/
theorem payout_reports (J : StateInv Payouts) (σ : State Payouts []) :
    ProtocolPremise.reportKeys (call.accountingPremises J (atCall σ)) = ["balanceAccounting"] :=
  rfl

/-- Denying `balanceAccounting` refuses the proof, by the goal's policy clause. -/
theorem payout_denied (J : StateInv Payouts) (σ : State Payouts []) :
    ProtocolAssumption.allows [] [.balanceAccounting]
      ((call.accountingPremises J (atCall σ)).map ProtocolPremise.assumption) = false :=
  externalCallPatterns_sound.2.2.2.2.2.2.2.2.2.1 _ _ (List.mem_singleton.2 rfl)

/-- The premise is used: with no invariant a callee may change the ledger, and then `payout()`
returns with another ledger than the payment's. -/
theorem payout_needs_accounting : ∃ (J : StateInv Payouts) (σ : State Payouts []),
    (payable σ = true → J.at (paid σ)) ∧
      ¬ ∀ o, ExecP J σ payout o → o = .halt .revert ∨ ∃ a, o = .ok a ∧ Booked σ a.st := by
  refine ⟨⟨fun _ => True, false⟩, owing ⟨10, rfl⟩, fun _ => trivial, fun all => ?_⟩
  have sent := ExecS.sendResume (J := ⟨fun _ => True, false⟩) (σ := atCall (owing ⟨10, rfl⟩))
    (pv := .here) (r := .simple call.recipient) (a := .simple call.amount) (full := true)
    (st := (owing ⟨10, rfl⟩).storage) (nt := []) (sb := ⟨0, rfl⟩) rfl rfl trivial trivial
  have run := (withTail_exec _ "payout" checkTail _ _).2 ⟨_, .cons sent (.of_run rfl), rfl⟩
  rcases all _ run with e | ⟨a, e', _, st, e⟩
  · cases e
  cases e'
  have wrong : (0 : Int) = 5 := congrArg (·.selfBalance.1) e
  cases wrong

/-- An invariant that fixes the ledger and the balance at the booked payment. -/
def bookedInv (σ : State Payouts []) : StateInv Payouts :=
  ⟨fun τ => τ.net = (paid σ).net ∧ τ.selfBalance = (paid σ).selfBalance, false⟩

/-- The premise can be met: `bookedInv` satisfies it. -/
theorem payout_accounting_met (σ : State Payouts []) (o : COut Payouts σ.H [])
    (run : ExecP (bookedInv σ) σ payout o) :
    o = .halt .revert ∨ ∃ a, o = .ok a ∧ Booked σ a.st := by
  refine payout_callbacks (bookedInv σ) σ (fun _ => ⟨rfl, rfl⟩) (fun premise listed => ?_) o run
  cases List.mem_singleton.1 listed
  intro p st nt sb ran kept
  obtain ⟨_, e⟩ := transfer_paid σ ran
  rw [e]; exact kept

/-- Under `bookedInv`, which meets every premise, `payout()` can return, and with `owed` 7: the
callee may leave any storage. -/
theorem payout_owed_open : ∃ a, ExecP (bookedInv (owing ⟨10, rfl⟩)) (owing ⟨10, rfl⟩) payout
    (.ok a) ∧ (owed a.st).1 = 7 := by
  have sent := ExecS.sendResume (J := bookedInv (owing ⟨10, rfl⟩))
    (σ := atCall (owing ⟨10, rfl⟩)) (pv := .here) (r := .simple call.recipient)
    (a := .simple call.amount) (full := true) (st := .cons (.prim (p := .uint) ⟨7, rfl⟩) .nil)
    (nt := (paid (owing ⟨10, rfl⟩)).net) (sb := (paid (owing ⟨10, rfl⟩)).selfBalance)
    rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact ⟨_, (withTail_exec _ "payout" checkTail _ _).2 ⟨_, .cons sent (.of_run rfl), rfl⟩, rfl⟩

/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payout_returns_or_reverts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payout_returns_or_reverts
/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payoutUnchecked_loses'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payoutUnchecked_loses
/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payoutRestoring_returns'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payoutRestoring_returns
/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payout_callbacks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payout_callbacks
/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payout_denied'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payout_denied
/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payout_needs_accounting'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payout_needs_accounting
/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payout_accounting_met'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payout_accounting_met
/-- info: 'Solidity.Examples.CallPatternClients.ValuePayout.payout_owed_open'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms payout_owed_open

end Solidity.Examples.CallPatternClients.ValuePayout
