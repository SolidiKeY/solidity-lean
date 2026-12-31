import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.CallbackDerive
import Solidity.Theory.Mutability.Payable
import Solidity.Tools.Counterexample
import Solidity.Examples.Tactics.Callback

/-!
# Transaction-environment hunt: sender, value, time and balance

Two findings (`Unfunded`, `EnvInvariant`); the other attacks failed, and their theorems say how.

## Finding 1. A contract without funds pays itself (`Unfunded`)

**Claim.** `(bool ok, ) = payable(this).call{value: 5}("")` runs the contract's `receive` as the
EVM does (`Examples/Tactics/SelfCall.lean`, "A value call to the contract runs `receive`"), so what
the calculus proves after it is true of the contract.

**Culprit.** `Solidity/Syntax/Elab/Stmt.lean`, `elabValueCallWith`: when the contract
declares a `receive`, a value call whose receiver is the contract becomes a `try` of `receive`, and
neither that `try` (`TRun.tryCall`) nor its rule (`tryCallSelfBox`) compares the value with the
balance. A `send` does (`State.canPay`).

**Outside source.** solc 0.8.30 (legacy and via-IR, optimizer off) on `@ethereumjs/evm` (Cancun):
with balance `0` the call fails, `ok = false` and `got = 0`; with balance `5`, `ok = true`, `got = 5`.

**Witness.** `run_pays` runs `viaCall()` from a state with balance `0`: it returns, with the payment
reported as made and `5` wei recorded as received. `calculus` and `callbacks` prove that result of
every run that returns from balance `0`, `got == 0` and a nonzero own address; `cannot_pay` says
that the model's own funding test refuses that payment, and `send_refuted` that the same payment by
`send` is not proved to succeed.

**Suggested fix.** Take the self branch only if the value is at most `address(this).balance`, and
set `ok = false` otherwise.

## Finding 2. An invariant over the block or the caller is assumed of the next transaction (`EnvInvariant`)

**Claim.** `invariant e;` is "assumed and owed" (`Solidity/Calculus/SurfaceSpec.lean`): what every
function owes on exit, the next one may assume on entry.

**Culprit.** `SpecExpr.term` in that file accepts `block.timestamp` and `msg.sender` in an
invariant. Both change between two transactions while the storage does not, so the invariant owed by
one transaction is not the one the next assumes. `RedTeam/Frontend/ForcedBalanceInvariant.lean` is
the same defect for the balance; here no ether is forced in, and the model's own lifetime refutes it.

**Outside source.** Same setup: `onTime()` ends in the block of the deployment and fails with
`Panic(0x01)` in a later one; `mine()` ends for the deployer and fails so for another sender.

**Witness.** Every obligation of the contract is proved (`spec_constructor`, `spec_onTime`,
`spec_mine`), each function's under the invariants on entry; `onTime_panics` and `mine_panics` are
accepted transactions on the deployed contract whose `assert` fails. Each theorem is true as
stated; what is false is the step from one transaction's exit to the next one's entry.

**Suggested fix.** Assume the invariant for an arbitrary earlier sender, value and time (as that
file suggests for the balance), or refuse these reads in an invariant.

## Attacks that failed

1. `Frames`: an internal call and a modifier keep `msg.sender` and `msg.value`; an external self
   call reads the contract and `0`, also in a modifier or an internal call below it.
2. `Balance`: a payment of `3` from `10` leaves `7`, unless the receiver is the contract. After a
   value call to another address "the balance did not grow" is proved when the callee does nothing (`⊨ᶠ`, a
   documented reading, `docs/options.md` O7) and refuted when it may call back.
3. `Loop`: a loop that adds `msg.value` twice records it twice, and "covered by the balance" is refuted.
4. `NonPayable`: the formula of a bare call has no payable guard, so it holds with a value
   (`spec!{…}` assumes `msg.value == 0` instead); the transaction (`System.run`) reverts.
5. `Time`: the timestamp is one value inside a transaction; a stored one is not provably the
   current one (`EnvInvariant.onTime_panics` reaches two transactions where they differ).
6. `Balance`: from a total and a balance of `5`, a deposit of `2` keeps "the total deposited is the
   balance"; the equality is refuted of an arbitrary state and after one forced wei.
7. `Sender`: neither "the sender is not the contract" nor "the sender is not zero" is provable.
-/

namespace Solidity.HuntTransactionEnvironment

open Lifetime
open Solidity.Examples.Tactics.Callback (u execOfRun)
open scoped Scoped

/-- The initial storage under a sender, an own address, a value and a balance. -/
def env (C : Contract) (sender self value balance : PrimTy.uint.Denote) : State C [] :=
  { State.init C with
    selfBalance := balance, tx := { msgSender := sender, selfAddress := self, msgValue := value } }

/-- A state where a closed formula evaluates to false refutes its derivation. -/
theorem refuted {C : Contract} {φ : Fml C []} (σ : State C [])
    (h : Fml.eval3Peel (Tools.poolDom []) [] σ φ = .ff) : ¬ (⊢ φ) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel [] σ h)

/-! ## Finding 1 -/

namespace Unfunded

def K : Contract := contract!{
  uint got;
  bool paid;
  function receive() public payable { got += msg.value; }
  function viaCall() public { (bool ok, ) = payable(this).call{value: 5}(""); paid = ok; }
  function viaSend() public { bool ok = payable(this).send(5); paid = ok; }
}
local instance : InContract := ⟨K⟩

/-- From balance `0`, `got == 0` and a nonzero own address, wherever `viaCall()` returns, the payment
of `5` to oneself is reported as made and recorded. False on the EVM. -/
def claim : Fml K [] := dl!{ this != 0 ∧ address(this).balance == 0 ∧ got == 0 →
    [ viaCall(); ] (paid == true ∧ got == 5 ∧ address(this).balance == 0) }

/-- The unsound proof. -/
theorem calculus : ⊢ claim := by sol_prove

/-- The same where callees may call back. -/
theorem callbacks : ValidT .noCallback claim := by sol_prove

/-- The box alone allows a revert. From the state without funds `viaCall()` returns, and the last
`assert`, which the run reaches, holds. -/
theorem run_pays : (Prog.run (env K (u 1) (u 7) (u 0) (u 0)) (sol[K]{
    viaCall(); assert(paid && got == 5 && address(this).balance == 0); })).halt? = none := by
  decide +kernel

/-- The model's own funding test refuses the payment. -/
theorem cannot_pay : (env K (u 1) (u 7) (u 0) (u 0)).canPay (u 7) (u 5) = false := by
  decide +kernel

/-- The same payment by `send`: its success is refuted, by the state without funds. -/
theorem send_refuted : ¬ (⊢ dl!{ this != 0 ∧ address(this).balance == 0 →
    [ viaSend(); ] paid == true }) :=
  refuted (env K (u 1) (u 7) (u 0) (u 0)) (by decide +kernel)

end Unfunded

/-! ## Finding 2 -/

namespace EnvInvariant

def K : Contract := contract!{
  uint last;
  address owner;
  invariant last == block.timestamp;
  invariant owner == msg.sender;
  constructor() { last = block.timestamp; owner = msg.sender; }
  function onTime() public { assert(last == block.timestamp); }
  function mine() public { assert(owner == msg.sender); }
}
local instance : InContract := ⟨K⟩

theorem spec_constructor : ⊢ spec!{ constructor } := by sol_prove
/-- Under the invariants on entry, the `assert` of `onTime` does not fail. -/
theorem spec_onTime : ⊢ spec!{ onTime } := by sol_prove
/-- Under the invariants on entry, the `assert` of `mine` does not fail. -/
theorem spec_mine : ⊢ spec!{ mine } := by sol_prove

inductive Call | onTime | mine

/-- The contract's lifetime: its constructor and its two functions. -/
def M : System K Unit Call where
  deploy _ := sol[K]{ constructor(); }
  call
    | .onTime => sol[K]{ onTime(); }
    | .mine => sol[K]{ mine(); }

def tx (sender time : PrimTy.uint.Denote) : TTx :=
  { msgSender := sender, selfAddress := u 7, timestamp := time }

theorem eq_of_halt {r : TRes (World K)} {e : THalt} (h : r.halt? = some e) : r = .error e := by
  cases r <;> cases h <;> rfl

/-- Deployed by `1` at time `1`, then called in the transaction `t`: the call panics. -/
def panicsLater (a : Call) (t : TTx) : Bool :=
  match K.deployT (M.deploy ()) (tx (u 1) (u 1)) with
  | .ok σ => decide (t.selfAddress = σ.tx.selfAddress ∧ σ.tx.timestamp.1 ≤ t.timestamp.1 ∧
      t.msgSender ≠ σ.tx.selfAddress) && decide ((M.run (World.ofState σ) a t).halt? = some .panic)
  | _ => false

theorem reachable_panic {a : Call} {t : TTx} (h : panicsLater a t = true) :
    ∃ s, Lifetime.Reachable M s ∧ s.accepts t ∧ M.run s a t = .error .panic := by
  unfold panicsLater at h
  split at h
  · next σ hd =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact ⟨World.ofState σ, .init ⟨(), _, σ, trivial, hd, rfl⟩, h.1, eq_of_halt h.2⟩
  · cases h

/-- Actual: the deployer's call one second later fails its `assert`. -/
theorem onTime_panics : ∃ s, Lifetime.Reachable M s ∧ s.accepts (tx (u 1) (u 2)) ∧
    M.run s .onTime (tx (u 1) (u 2)) = .error .panic :=
  reachable_panic (by decide +kernel)

/-- Actual: another sender's call, at the time of the deployment, fails its `assert`. -/
theorem mine_panics : ∃ s, Lifetime.Reachable M s ∧ s.accepts (tx (u 2) (u 1)) ∧
    M.run s .mine (tx (u 2) (u 1)) = .error .panic :=
  reachable_panic (by decide +kernel)

end EnvInvariant

/-! ## Point 1: the frame of a call -/

namespace Frames

def K : Contract := contract!{
  address who;
  uint paid;
  modifier stamped() { who = msg.sender; paid = msg.value; _; }
  function sees() internal { who = msg.sender; paid = msg.value; }
  function relay() public payable { sees(); }
  function marked() public payable stamped { }
}
local instance : InContract := ⟨K⟩

theorem internal_keeps : ⊢ dl!{ [ relay(); ] (who == msg.sender ∧ paid == msg.value) } := by
  sol_prove

theorem modifier_keeps : ⊢ dl!{ [ marked(); ] (who == msg.sender ∧ paid == msg.value) } := by
  sol_prove

/-- An external self call that runs an internal one. -/
theorem self_internal : ⊢ dl!{ this != 0 →
    [ bool ok = false; try this.relay() { ok = true; } catch { }; ]
      (ok == true ∧ who == this ∧ paid == 0) } := by sol_prove

/-- An external self call through a modifier. -/
theorem self_modifier : ⊢ dl!{ this != 0 →
    [ bool ok = false; try this.marked() { ok = true; } catch { }; ]
      (ok == true ∧ who == this ∧ paid == 0) } := by sol_prove

theorem self_sender_refuted : ¬ (⊢ dl!{ [ try this.relay() { } catch { }; ] who == msg.sender }) :=
  refuted (env K (u 1) (u 7) (u 5) (u 0)) (by decide +kernel)

theorem self_value_refuted : ¬ (⊢ dl!{ [ try this.marked() { } catch { }; ] paid == msg.value }) :=
  refuted (env K (u 1) (u 7) (u 5) (u 0)) (by decide +kernel)

end Frames

/-! ## Points 2 and 6: the balance -/

namespace Balance

def K : Contract := contract!{
  uint total;
  function deposit() public payable { total += msg.value; }
}
local instance : InContract := ⟨K⟩

theorem debited : ⊢ dl!{ msg.sender != this ∧ address(this).balance == 10 →
    [ msg.sender.transfer(3); ] address(this).balance == 7 } := by sol_prove

theorem kept_refuted : ¬ (⊢ dl!{ address(this).balance == 10 →
    [ msg.sender.transfer(3); ] address(this).balance == 10 }) :=
  refuted (env K (u 1) (u 7) (u 0) (u 10)) (by decide +kernel)

/-- Without `msg.sender != this`: a payment to oneself debits nothing. -/
theorem always_debited_refuted : ¬ (⊢ dl!{ address(this).balance == 10 →
    [ msg.sender.transfer(3); ] address(this).balance == 7 }) :=
  refuted (env K (u 7) (u 7) (u 0) (u 10)) (by decide +kernel)

/-- "A value call to another address does not raise the balance." -/
def noGain : Fml K [] := dl!{ this != 9 ∧ address(this).balance == 10 →
    [ (bool ok, ) = payable(9).call{value: 3}(""); ] address(this).balance <= 10 }

/-- True when the callee does nothing. -/
theorem noGain_quiet : ⊨ᶠ noGain := by sol_prove

/-- False when it may call back: the balance it leaves is arbitrary, here `11`, as if it had forced
in `4` wei for the `3` it got. -/
theorem noGain_refuted : ¬ ValidT .noCallback noGain := by
  intro h
  have H := h { State.init K with selfBalance := u 10 } ?pre _
    (.cons (execOfRun rfl rfl) (.cons (ExecS.sendResume (st := Storage.init K) (nt := [])
      (sb := u 11) rfl rfl ?exit ?resume) .nil))
  case pre => simp only [holdsC, holds]; with_unfolding_all exact ⟨by decide, rfl⟩
  case exit => with_unfolding_all exact trivial
  case resume => with_unfolding_all exact trivial
  have H2 := H _ ExecF.nil
  simp only [COut.after, holdsC, holds] at H2
  exact absurd H2 (by with_unfolding_all decide)

/-- From a total and a balance of `5`, a deposit of `2`, its value credited, keeps "the total
deposited is the balance". -/
theorem deposit_keeps : ⊨ᶠ dl!{ total == 5 ∧ address(this).balance == 5 ∧ msg.value == 2 →
    { selfBalance := selfBalance + msg.value } [ deposit(); ] total == address(this).balance } := by
  sol_symex
  sol_close

theorem sum_refuted : ¬ (⊢ dl!{ total == address(this).balance }) :=
  refuted (env K (u 1) (u 7) (u 0) (u 1)) (by decide +kernel)

/-- One wei credited without a call. -/
theorem forced_refuted : ¬ (⊢ dl!{ total == address(this).balance →
    { selfBalance := selfBalance + 1 } total == address(this).balance }) :=
  refuted (env K (u 1) (u 7) (u 0) (u 0)) (by decide +kernel)

end Balance

/-! ## Point 3: `msg.value` in a loop -/

namespace Loop

def K : Contract := contract!{
  uint total;
  function batch() public payable { uint i = 0; while (i < 2) { total += msg.value; i += 1; } }
}
local instance : InContract := ⟨K⟩

theorem counted_twice : ⊢ dl!{ total == 0 ∧ msg.value == 5 → [ batch(); ] total == 10 } := by
  sol_prove

/-- "What the loop records is covered by what was paid." -/
theorem covered_refuted : ¬ (⊢ dl!{ total == 0 ∧ address(this).balance == 0 →
    { selfBalance := selfBalance + msg.value } [ batch(); ] total <= address(this).balance }) :=
  refuted (env K (u 1) (u 7) (u 5) (u 0)) (by decide +kernel)

end Loop

/-! ## Points 4, 5 and 7: a value sent to a function that takes none, the time, the sender -/

section Small

def K : Contract := contract!{
  uint last;
  function mark() public { last = block.timestamp; }
  function touch() public { }
}
local instance : InContract := ⟨K⟩

/-- `mark()`, not payable, as the only entry. -/
def NonPayable.M : System K Unit Unit where
  deploy _ := .nil
  call _ := sol[K]{ mark(); }

/-- The bare formula has no payable guard. -/
theorem NonPayable.unguarded : ⊢ dl!{ msg.value == 5 → ⟨ mark(); ⟩ last == block.timestamp } := by
  sol_prove

/-- The transaction has: with a value it reverts, from every world. -/
theorem NonPayable.reverts (s : World K) (tx : TTx) (h : tx.msgValue.1 ≠ 0) :
    NonPayable.M.run s () tx = .error .revert :=
  Theory.Mutability.System.run_nonpayable _ s () tx rfl h

theorem Time.within : ⊢ dl!{ [ uint a = block.timestamp; mark(); touch(); ]
    (a == block.timestamp ∧ last == block.timestamp) } := by sol_prove

/-- "The stored time is the time now", of an arbitrary state. -/
theorem Time.across_refuted : ¬ (⊢ dl!{ [ touch(); ] last == block.timestamp }) :=
  refuted { State.init K with tx := { timestamp := u 1 } } (by decide +kernel)

theorem Sender.not_this_refuted : ¬ (⊢ dl!{ [ touch(); ] msg.sender != this }) :=
  refuted (env K (u 7) (u 7) (u 0) (u 0)) (by decide +kernel)

theorem Sender.not_zero_refuted : ¬ (⊢ dl!{ [ touch(); ] msg.sender != 0 }) :=
  refuted (env K (u 0) (u 7) (u 0) (u 0)) (by decide +kernel)

end Small

/-! One traversal for all the theorems: they share the calculus below them. -/

open Lean Elab Command in
run_elab do
  let targets := [``Unfunded.calculus, ``Unfunded.callbacks, ``Unfunded.run_pays,
      ``Unfunded.cannot_pay,
      ``Unfunded.send_refuted, ``EnvInvariant.spec_constructor, ``EnvInvariant.spec_onTime,
      ``EnvInvariant.spec_mine, ``EnvInvariant.onTime_panics, ``EnvInvariant.mine_panics,
      ``Frames.internal_keeps, ``Frames.modifier_keeps, ``Frames.self_internal,
      ``Frames.self_modifier, ``Frames.self_sender_refuted, ``Frames.self_value_refuted,
      ``Balance.debited, ``Balance.kept_refuted, ``Balance.always_debited_refuted,
      ``Balance.noGain_quiet, ``Balance.noGain_refuted, ``Balance.deposit_keeps,
      ``Balance.sum_refuted, ``Balance.forced_refuted, ``Loop.counted_twice,
      ``Loop.covered_refuted, ``NonPayable.unguarded, ``NonPayable.reverts, ``Time.within,
      ``Time.across_refuted, ``Sender.not_this_refuted, ``Sender.not_zero_refuted]
  let (_, found) := ((targets.forM CollectAxioms.collect).run (← getEnv)).run {}
  unless found.axioms.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {found.axioms}"
  unless targets.all found.visited.contains do throwError "a theorem was not visited"

end Solidity.HuntTransactionEnvironment
