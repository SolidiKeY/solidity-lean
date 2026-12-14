import Solidity.Examples.Reentrancy.Position
import Solidity.Calculus.CallerModelValid
import Solidity.Tools.Counterexample

/-!
# Without a lock, a re-entrant `liquidate()` liquidates a healthy position

`NoLock`'s `take()` (`Examples/Reentrancy/Position.lean`) is
`healthy = false; payable(msg.sender).transfer(0); healthy = true;`.  The
claim `NoLock.takeF`, "a position healthy and not liquidated before `take()`,
and healthy after it, is not liquidated", is false with callbacks:

* **the counterexample tool** (`Tools/Counterexample.lean`) refutes it with
  the callback replaced by one re-entrant caller's choice, `liquidate()`
  inlined (`NoLock.replayF`): `#counterexample` prints the start state,
  `sol_refute` certifies `¬ ⊨ᶠ replayF`, and `replay_certified` is the
  kernel's evaluation at the printed state (`Fml.eval3Peel … = .ff`);
* **the replay**: from that same state, `take()` runs under the caller
  model whose callees may call back into the contract's entries
  (`nonReentrant NoLock.entries`, `Calculus/CallerModel.lean`): the trade
  makes the position unhealthy, the trader's callback calls `liquidate()`,
  which the absent lock lets through and which liquidates, and the trade
  closes healthy (`takeF_fails`);
* so the claim is not valid under that model (`takeF_not_nonReentrant`), nor
  under the any-caller model (`takeF_not_any`, `ValidM.weaken`: `any` allows
  every callee the entries' model does).
-/

namespace Solidity.Examples.Reentrancy.NoLock

open Semantics
open Position

/-- `NoLock`'s storage: `healthy`, `locked`, `liquidated`. -/
def posSt (h l q : Bool) : Storage NoLock :=
  .cons (.prim h) (.cons (.prim l) (.cons (.prim q) .nil))

/-- The counterexample's start state, as `#counterexample` prints it: healthy,
unlocked, not liquidated; the candidate's default transaction (`Tools.Cand`). -/
def witness : Tools.Cand NoLock := { st := posSt true false false, args := [] }

/-- The start state, typed. -/
def start : State NoLock [] := Tools.Cand.tstate NoLock witness

/-- **The tool's certificate**: at the start state, the claim with
`liquidate()` inlined evaluates to false (`Fml.eval3Peel`, the kernel
evaluating the typed run). -/
theorem replay_certified :
    Fml.eval3Peel (Tools.poolDom []) [] start NoLock.replayF = .ff := by
  decide

/-- `¬ ⊨ᶠ replayF` by the tool's search and certificate (`sol_refute`). -/
theorem replay_refuted : ¬ Fml.Valid NoLock.replayF := by
  sol_refute

/-! **The tool's counterexample**, printed: its start state is `witness`, and
the run with `liquidate()` inlined leaves the position healthy and liquidated. -/
/--
info: counterexample (certified):
  msg.sender = 1, msg.value = 0
  before: healthy = true; locked = false; liquidated = false
  after: healthy = true; locked = false; liquidated = true
-/
#guard_msgs in
#counterexample NoLock.replayF

/-- A statement that calls nobody back runs, under every model, as its typed run. -/
theorem execOfRun {C : Contract} {M : CallerModel C} {J : StateInv C} {Γ Γ' : Ctx}
    {σ : State C Γ} {s : Stmt C Γ Γ'} {o : Out C σ.H Γ'} (hf : s.forks = false)
    (h : s.run σ = .ok o) : ExecSM M J σ s (.ok o) := by
  have := ExecSM.det (M := M) (J := J) (σ := σ) (Stmt.forksIn_of_forks hf)
  rwa [h] at this

/-- **The replay with callbacks**: from `start`, `take()`'s callee calls back
into `liquidate()`, which the absent lock lets through; the position ends
healthy and liquidated. -/
theorem takeF_fails :
    ¬ holdsR (.nonReentrant NoLock.entries) Invariant.top.fml true start NoLock.takeF := by
  intro h
  have H := h ?pre _
    (.cons (execOfRun rfl rfl)
      (.cons (ExecSM.transferResume (st := posSt false false true) rfl rfl trivial trivial
          (.tail (.refl _) ⟨.liquidate, .inl rfl, {}, _, rfl, rfl, ExecP.of_run rfl, rfl⟩))
        (.cons (execOfRun rfl rfl) .nil)))
  have H2 := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H2
  exact absurd H2 (by with_unfolding_all decide)
  case pre => exact ⟨rfl, rfl⟩

/-- **Refuted when callees may call the contract's entries.** -/
theorem takeF_not_nonReentrant :
    ¬ ValidM (.nonReentrant NoLock.entries) (.withCallback .top) NoLock.takeF :=
  fun h => takeF_fails (h start)

/-- **Refuted under the any-caller model**: every callee the entries' model
allows, `any` allows (`ValidM.weaken`). -/
theorem takeF_not_any : ¬ ValidM .any (.withCallback .top) NoLock.takeF :=
  fun h => takeF_not_nonReentrant (ValidM.weaken (.any _) rfl h)

end Solidity.Examples.Reentrancy.NoLock
