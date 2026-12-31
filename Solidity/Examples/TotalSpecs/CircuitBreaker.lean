import Solidity.Examples.Benchmark.Patterns.CircuitBreaker
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the circuit breaker

`TotalSpec` on the functions of `Benchmark/Patterns/CircuitBreaker.lean`, whose
modifiers differ: `isAdmin` reverts for any caller but the owner, while
`stopInEmergency` and `onlyInEmergency` skip the body and never revert.

The source's bodies of `deposit` and `withdraw` are empty ("some code"), so
`deposit_total` and `withdraw_total` say nothing about money: only that the
call returns and changes neither state variable.
-/

namespace Solidity.Examples.TotalSpecs.CircuitBreaker

open scoped Scoped
open Solidity.Examples.Benchmark.Patterns.CircuitBreaker
local instance : InContract := ⟨CircuitBreaker⟩

def toggleCall : Fml CircuitBreaker [] := dl!{ [ toggleContractActive(); ] true }
def depositCall : Fml CircuitBreaker [] := dl!{ [ deposit(); ] true }
def withdrawCall : Fml CircuitBreaker [] := dl!{ [ withdraw(); ] true }

/-- A body reverts where its first statement alone does.  `TotalSpec.ofValid'`
needs a body of `Prog.revOnly` statements, which a plain assignment is not. -/
theorem revert_of_head {C : Contract} {ps rs Γ Γ' Γ₁ Γ₂ : Ctx} {ret : CallRet Γ rs Γ'}
    {s : Stmt C (rs ++ ps) Γ₁} {P : Prog C Γ₁ Γ₂} {req : Fml C ps}
    (h : RevertSpec ret (.cons s .nil) req) : RevertSpec ret (.cons s P) req := by
  intro σ hσ
  obtain ⟨e, he, hr⟩ := h σ hσ
  refine ⟨e, ?_, hr⟩
  change TRun.seq s.runR _ _ = _ at he
  change TRun.seq s.runR _ _ = _
  unfold TRun.seq at he ⊢
  cases hs : s.runR (ret.enterT σ).st with
  | ok o => rw [hs] at he; exact nomatch he
  | error e' => rw [hs] at he; cases he; rfl

/-- `requires msg.sender == owner; ensures stopped == !\old(stopped);
assignable stopped;`, a revert otherwise, of `function toggleContractActive()
isAdmin { stopped = !stopped; }`, for a call in any context `Γ`. -/
theorem toggle_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 toggleCall)
      cdlIn![]{ msg.sender == owner }
      cdlIn![old, oldNet]{ find(storage, stopped) = !find(old, stopped) }
      cdlIn![old, oldNet]{ find(storage, owner) = find(old, owner) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_, revert_of_head
    (TotalSpec.ofValid' (args := Args.nil (Γ := Γ)) (ens := .tt) (frame := .tt) ?_ ?_).revert⟩
  · -- unfolded first: `sol_symex` on the folded obligation runs out of heartbeats
    simp only [Fml.allArgs, FunContract.obligation, CallRet.declsThen]
    sol_symex; sol_close
  all_goals (sol_symex; sol_close)

/-- `requires true; assignable \nothing;` of `function deposit()
stopInEmergency { }`: it returns from every state, stopped or not. -/
theorem deposit_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 depositCall) cdlIn![]{ true }
      cdlIn![old, oldNet]{ true }
      cdlIn![old, oldNet]{ find(storage, stopped) = find(old, stopped) ∧
        find(storage, owner) = find(old, owner) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-- `requires true; assignable \nothing;` of `function withdraw()
onlyInEmergency { }`: it returns from every state, stopped or not. -/
theorem withdraw_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 withdrawCall) cdlIn![]{ true }
      cdlIn![old, oldNet]{ true }
      cdlIn![old, oldNet]{ find(storage, stopped) = find(old, stopped) ∧
        find(storage, owner) = find(old, owner) } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-- `msg.sender == owner → ⟨ toggleContractActive(); toggleContractActive(); ⟩
stopped == \old(stopped)`: both calls return, each by `toggle_total`; the
second one's `requires` is owed to the first one's frame. -/
theorem toggleTwice : ⊨ᶠ dl!{ msg.sender == owner → { before := storage }
    ⟨ toggleContractActive(); toggleContractActive(); ⟩
      find(storage, stopped) = find(before, stopped) } := by
  total_contract .nonpayable toggle_total
  · sol_symex; sol_close
  · -- past the first call's empty frame, to the second call
    sol_step
    sol_step
    total_contract .nonpayable toggle_total
    all_goals (sol_symex; sol_close)

/-- `msg.sender != owner → [ toggleContractActive(); ] false`: no run of the
source's call by another caller ends. -/
theorem toggle_other : ⊨ᶠ dl!{ msg.sender != owner → [ toggleContractActive(); ] false } := by
  sol_symex; sol_close

/-- The same of the interpreter, from `toggle_total`: where the caller is not
the owner, the call returns no state, from any caller's frame `Γ`. -/
theorem toggle_other_run {Γ : Ctx} (σ : State CircuitBreaker Γ)
    (h : ¬ holds (σ.withEnv (Δ := []) ()) cdlIn![]{ msg.sender == owner }) (o) :
    Stmt.run σ (.call "toggleContractActive" .nil .none (call_part% 2 toggleCall)) ≠ .ok o := by
  obtain ⟨e, he, _⟩ := toggle_total.revert.call_reverts "toggleContractActive" (args := .nil) rfl h
  rw [he]; exact nofun

/-- The initial storage, where `owner` is `0`, called by address `1`. -/
def stranger : State CircuitBreaker [] :=
  { State.init CircuitBreaker with tx := { msgSender := ⟨1, by decide⟩ } }

theorem stranger_not_owner : ¬ holds stranger cdlIn![]{ msg.sender == owner } := by
  show ¬ (Tm.denote stranger _ = Tm.denote stranger _)
  decide

/-- Control: with `requires true` the toggle's specification is false, since
the call reverts from `stranger`. -/
theorem toggle_not_total_true :
    ¬ TotalSpec (call_part% 1 toggleCall) (call_part% 2 toggleCall) cdlIn![]{ true }
      cdlIn![old, oldNet]{ find(storage, stopped) = !find(old, stopped) }
      cdlIn![old, oldNet]{ find(storage, owner) = find(old, owner) } :=
  TotalSpec.not_of_reverts stranger trivial (toggle_total.revert stranger stranger_not_owner)

/-- info: 'Solidity.Examples.TotalSpecs.CircuitBreaker.toggle_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toggle_total

/-- info: 'Solidity.Examples.TotalSpecs.CircuitBreaker.deposit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deposit_total

/-- info: 'Solidity.Examples.TotalSpecs.CircuitBreaker.withdraw_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms withdraw_total

/-- info: 'Solidity.Examples.TotalSpecs.CircuitBreaker.toggleTwice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toggleTwice

/-- info: 'Solidity.Examples.TotalSpecs.CircuitBreaker.toggle_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toggle_other

/-- info: 'Solidity.Examples.TotalSpecs.CircuitBreaker.toggle_other_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toggle_other_run

/-- info: 'Solidity.Examples.TotalSpecs.CircuitBreaker.toggle_not_total_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toggle_not_total_true

end Solidity.Examples.TotalSpecs.CircuitBreaker
