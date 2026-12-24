import Solidity.Calculus.ExactRun
import Solidity.Examples.Benchmark.Patterns.CommitReveal
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-! Total specifications of the commit phase of commit-reveal: a struct in a mapping,
`commits[msg.sender]`, behind the modifier `gameActive`. `commit_total` and
`getMySolution_total` specify the two functions; `commitThenGet` uses both at the diamond;
`secondCommit` and `secondCommit_no_run` rule out two commits in a row, by one caller at one
nonzero block time;
`zeroTime_secondCommit` is the control at block time `0`. `revealSolution` is not specified here. -/

namespace Solidity.Examples.TotalSpecs.CommitReveal

open scoped Scoped
open Solidity.Examples.Benchmark.Patterns.CommitReveal
open Solidity.Examples.TotalSpecs.Support

local instance : InContract := ⟨SecuredFindThisHash⟩

/-! ## The exceptional half past storage statements

`Prog.revOnly` (`TotalSpec.ofValid'`) admits neither a storage alias nor a storage
assignment; both bodies here have one. -/

section RevertOnly

variable {C : Contract} {Γ Δ rs Γ' ps Γf Γ₁ : Ctx}

/-- `T storage x = p;` halts only by a revert. -/
theorem declStorage_revertOnly {R : RefTy} (x : Var) (p : SPath C Γ (.ref R)) (σ : State C Γ) :
    (Stmt.run σ (.declStorage R x (some (.path p)))).RevertOnly :=
  ((SPath.resolveT_revertOnly σ p).bind fun _ => TRes.RevertOnly.ok _).bind
    fun _ => TRes.RevertOnly.ok _

/-- `l = r;` into storage halts only by a revert. -/
theorem assign_revertOnly {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) (σ : State C Γ) :
    (Stmt.run σ (.assign l r)).RevertOnly :=
  (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

/-- A sequence of two parts that halt only by a revert. -/
theorem cons_revertOnly {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ'} (hs : ∀ σ, (s.run σ).RevertOnly)
    (hP : ∀ σ, (Prog.run σ P).RevertOnly) (σ : State C Γ) :
    (Prog.run σ (.cons s P)).RevertOnly := by
  cases h : s.run σ with
  | ok o => rw [Prog.run_cons_ok h]; exact (hP o.st).map' _
  | error e =>
    rw [Taclets.LoopRun.run_cons_error h]
    exact fun _ he => by cases he; exact hs σ e h

/-- `TotalSpec.ofValid'` for a body shown to halt only by a revert. -/
theorem ofValid_revertOnly {args : Args C Δ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hb : ∀ σ, (Prog.run σ body).RevertOnly)
    (hn : Fml.Valid (Fml.allArgs args
      (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box))) :
    TotalSpec ret body req ens frame := by
  refine ⟨FunContract.ofValid (holds_allArgs args hn), fun σ hq => ?_⟩
  have h := FunContract.ofValid (holds_allArgs args hr) σ hq
  have hb := hb (ret.enterT σ).st
  revert h hb
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
  | error e => exact fun _ hb => ⟨e, rfl, .inl (hb e rfl)⟩

end RevertOnly

/-! ## The two specifications -/

def commitCall : Fml SecuredFindThisHash [] := dl!{ [ commitSolution(h); ] true }

def getCall : Fml SecuredFindThisHash [] :=
  dl!{ ∀ uint h; ∀ uint a; ∀ uint t; ∀ bool r; [ (a, t, r) = getMySolution(); ] true }

/-- The body of `commitSolution` halts only by a revert. -/
theorem commitBody_revertOnly (σ) : (Prog.run σ (call_part% 2 commitCall)).RevertOnly :=
  cons_revertOnly (Stmt.run_revertOnly _ rfl) (cons_revertOnly (declStorage_revertOnly _ _)
    (cons_revertOnly (Stmt.run_revertOnly _ rfl) (cons_revertOnly (assign_revertOnly _ _)
      (cons_revertOnly (assign_revertOnly _ _) (cons_revertOnly (assign_revertOnly _ _)
        (Prog.run_revertOnly .nil rfl)))))) σ

/-- `requires !ended && commits[msg.sender].commitTime == 0; ensures` the caller's
`solutionHash == _solutionHash`, `commitTime == block.timestamp` and `!revealed`; every
other caller's commit, `hash`, `winner`, `reward` and `ended` are kept. A revert otherwise. -/
theorem commit_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 commitCall)
      cdlIn![uint se1]{ ended == false ∧ commits[msg.sender].commitTime == 0 }
      cdlIn![uint se1, old, oldNet]{
        find(storage, commits[msg.sender].solutionHash) = se1 ∧
          find(storage, commits[msg.sender].commitTime) = block.timestamp ∧
          find(storage, commits[msg.sender].revealed) = false }
      cdlIn![uint se1, old, oldNet]{
        (∀ uint k; (k != msg.sender →
          find(storage, commits[k].solutionHash) = find(old, commits[k].solutionHash) ∧
          find(storage, commits[k].commitTime) = find(old, commits[k].commitTime) ∧
          find(storage, commits[k].revealed) = find(old, commits[k].revealed))) ∧
        find(storage, hash) = find(old, hash) ∧ find(storage, winner) = find(old, winner) ∧
        find(storage, reward) = find(old, reward) ∧ find(storage, ended) = find(old, ended) } := by
  refine ofValid_revertOnly (args := call_part% 0 commitCall) commitBody_revertOnly ?_ ?_ <;>
    simp only [FunContract.obligation, CallRet.declsThen]
  -- unfolded first: over a free `Γ`, `sol_symex` runs out of heartbeats on the obligation
  all_goals (sol_symex; sol_close)

/-- `requires !ended && commits[msg.sender].commitTime != 0;` the three unnamed returns, the
slots `h`, `t` and `r`, are the caller's `solutionHash`, `commitTime` and `revealed`; every
state variable and every commit is kept (`getMySolution_storage`: the storage itself).
A revert otherwise. The call is `getCall`'s, to the caller's locals `a`, `t` and `r`. -/
theorem getMySolution_total :
    TotalSpec (call_part% 1 getCall) (call_part% 2 getCall)
      cdlIn![]{ ended == false ∧ commits[msg.sender].commitTime != 0 }
      cdlIn![old, oldNet, uint h, uint t, bool r]{
        h = find(old, commits[msg.sender].solutionHash) ∧
          t = find(old, commits[msg.sender].commitTime) ∧
          r = find(old, commits[msg.sender].revealed) }
      cdlIn![old, oldNet, uint h, uint t, bool r]{
        (∀ uint k; (find(storage, commits[k].solutionHash) = find(old, commits[k].solutionHash) ∧
          find(storage, commits[k].commitTime) = find(old, commits[k].commitTime) ∧
          find(storage, commits[k].revealed) = find(old, commits[k].revealed))) ∧
        find(storage, hash) = find(old, hash) ∧ find(storage, winner) = find(old, winner) ∧
        find(storage, reward) = find(old, reward) ∧ find(storage, ended) = find(old, ended) } := by
  refine ofValid_revertOnly (args := call_part% 0 getCall) ?_ ?_ ?_
  · exact cons_revertOnly (Stmt.run_revertOnly _ rfl) <|
      cons_revertOnly (declStorage_revertOnly _ _) (Prog.run_revertOnly _ rfl)
  all_goals (sol_symex; sol_close)

/-- A returning body of `getMySolution()` leaves the storage it was entered with. -/
theorem getMySolution_storage (σ : State SecuredFindThisHash [])
    {o : Out SecuredFindThisHash ((call_part% 1 getCall).enterT σ).st.H _}
    (h : Prog.run ((call_part% 1 getCall).enterT σ).st (call_part% 2 getCall) = .ok o) :
    o.st.storage = σ.storage :=
  ((Prog.run_frame (μ := .view) _ rfl 0 h).1.keeps nofun).1

/-! ## A commit, then `getMySolution` -/

/-- A statement, then the rest from where its postcondition holds. -/
theorem holds_cons {C : Contract} {Γ Δ Γ₁ : Ctx} {σ : State C Γ} {m : Modality} {s : Stmt C Γ Δ}
    {ω : Prog C Δ Γ₁} {φ : Fml C Γ₁} {ψ : Fml C Δ} (h : holds σ (.modal m (.cons s .nil) .nil ψ))
    (h' : ∀ τ, holds τ ψ → holds τ (.modal m ω .nil φ)) : holds σ (.modal m (.cons s ω) .nil φ) :=
  (holds_modal_cons_iff ..).2 (Modality.afterRunTR_imp ((holds_modal_cons_iff ..).1 h)
    fun τ hτ => h' τ hτ.1)

/-- `⟨ commitSolution(h); ⟩`: the caller's commit is `(h, block.timestamp, false)`. -/
theorem commitReturns : ⊨ᶠ dl!{ ∀ uint h; ∀ uint a; ∀ uint t; ∀ bool r;
    (ended == false ∧ commits[msg.sender].commitTime == 0 ∧ block.timestamp != 0 →
      ⟨ commitSolution(h); ⟩ (ended == false ∧ commits[msg.sender].solutionHash == h ∧
        commits[msg.sender].commitTime == block.timestamp ∧
        commits[msg.sender].revealed == false ∧ block.timestamp != 0)) } := by
  total_contract .nonpayable commit_total
  all_goals (sol_symex; sol_close)

/-- `⟨ (a, t, r) = getMySolution(); ⟩`, where the caller's commit is
`(h, block.timestamp, false)`. -/
theorem getReturns : ⊨ᶠ dl!{ ∀ uint h; ∀ uint a; ∀ uint t; ∀ bool r;
    (ended == false ∧ commits[msg.sender].solutionHash == h ∧
        commits[msg.sender].commitTime == block.timestamp ∧
        commits[msg.sender].revealed == false ∧ block.timestamp != 0 →
      ⟨ (a, t, r) = getMySolution(); ⟩ (a == h ∧ t == block.timestamp ∧ r == false)) } := by
  total_contract .view getMySolution_total
  all_goals (sol_symex; sol_close)

/-- `⟨ commitSolution(h); (a, t, r) = getMySolution(); ⟩ (a, t, r) == (h, block.timestamp, false)`
at a nonzero block time, where the game is active and the caller has no commit. -/
theorem commitThenGet : ⊨ᶠ dl!{ ∀ uint h; ∀ uint a; ∀ uint t; ∀ bool r;
    (ended == false ∧ commits[msg.sender].commitTime == 0 ∧ block.timestamp != 0 →
      ⟨ commitSolution(h); (a, t, r) = getMySolution(); ⟩
        (a == h ∧ t == block.timestamp ∧ r == false)) } :=
  fun σ h a t r hq => holds_cons (commitReturns σ h a t r hq) fun τ hτ =>
    getReturns (τ.withEnv ()) τ.env.2.2.2.1 τ.env.2.2.1 τ.env.2.1 τ.env.1 hτ

/-! ## A second commit -/

/-- `block.timestamp != 0 → [ commitSolution(h); ]` the caller cannot commit. -/
theorem commitStamps : ⊨ᶠ dl!{ ∀ uint h; ∀ uint g; (block.timestamp != 0 →
    [ commitSolution(h); ] ¬ (ended == false ∧ commits[msg.sender].commitTime == 0)) } := by
  total_contract .nonpayable commit_total
  all_goals (sol_symex; sol_close)

/-- `block.timestamp != 0 → [ commitSolution(h); commitSolution(g); ] false`: by the
exceptional half of `commit_total`, the second commit reverts. -/
theorem secondCommit : ⊨ᶠ dl!{ ∀ uint h; ∀ uint g; (block.timestamp != 0 →
    [ commitSolution(h); commitSolution(g); ] false) } :=
  fun σ h g ht => holds_cons (commitStamps σ h g ht) fun τ hτ => by
    refine (holds_modal_cons_iff ..).2 ?_
    obtain ⟨e, he, hr⟩ := commit_total.revert.call_reverts "commitSolution"
      (args := .snoc .nil .uint (.fresh "se" 1) (.simple (.local .here))) (σ := τ) rfl hτ
    rw [show Stmt.runSt τ _ = .error e from congrArg (Except.map _) he]
    exact Modality.afterRunTR_box_of_revert hr

/-- `commitSolution(x);` for the local `x` at `i`. -/
def commitOf {Γ : Ctx} (i : Idx Γ (.val .uint)) : Stmt SecuredFindThisHash Γ Γ :=
  .call "commitSolution" (.snoc .nil .uint (.fresh "se" 1) (.simple (.local i))) .none
    (call_part% 2 commitCall)

/-- `commitSolution(h); commitSolution(g);` in the context `[g, h]`. -/
def twoCommits : Prog SecuredFindThisHash [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .cons (commitOf (.there .here)) (.cons (commitOf .here) .nil)

/-- `commitSolution(h); commitSolution(g);` has no successful run at a nonzero block time,
from any typed state and for any two hashes. -/
theorem secondCommit_no_run (σ : State SecuredFindThisHash []) (h g : PrimTy.uint.Denote)
    (ht : holds σ dl!{ block.timestamp != 0 }) (o) :
    Prog.run ((σ.push (t := .val .uint) h).push (t := .val .uint) g) twoCommits ≠ .ok o := by
  intro hr
  have hb := (holds_modal_iff _ twoCommits .nil .ff).1 (secondCommit σ h g ht)
  rw [Prog.runSt, hr] at hb
  exact hb.1 trivial

/-- **Control**: from a typed state at block time `0`, `commitSolution(1); commitSolution(2);`
by the same caller succeeds, so the nonzero time in `secondCommit_no_run` is needed. The
contract reads `commitTime == 0` as "no commit yet", and a commit stamped `0` still reads so:
the second one passes `require(commit.commitTime == 0)`. The state is `State.init`, every state
variable at its default (neither the constructor nor the initializer of `hash` has run) and the
transaction's fields `0`. -/
theorem zeroTime_secondCommit :
    holds (State.init SecuredFindThisHash) dl!{ block.timestamp == 0 } ∧
      ∃ o, Prog.run (((State.init SecuredFindThisHash).push (t := .val .uint)
        (PrimTy.ofLit .uint 1 rfl)).push (t := .val .uint) (PrimTy.ofLit .uint 2 rfl))
          twoCommits = .ok o := by
  refine ⟨rfl, ?_⟩
  have h : (Prog.run (((State.init SecuredFindThisHash).push (t := .val .uint)
    (PrimTy.ofLit .uint 1 rfl)).push (t := .val .uint) (PrimTy.ofLit .uint 2 rfl))
      twoCommits).halt? = none := by decide +kernel
  revert h
  cases Prog.run _ twoCommits with
  | ok o => exact fun _ => ⟨o, rfl⟩
  | error e => exact nofun

/-- info: 'Solidity.Examples.TotalSpecs.CommitReveal.commit_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms commit_total
/-- info: 'Solidity.Examples.TotalSpecs.CommitReveal.getMySolution_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getMySolution_total
/-- info: 'Solidity.Examples.TotalSpecs.CommitReveal.getMySolution_storage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getMySolution_storage
/-- info: 'Solidity.Examples.TotalSpecs.CommitReveal.commitThenGet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms commitThenGet
/-- info: 'Solidity.Examples.TotalSpecs.CommitReveal.secondCommit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms secondCommit
/-- info: 'Solidity.Examples.TotalSpecs.CommitReveal.secondCommit_no_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms secondCommit_no_run
/-- info: 'Solidity.Examples.TotalSpecs.CommitReveal.zeroTime_secondCommit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zeroTime_secondCommit

end Solidity.Examples.TotalSpecs.CommitReveal
