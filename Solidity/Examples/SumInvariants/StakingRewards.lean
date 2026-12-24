import Solidity.Examples.SumInvariants.Vault
import Solidity.Examples.Benchmark.Defi.StakingRewards

/-!
# Staking rewards calculator: the port has no stakes; a ledger around it conserves them

`Benchmark/Defi/StakingRewards.lean` ports only the two reward equations. The stake and the
supply are *arguments* there: the port declares no state variable (`port_no_state`), so it has no
staked balances to sum (`port_no_mapping`) and no supply variable, and no function that changes
stakes (`port_functions`). The invariant therefore cannot be stated about the port itself. About it
this file proves that a committed call of either function leaves the whole storage as it was
(`port_rewardPerToken_frame`, `port_earned_frame`).

The invariant is stated about `Ledger`, a contract **written here, not ported**. It contains the
port's two functions unchanged (`ledger_equations`), declares storage for the balances, the supply
and the reward values they are given, and adds `updateReward`, `stake` and `withdraw` in the shape of
the original's stake accounting. It leaves out the original's token transfers, clock, owner, funding,
`getReward` and checks for a positive amount; elapsed time and rate are arguments, as in the port. The
original runs its bookkeeping inside `stake` and `withdraw` (a modifier); here `updateReward` is a
separate function.

* `pooled`: `sum(balanceOf) == totalSupply`. `Ledger` declares no constructor (`ledger_no_ctor`),
  so `initial_pooled` is the state after construction.
* `rewardPerToken_keeps`, `earned_keeps`, `updateReward_keeps`, `stake_keeps`, `withdraw_keeps`:
  every committed call keeps it. `ledger_functions` lists them, and last the control, which does not.
* `stake_le_total`: each stake is at most the total.
* `updateReward_untouched`: the reward bookkeeping changes no stake and not the total; the two
  equations write no storage at all (`rewardPerToken_frame`, `earned_frame`).
  `updateReward_writes` runs the bookkeeping where it does write.
* Control: `withdrawStakeOnly` lowers only the stake. `stakeOnly_gap` gives the sum it leaves, and
  `stakeOnly_breaks` a reached state with the invariant from which it commits to one without.

Nothing is said about reverted runs. `StakingPool.lean` treats the imported original (without
`notifyRewardAmount`); the write rules `elsewhere` and `elsewhereMap` and the tactic `calm` follow it.
-/

namespace Solidity.Examples.SumInvariants.StakingRewards
open Operations Accounting MappingSum
open Solidity.Examples.Benchmark.Defi.StakingRewards (StakingRewards)
attribute [local irreducible] bsum

/-! ## The port -/

/-- The port declares no state variable. -/
theorem port_no_state (n : Name) : StakingRewards.rootType n = none := rfl
/-- So it has no mapping whose entries could be summed. -/
theorem port_no_mapping : MapSlot StakingRewards → False :=
  fun m => nomatch (port_no_state m.name).symm.trans m.typed
/-- Its functions are the two reward equations, and it declares no constructor. -/
theorem port_functions : StakingRewards.funs.map (·.1) = ["rewardPerToken", "earned"] ∧
    StakingRewards.ctor = none := ⟨rfl, rfl⟩

/-! ## The ledger -/

/-- Written here, not a port: the port's two functions, storage, and three functions around them.
`withdrawStakeOnly` is the control: it forgets the total. -/
def Ledger : Contract := contract!{
  mapping(address => uint) balanceOf;
  uint totalSupply;
  uint rewardPerTokenStored;
  mapping(address => uint) userRewardPerTokenPaid;
  mapping(address => uint) rewards;
  ensures supply == 0 -> \result == stored;
  ensures supply != 0 -> \result == stored + elapsed * rate * 1000000000000000000 / supply;
  function rewardPerToken(uint supply, uint stored, uint elapsed, uint rate)
      public pure returns (uint) {
    if (supply == 0) { return stored; }
    return stored + elapsed * rate * 1000000000000000000 / supply;
  }
  ensures \result == balance * (accumulator - paid) / 1000000000000000000 + stored;
  function earned(uint balance, uint accumulator, uint paid, uint stored)
      public pure returns (uint) {
    return balance * (accumulator - paid) / 1000000000000000000 + stored;
  }
  function updateReward(address account, uint elapsed, uint rate) public {
    rewardPerTokenStored = rewardPerToken(totalSupply, rewardPerTokenStored, elapsed, rate);
    rewards[account] = earned(balanceOf[account], rewardPerTokenStored,
      userRewardPerTokenPaid[account], rewards[account]);
    userRewardPerTokenPaid[account] = rewardPerTokenStored;
  }
  function stake(uint amount) public {
    balanceOf[msg.sender] += amount;
    totalSupply += amount;
  }
  function withdraw(uint amount) public {
    balanceOf[msg.sender] -= amount;
    totalSupply -= amount;
  }
  function withdrawStakeOnly(uint amount) public {
    balanceOf[msg.sender] -= amount;
  }
}

/-- The ledger's reward equations are the port's declarations, specifications included. -/
theorem ledger_equations : Ledger.funs.take 2 = StakingRewards.funs := rfl
/-- The functions of the ledger; the last is the control. -/
theorem ledger_functions : Ledger.funs.map (·.1) =
    ["rewardPerToken", "earned", "updateReward", "stake", "withdraw", "withdrawStakeOnly"] := rfl
/-- It declares no constructor and no initializer: construction leaves the initial storage. -/
theorem ledger_no_ctor : Ledger.ctor = none ∧ Ledger.inits.length = 0 := ⟨rfl, rfl⟩

/-- `balanceOf`: the stakes. -/
abbrev stakes : MapSlot Ledger := ⟨"balanceOf", rfl⟩
/-- `totalSupply`: the total stake. -/
abbrev total : SRef Ledger (.prim .uint) := .ofRoot "totalSupply" rfl
/-- The invariant: the exact sum of `balanceOf` is `totalSupply`. -/
abbrev pooled : Storage Ledger → Prop := conserved rfl rfl

/-- It holds after construction. -/
theorem initial_pooled : pooled (Storage.init Ledger) := initial

/-! ## Reward bookkeeping -/

/-- `t` has the stakes and the total of `s`. -/
def Untouched (s t : Storage Ledger) : Prop :=
  (∀ k, readWord t (stakes.cell k) = readWord s (stakes.cell k)) ∧ readWord t total = readWord s total
/-- Such a step keeps the invariant. -/
theorem Untouched.keeps {s t : Storage Ledger} (h : Untouched s t) (hi : pooled s) : pooled t := by
  have e : stakes.sum t = stakes.sum s := by unfold MapSlot.sum; rw [funext h.1]
  exact (e.trans hi).trans h.2.symm

/-- A write below a third state variable. -/
theorem elsewhere {Γ : Ctx} {σ : State Ledger Γ} {R : State Ledger Γ → Prop} {s : Storage Ledger}
    {l : Loc Ledger Γ (.prim .uint)} {e : Src Ledger Γ (.prim .uint)} {p : SRef Ledger (.prim .uint)}
    (hl : l.resolveT σ = .ok p) (hm : p.root ≠ stakes.name) (hp : p.root ≠ total.root)
    (hi : Untouched s σ.storage) (h : ∀ t, Untouched s t → R (σ.withStorage t)) :
    After σ (TRun.assign l e) R := by
  intro o hr; obtain ⟨v, _, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  have ht := TRes.ofOpt_ok ht
  exact h t ⟨fun k => (Vault.read_off (q := stakes.cell k) hm ht).trans (hi.1 k),
    (Vault.read_off hp ht).trans hi.2⟩

/-- A write at an entry of a third mapping. -/
theorem elsewhereMap {Γ : Ctx} {σ : State Ledger Γ} {R : State Ledger Γ → Prop} {s : Storage Ledger}
    {name : Name} {hn : Ledger.rootType name = some MapTy} {k : Simple Ledger Γ .uint}
    {e : Src Ledger Γ (.prim .uint)} (hm : name ≠ "balanceOf") (hp : name ≠ "totalSupply")
    (hi : Untouched s σ.storage) (h : ∀ t, Untouched s t → R (σ.withStorage t)) :
    After σ (TRun.assign (.index .map (.loc (.root name hn)) (.simple k)) e) R :=
  elsewhere resolve hm hp hi h

/-- Steps that write no storage, or only state variables other than `balanceOf`, `totalSupply`.
`hi : I σ.storage` is the fact kept. -/
local macro "calm " I:term : tactic => `(tactic| (
  simp only [Stmt.runC, Prog.runC]
  repeat' first
    | with_reducible assumption
    | with_reducible apply MappingSum.seq
    | with_reducible apply MappingSum.done
    | (with_reducible apply MappingSum.decl; intro _)
    | (with_reducible apply MappingSum.localWrite; intro _)
    | with_reducible apply MappingSum.branch
    | (with_reducible refine invoke (I := $I) ?_ (fun _ _ => ?_) (fun _ _ => ?_))
    | (refine elsewhere rfl (by decide) (by decide) (by assumption) fun _ _ => ?_)
    | (refine elsewhereMap (by decide) (by decide) (by assumption) fun _ _ => ?_)
    | assumption))

/-- `updateReward` writes neither the stakes nor the total. -/
theorem updateReward_untouched {σ : State Ledger _} {o}
    (h : Prog.run σ sumCall[Ledger]{ updateReward } = .ok o) : Untouched σ.storage o.st.storage := by
  refine keeps (I := Untouched σ.storage) (fun τ hi => ?_) σ o ⟨fun _ => rfl, rfl⟩ h
  calm (Untouched σ.storage)

section
variable {C : Contract} {Γ Δ : Ctx} {P : Prog C Γ Δ}
/-- A program that keeps every storage predicate writes no storage. -/
theorem frame (h : ∀ I : Storage C → Prop, Keeps I P) {σ : State C Γ} {o}
    (hr : Prog.run σ P = .ok o) : o.st.storage = σ.storage := h (· = σ.storage) σ o rfl hr
end
/-- One of the two equations: it keeps any storage predicate. -/
local macro "equation" : tactic =>
  `(tactic| (intro I; apply keeps; intro σ hi; calm I))
/-- `rewardPerToken` of the ledger writes no storage. -/
theorem rewardPerToken_frame {σ : State Ledger _} {o} : Prog.run σ sumCall[Ledger]{ rewardPerToken } =
    .ok o → o.st.storage = σ.storage := frame (by equation)
/-- `earned` of the ledger writes no storage. -/
theorem earned_frame {σ : State Ledger _} {o} : Prog.run σ sumCall[Ledger]{ earned } =
    .ok o → o.st.storage = σ.storage := frame (by equation)
/-- `rewardPerToken` of the port writes no storage. -/
theorem port_rewardPerToken_frame {σ : State StakingRewards _} {o} :
    Prog.run σ sumCall[StakingRewards]{ rewardPerToken } = .ok o → o.st.storage = σ.storage :=
  frame (by equation)
/-- `earned` of the port writes no storage. -/
theorem port_earned_frame {σ : State StakingRewards _} {o} :
    Prog.run σ sumCall[StakingRewards]{ earned } = .ok o → o.st.storage = σ.storage :=
  frame (by equation)

/-! ## Every function but the control keeps the invariant -/

/-- `rewardPerToken`. -/
theorem rewardPerToken_keeps : Keeps pooled sumCall[Ledger]{ rewardPerToken } :=
  fun _ _ hi h => rewardPerToken_frame h ▸ hi
/-- `earned`. -/
theorem earned_keeps : Keeps pooled sumCall[Ledger]{ earned } := fun _ _ hi h => earned_frame h ▸ hi
/-- `updateReward`. -/
theorem updateReward_keeps : Keeps pooled sumCall[Ledger]{ updateReward } :=
  fun _ _ hi h => (updateReward_untouched h).keeps hi
/-- `stake`. -/
theorem stake_keeps : Keeps pooled sumCall[Ledger]{ stake } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; refine invoke hi (fun s hs => ?_) fun t ht => MappingSum.done ht
  apply seq; apply mapOp; intro v t hc ht
  apply seq; apply rootOp; intro w u hw hu; apply MappingSum.done
  exact finishSupply (balanceFirst hs (checked hc) ht) (checked hw) hu
/-- `withdraw`. -/
theorem withdraw_keeps : Keeps pooled sumCall[Ledger]{ withdraw } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; refine invoke hi (fun s hs => ?_) fun t ht => MappingSum.done ht
  apply seq; apply mapOp; intro v t hc ht
  apply seq; apply rootOp; intro w u hw hu; apply MappingSum.done
  exact finishSupply (debit hs hc ht) ((checked hw).trans Int.sub_eq_add_neg) hu

/-- Each stake is at most the total. -/
theorem stake_le_total {s : Storage Ledger} (hi : pooled s) (k : Word) :
    readWord s (stakes.cell k) ≤ readWord s total :=
  Int.le_trans (stakes.le_sum s k) (Int.le_of_eq hi)

/-! ## Control: a withdrawal that lowers only the stake -/

/-- The states a call with one `uint` argument is entered in: the argument. -/
abbrev Entry := State Ledger [.val .uint]
/-- What a committed `withdrawStakeOnly` leaves: the sum lowered by the amount, the total not. -/
theorem stakeOnly_gap {σ : Entry} {o}
    (h : Prog.run σ sumCall[Ledger]{ withdrawStakeOnly } = .ok o) :
    stakes.sum o.st.storage = stakes.sum σ.storage - (σ.env.1 : Word).val ∧
      readWord o.st.storage total = readWord σ.storage total := by
  refine AfterC.run (J := ⟨fun _ => True, false⟩) (Q := fun t =>
    stakes.sum t.storage = stakes.sum σ.storage - (σ.env.1 : Word).val ∧
      readWord t.storage total = readWord σ.storage total) ?_ o h
  apply Vault.AfterC.enter; intro a ha; cases ha
  refine AfterC.det rfl (mapOp fun v s hc hs => AfterC.nil fun u hu => AfterC.nil ?_)
  have e : u.storage = s := congrArg (·.storage) hu
  rw [e, stakes.sum_save _ _ _ _ hs, Vault.read_off (q := total)
    (by exact (by decide : "balanceOf" ≠ "totalSupply")) hs]
  refine ⟨?_, rfl⟩
  have cancel (x y z : Int) : x - y + (y - z) = x - z := by omega
  rw [checked hc]; exact cancel ..

private abbrev w (n : Nat) (h : PrimTy.uint.inRange n = true := by rfl) : Word := ⟨n, h⟩
/-- Account `1` calls with the argument `n` in storage `s`. -/
private def entering (s : Storage Ledger) (n : Word) : Entry :=
  { storage := s, H := [], heap := Heap.empty, env := (n, ()), tx := { msgSender := w 1 } }
/-- The storage a run ends in, `s` if it reverts. -/
private def after {Γ Δ : Ctx} {σ : State Ledger Γ} (s : Storage Ledger) :
    TRes (Out Ledger σ.H Δ) → Storage Ledger
  | .ok o => o.st.storage
  | .error _ => s
/-- After construction account `1` stakes 3. -/
private def staked : Storage Ledger :=
  after (Storage.init Ledger) (Prog.run (entering (Storage.init Ledger) (w 3)) sumCall[Ledger]{ stake })
private theorem ran {α : Type} {x : TRes α} (h : x.isOk = true) : ∃ o, x = .ok o := by
  cases x with | ok o => exact ⟨o, rfl⟩ | error => cases h

/-- The state is reached: `stake(3)` commits from the initial storage, with stake and total 3. -/
theorem staked_reached : (∃ o, Prog.run (entering (Storage.init Ledger) (w 3))
      sumCall[Ledger]{ stake } = .ok o ∧ o.st.storage = staked) ∧
    readWord staked (stakes.cell (w 1)) = 3 ∧ readWord staked total = 3 := by
  obtain ⟨o, h⟩ := ran (x := Prog.run (entering (Storage.init Ledger) (w 3))
    sumCall[Ledger]{ stake }) (by decide +kernel)
  exact ⟨⟨o, h, by unfold staked; rw [h]; rfl⟩, by decide +kernel, by decide +kernel⟩
/-- It has the invariant. -/
theorem staked_pooled : pooled staked := by
  obtain ⟨⟨o, h, e⟩, _⟩ := staked_reached
  exact e ▸ stake_keeps _ o initial_pooled h

/-- **The control.** From `staked`, reached and with the invariant, `withdrawStakeOnly(1)` commits and
the invariant is gone. -/
theorem stakeOnly_breaks : pooled (entering staked (w 1)).storage ∧ ∃ o,
    Prog.run (entering staked (w 1)) sumCall[Ledger]{ withdrawStakeOnly } = .ok o ∧
      ¬ pooled o.st.storage := by
  obtain ⟨o, h⟩ := ran (x := Prog.run (entering staked (w 1))
    sumCall[Ledger]{ withdrawStakeOnly }) (by decide +kernel)
  refine ⟨staked_pooled, o, h, fun hi => ?_⟩
  obtain ⟨hs, ht⟩ := stakeOnly_gap h
  have h₀ : stakes.sum staked = readWord staked total := staked_pooled
  have h₁ : stakes.sum o.st.storage = readWord o.st.storage total := hi
  change _ = stakes.sum staked - 1 at hs
  change _ = readWord staked total at ht
  omega
/-- So it does not keep the invariant. -/
theorem stakeOnly_not_keeps : ¬ Keeps pooled sumCall[Ledger]{ withdrawStakeOnly } := fun h =>
  let ⟨hi, o, hr, no⟩ := stakeOnly_breaks; no (h _ o hi hr)

/-! ## The other runs commit too -/

/-- From the same state `withdraw(1)` commits, with stake and total 2. -/
theorem withdraw_commits : (match Prog.run (entering staked (w 1)) sumCall[Ledger]{ withdraw } with
    | .ok o => decide (readWord o.st.storage (stakes.cell (w 1)) = 2 ∧ readWord o.st.storage total = 2)
    | .error _ => false) = true := by decide +kernel
/-- `updateReward(1, 6, 1)` commits there and does write: 6 of reward over 3 staked is 2 a token
(scaled by 1e18), so 6 for account `1`. -/
theorem updateReward_writes : (match Prog.run (Γ := [.val .uint, .val .uint, .val .uint])
      { storage := staked, H := [], heap := Heap.empty, env := (w 1, (w 6, (w 1, ()))),
        tx := { msgSender := w 1 } } sumCall[Ledger]{ updateReward } with
    | .ok o => decide (readWord o.st.storage ((⟨"rewards", rfl⟩ : MapSlot Ledger).cell (w 1)) = 6 ∧
        readWord o.st.storage (.ofRoot "rewardPerTokenStored" rfl) = 2000000000000000000)
    | .error _ => false) = true := by decide +kernel
/-- The port's functions commit on these arguments, so their frames are not vacuous: supply 3 and
balance 3, with the numbers of `updateReward_writes`. -/
theorem port_commits (tx : TTx) (s : Storage StakingRewards) :
    (Prog.run (Γ := [.val .uint, .val .uint, .val .uint, .val .uint])
      { storage := s, H := [], heap := Heap.empty, env := (w 1, (w 6, (w 0, (w 3, ())))), tx := tx }
      sumCall[StakingRewards]{ rewardPerToken }).isOk = true ∧
    (Prog.run (Γ := [.val .uint, .val .uint, .val .uint, .val .uint])
      { storage := s, H := [], heap := Heap.empty,
        env := (w 0, (w 0, (w 2000000000000000000, (w 3, ())))), tx := tx }
      sumCall[StakingRewards]{ earned }).isOk = true := ⟨rfl, rfl⟩

/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.port_no_mapping' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms port_no_mapping
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.port_functions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms port_functions
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.port_rewardPerToken_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms port_rewardPerToken_frame
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.port_earned_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms port_earned_frame
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.ledger_equations' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms ledger_equations
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.initial_pooled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms initial_pooled
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.rewardPerToken_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewardPerToken_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.earned_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms earned_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.updateReward_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms updateReward_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.stake_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stake_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.withdraw_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.stake_le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stake_le_total
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.updateReward_untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms updateReward_untouched
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.stakeOnly_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stakeOnly_gap
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.staked_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms staked_reached
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.stakeOnly_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stakeOnly_breaks
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.stakeOnly_not_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stakeOnly_not_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.withdraw_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_commits
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.updateReward_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms updateReward_writes
/-- info: 'Solidity.Examples.SumInvariants.StakingRewards.port_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms port_commits
end Solidity.Examples.SumInvariants.StakingRewards
