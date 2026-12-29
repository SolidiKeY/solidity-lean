import Solidity.Examples.SumInvariants.Vault
import Solidity.Examples.Benchmark.Defi.StakingPool

/-!
# Staking pool: the stakes sum to `totalSupply`

`pooled` says `sum(balanceOf) == totalSupply` for `StakingRewards`, the contract that
`Benchmark/Defi/StakingPool.lean` imports from solc. The sum is `MapSlot.sum`.

* `constructor_establishes`: a successful constructor run from the initial storage.
* `stake_keeps`, `withdraw_keeps`, `getReward_keeps`, `duration_keeps`: every successful run.
  `min_keeps`, `lastTime_keeps`, `rewardPerToken_keeps`, `earned_keeps`: these four write no
  storage, so they keep any storage predicate.
* `stake_le_total`, `stake_eq_zero`, `withdraw_total_checked`: the consequences.

**The storage across a token call.** The source ignores the token's return value, so the call is
`bareTry`. It has two readings:
* `Prog.run`, which `Keeps` is about: a successful call leaves this contract's storage alone
  (`bareTry_storage`). The `_keeps` theorems have no premise on the token.
* `ExecP J` (`Semantics/Callback.lean`): control leaves only where `J` holds and comes back in any
  storage for which `J` holds (`bareTry_havoc`). The `_callback` theorems therefore have the
  premise `callee : CalleeKeeps J pooled`: the callee, re-entering or not, returns with the sum
  intact (`J` is exactly `pooled`; a stronger `J` is not covered). Each uses it at its one token call, for the exit and for the return: `stake` calls
  before its stake writes, `withdraw` after both, `getReward` only for a positive reward.
  `withdraw_needs_callee` shows that `withdraw` needs a premise: it takes a callee that may leave
  any storage, not one shown reachable.

**Not claimed.** The `_keeps` theorems say nothing about reverted runs. Nothing is said about the
tokens the pool holds, or about whether a transfer that returns `false` moved any (`stake_false_token` stakes with such a token).
`notifyRewardAmount` is not admitted by the importer and is not covered. The obligations of
`Benchmark/Defi/StakingPool.lean` recorded there as unknown stay unknown: they have no invariant
hypothesis and say more than this sum.
-/

namespace Solidity.MappingSum
open CallPatterns
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ}

/-- A statement that calls nobody back, with only a storage fact kept: the locals are forgotten. -/
theorem AfterC.keep {J : StateInv C} {I : Storage C → Prop} {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ}
    {Q : State C Δ → Prop} (hf : s.callsBack J.pay = false) (hs : After σ s.runC (I ·.storage))
    (h : ∀ t : State C Ξ, I t.storage → AfterC J t P Q) : AfterC J σ (.cons s P) Q := by
  refine cons fun o he => ?_
  rw [he.eq_run hf]
  cases hr : s.run σ with
  | error => trivial
  | ok o => exact h _ (hs o (by rw [← hr, ← Stmt.runR_eq]))

/-- A branch that may call back, its locals popped. -/
theorem AfterC.ite {J : StateInv C} {c : Val C Γ .bool} {a : Prog C Γ Δ} {b : Prog C Γ Ξ}
    {Ε : Ctx} {P : Prog C Γ Ε} {Q : State C Ε → Prop}
    (yes : AfterC J σ a fun t => AfterC J (t.drop a.ext) P Q)
    (no : AfterC J σ b fun t => AfterC J (t.drop b.ext) P Q) :
    AfterC J σ (.cons (.ite c a b) P) Q := by
  refine cons fun o he => ?_
  cases he with
  | det hf => cases hf
  | iteHalt => trivial
  | iteThen _ hp => have := yes _ hp; rename_i o _; cases o <;> exact this
  | iteElse _ hp => have := no _ hp; rename_i o _; cases o <;> exact this

/-- A high-level call used as a statement: any failure reverts, a returned value is ignored. -/
abbrev bareTry (call : ExtCall C Γ) : Stmt C Γ Γ :=
  .tryCall call .nil .nil SafeCall.revertProg .none SafeCall.revertProg SafeCall.revertProg
    .nil .nil false

/-- `AfterC.tokenCall` for `bareTry`: `J` is owed at the exit and is all that is known after it. -/
theorem AfterC.bareCall {J : StateInv C} {call : ExtCall C Γ} {P : Prog C Γ Δ}
    {Q : State C Δ → Prop} (exit : J.at σ)
    (h : ∀ st nt sb, J.at (σ.havoc st nt sb) → AfterC J (σ.havoc st nt sb) P Q) :
    AfterC J σ (.cons (bareTry call) P) Q := by
  refine cons fun o he => ?_
  generalize hs : bareTry call = s at he
  unfold bareTry at hs
  cases he <;> (try cases hs) <;> (try (rename_i hf; simp [Stmt.forksIn] at hf; done))
  case tryRevert => trivial
  case tryDecode => trivial
  case tryViolated hJ => exact hJ exit
  case tryOk =>
    rename_i hp _
    have := h _ _ _ ‹J.at (σ.havoc _ _ _)›
    cases hp; exact this
  case tryError hp _ => rw [SafeCall.execP_revert hp]; trivial
  case tryPanic hp _ => rw [SafeCall.execP_revert hp]; trivial
  case tryOther hp _ => rw [SafeCall.execP_revert hp]; trivial

/-- Without callbacks a successful external call leaves this contract's storage alone. -/
theorem bareTry_storage {call : ExtCall C Γ} :
    After σ (bareTry call).runC (·.storage = σ.storage) := by
  intro o hr; simp only [Stmt.runC, TRun.tryCall] at hr
  split at hr
  · cases hr
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
    split at hr
    · cases hr
    · cases hr; rfl
    all_goals cases hr

/-- A statement that calls nobody back, run by the kernel, on the way to a counterexample. -/
theorem Reaches.silent {J : StateInv C} {s : Stmt C Γ Ξ} {P : Prog C Ξ Δ} {Q : State C Δ → Prop}
    (hf : s.callsBack J.pay = false) (hr : (s.run σ).isOk = true)
    (h : Reaches J (okVal (s.run σ) hr).st P Q) : Reaches J σ (.cons s P) Q := by
  revert hr; cases hs : s.run σ with
  | error => intro hr; cases hr
  | ok o =>
    intro _ h
    rcases Stmt.exec_run J s σ with he | he
    · rw [hs] at he; exact .cons he h
    · have := he.eq_run hf; rw [hs] at this; cases this

/-- A callee under `J` may leave any storage for which `J` holds. -/
theorem bareTry_havoc {J : StateInv C} {call : ExtCall C Γ} (st : Storage C) (exit : J.at σ)
    (back : J.at (σ.havoc st σ.net)) :
    ∃ o, ExecS J σ (bareTry call) (.ok o) ∧ o.st.storage = st :=
  ⟨_, .tryOk (vs := []) (r := show TEnv C σ.H [] from ()) (rest := []) exit back rfl .nil nofun, rfl⟩

/-- On the way to a counterexample, the callee leaves `st`. -/
theorem Reaches.bareCall {J : StateInv C} {call : ExtCall C Γ} {P : Prog C Γ Δ}
    {Q : State C Δ → Prop} (st : Storage C) (exit : J.at σ) (back : J.at (σ.havoc st σ.net))
    (h : ∀ t : State C Γ, t.storage = st → Reaches J t P Q) :
    Reaches J σ (.cons (bareTry call) P) Q :=
  let ⟨_, ho, hs⟩ := bareTry_havoc st exit back; .cons ho (h _ hs)

end Solidity.MappingSum

namespace Solidity.Examples.SumInvariants.StakingPool
open Operations Accounting MappingSum Solidity.Examples.Benchmark.Defi.StakingPool
attribute [local irreducible] bsum

/-- `balanceOf`: the staked balances. -/
abbrev stakes : MapSlot StakingRewards := ⟨"balanceOf", rfl⟩
/-- `totalSupply`: the total stake. -/
abbrev total : SRef StakingRewards (.prim .uint) := .ofRoot "totalSupply" rfl
/-- The sum of `balanceOf` is `totalSupply`. -/
abbrev pooled : Storage StakingRewards → Prop := conserved rfl rfl

section
variable {Γ Δ : Ctx} {σ : State StakingRewards Γ} {R : State StakingRewards Γ → Prop}

/-- `revert` with data never succeeds. -/
theorem never {d : List (RevPart StakingRewards Γ)} : After σ (TRun.revertData d) R := by
  intro o hr; unfold TRun.revertData at hr; obtain ⟨_, _, h⟩ := tbind_ok_inv hr; cases h

/-- A write at a third state variable. -/
theorem elsewhere {l : Loc StakingRewards Γ (.prim .uint)}
    {e : Src StakingRewards Γ (.prim .uint)} {p : SRef StakingRewards (.prim .uint)}
    (hl : l.resolveT σ = .ok p) (hm : p.root ≠ stakes.name)
    (hp : p.root ≠ total.root) (hi : pooled σ.storage)
    (h : ∀ t, pooled t → R (σ.withStorage t)) : After σ (TRun.assign l e) R := by
  intro o hr; obtain ⟨v, _, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  exact h t ((Moved.off (k := ⟨0, rfl⟩) hm hp (TRes.ofOpt_ok ht)).keeps hi)

/-- A write at an entry of a third mapping. -/
theorem elsewhereMap {name : Name} {hn : StakingRewards.rootType name = some MapTy}
    {k : Simple StakingRewards Γ .uint} {e : Src StakingRewards Γ (.prim .uint)}
    (hm : name ≠ "balanceOf") (hp : name ≠ "totalSupply") (hi : pooled σ.storage)
    (h : ∀ t, pooled t → R (σ.withStorage t)) :
    After σ (TRun.assign (.index .map (.loc (.root name hn)) (.simple k)) e) R :=
  elsewhere resolve hm hp hi h
end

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
    | with_reducible apply never
    | (with_reducible refine invoke (I := $I) ?_ (fun _ _ => ?_) (fun _ _ => ?_))
    | (refine elsewhere rfl (by decide) (by decide) (by assumption) fun _ _ => ?_)
    | (refine elsewhereMap (by decide) (by decide) (by assumption) fun _ _ => ?_)
    | assumption))

variable {I : Storage StakingRewards → Prop}
/-- `_min`. -/
theorem min_keeps : Keeps I sumCall[StakingRewards]{ _min } := by
  apply keeps; intro σ hi; calm I
/-- `lastTimeRewardApplicable`. -/
theorem lastTime_keeps : Keeps I sumCall[StakingRewards]{ lastTimeRewardApplicable } := by
  apply keeps; intro σ hi; calm I
/-- `rewardPerToken`. -/
theorem rewardPerToken_keeps : Keeps I sumCall[StakingRewards]{ rewardPerToken } := by
  apply keeps; intro σ hi; calm I
/-- `earned`. -/
theorem earned_keeps : Keeps I sumCall[StakingRewards]{ earned } := by
  apply keeps; intro σ hi; calm I
/-- `setRewardsDuration`. -/
theorem duration_keeps : Keeps pooled sumCall[StakingRewards]{ setRewardsDuration } := by
  apply keeps; intro σ hi; calm pooled
/-- The constructor writes `owner` and the two tokens. -/
theorem constructor_keeps : Keeps pooled sumCall[StakingRewards]{ constructor } := by
  apply keeps; intro σ hi; calm pooled

/-- A successful constructor run from the initial storage establishes the sum. -/
theorem constructor_establishes {σ : State StakingRewards _} {o}
    (h : σ.storage = Storage.init StakingRewards)
    (hr : Prog.run σ sumCall[StakingRewards]{ constructor } = .ok o) : pooled o.st.storage :=
  constructor_keeps σ o (h ▸ initial) hr

/-! ## The functions that call a token -/

/-- One statement that calls nobody back and moves no stake. -/
local macro "calmly" : tactic =>
  `(tactic| refine AfterC.keep (I := pooled) rfl (by calm pooled) fun _ _ => ?_)

section
variable {J : StateInv StakingRewards}

/-- `stake` keeps the sum if the callee does. `callee` is used once, at `transferFrom`, before
the two stake writes: for the exit and for the storage found on return. -/
theorem stake_callback (callee : CalleeKeeps J pooled) {σ : State StakingRewards _}
    (hi : pooled σ.storage) :
    AfterC J σ sumCall[StakingRewards]{ stake } (pooled ·.storage) := by
  refine AfterC.inline fun t ht _ => ?_
  have h : pooled t.storage := ht ▸ hi
  iterate 11 calmly
  refine AfterC.bareCall ((callee _).2 ‹_›) fun st nt sb back => ?_
  replace h : pooled st := (callee _).1 back
  refine AfterC.det rfl (mapOp fun v s₁ c₁ h₁ => ?_)
  have m₁ := Moved.entry (m := stakes) (p := total) rfl (by decide) (checked c₁) h₁
  refine AfterC.det rfl (rootOp fun w s₂ c₂ h₂ => ?_)
  have h := (m₁.trans (.supply (by decide) (checked c₂) h₂) (Int.add_right_neg _)).keeps h
  exact AfterC.nil fun u hu _ => .nil (hu ▸ h)

/-- `withdraw` keeps the sum if the callee does. `callee` is used once, at `transfer`, after both
stake writes: the sum is restored before control leaves. -/
theorem withdraw_callback (callee : CalleeKeeps J pooled) {σ : State StakingRewards _}
    (hi : pooled σ.storage) :
    AfterC J σ sumCall[StakingRewards]{ withdraw } (pooled ·.storage) := by
  refine AfterC.inline fun t ht _ => ?_
  have h : pooled t.storage := ht ▸ hi
  iterate 10 calmly
  rename_i h
  refine AfterC.det rfl (mapOp fun v s₁ c₁ h₁ => ?_)
  have m₁ := Moved.entry (m := stakes) (p := total) rfl (by decide)
    ((checked c₁).trans Int.sub_eq_add_neg) h₁
  refine AfterC.det rfl (rootOp fun w s₂ c₂ h₂ => ?_)
  have h : pooled s₂ := (m₁.trans (.supply (by decide)
    ((checked c₂).trans Int.sub_eq_add_neg) h₂) (Int.add_right_neg _)).keeps h
  calmly
  refine AfterC.bareCall ((callee _).2 ‹_›) fun st nt sb back => ?_
  exact AfterC.nil fun u hu _ => .nil (hu ▸ (callee _).1 back)

/-- `getReward` keeps the sum if the callee does. `callee` is used once, at `transfer`, which is
reached only with a positive reward. -/
theorem getReward_callback (callee : CalleeKeeps J pooled) {σ : State StakingRewards _}
    (hi : pooled σ.storage) :
    AfterC J σ sumCall[StakingRewards]{ getReward } (pooled ·.storage) := by
  refine AfterC.inline fun t ht _ => ?_
  have h : pooled t.storage := ht ▸ hi
  iterate 9 calmly
  refine AfterC.ite ?_ ?_
  · iterate 2 calmly
    refine AfterC.bareCall ((callee _).2 ‹_›) fun st nt sb back => ?_
    exact AfterC.nil (AfterC.nil fun u hu _ => .nil (hu ▸ (callee _).1 back))
  · exact AfterC.nil (AfterC.nil fun u hu _ => .nil (hu ▸ ‹_›))
end

/-- The invariant as what a callee keeps. -/
private abbrev callees : StateInv StakingRewards := ⟨(pooled ·.storage), true⟩
/-- `stake` on every successful `Prog.run`: no premise on the token. -/
theorem stake_keeps : Keeps pooled sumCall[StakingRewards]{ stake } :=
  fun _ o hi hr => (stake_callback (J := callees) (fun _ => .rfl) hi).run o hr
/-- `withdraw` on every successful `Prog.run`: no premise on the token. -/
theorem withdraw_keeps : Keeps pooled sumCall[StakingRewards]{ withdraw } :=
  fun _ o hi hr => (withdraw_callback (J := callees) (fun _ => .rfl) hi).run o hr
/-- `getReward` on every successful `Prog.run`: no premise on the token. -/
theorem getReward_keeps : Keeps pooled sumCall[StakingRewards]{ getReward } :=
  fun _ o hi hr => (getReward_callback (J := callees) (fun _ => .rfl) hi).run o hr

/-! ## Consequences -/

/-- Each stake is at most the total. -/
theorem stake_le_total {s : Storage StakingRewards} (hi : pooled s) (k : Word) :
    readWord s (stakes.cell k) ≤ readWord s total :=
  Int.le_trans (stakes.le_sum s k) (Int.le_of_eq hi)

/-- If the total is zero, every stake is zero. -/
theorem stake_eq_zero {s : Storage StakingRewards} (hi : pooled s) (hz : readWord s total = 0)
    (k : Word) : readWord s (stakes.cell k) = 0 := by
  have := stake_le_total hi k; have := (bounds s (stakes.cell k)).1; omega

section
variable {Γ : Ctx}
/-- `balanceOf[msg.sender] -= a`. -/
abbrev debitStake (a : Simple StakingRewards Γ .uint) : Stmt StakingRewards Γ Γ :=
  .opAssign .sub rfl rfl (.index .map (.loc (.root "balanceOf" rfl)) (.env .msgSender rfl))
    (.simple a)
/-- `totalSupply -= a`. -/
abbrev debitTotal (a : Simple StakingRewards Γ .uint) : Stmt StakingRewards Γ Γ :=
  .opAssign .sub rfl rfl (.root "totalSupply" rfl) (.simple a)

/-- Once the staker's checked subtraction succeeded, the total's cannot fail. -/
theorem debitTotal_succeeds {σ : State StakingRewards Γ} {a : Simple StakingRewards Γ .uint} {o}
    (hi : pooled σ.storage) (hr : Stmt.run σ (debitStake a) = .ok o) :
    ∃ o', Stmt.run o.st (debitTotal a) = .ok o' := by
  have hs : After σ (debitStake a).runC fun t =>
      (a.evalT t).val ≤ readWord t.storage total := by
    refine mapOp fun v t hc ht => ?_
    have hv : v.val = readWord σ.storage (stakes.cell (Simple.evalT σ (.env .msgSender rfl))) -
        (a.evalT σ).val := checked hc
    have := (word_bounds v).1
    have := stake_le_total hi (Simple.evalT σ (.env .msgSender rfl))
    have e : a.evalT (σ.withStorage t) = a.evalT σ := by cases a <;> rfl
    have ht : readWord t total = readWord σ.storage total :=
      Vault.read_off (by exact (by decide : "balanceOf" ≠ "totalSupply")) ht
    show (a.evalT (σ.withStorage t)).val ≤ readWord t total
    rw [e, ht]; omega
  replace hs := hs o (by rw [← Stmt.runR_eq]; exact hr)
  obtain ⟨_, _, _, _, h⟩ := Vault.sub_runs rfl hs
  exact ⟨_, h⟩
end

private theorem joined {Γ Δ Ξ Ε : Ctx} {s : Stmt StakingRewards Γ Δ} {R : Prog StakingRewards Δ Ε}
    {pre : Prog StakingRewards Δ Ξ} {Q : Prog StakingRewards Ξ Ε} (h : R = pre.join Q) :
    .cons s R = (Prog.cons s pre).join Q := h ▸ rfl

private theorem called {Γ ps Δ Ξ : Ctx} {f : Name} {args : Args StakingRewards Γ ps}
    {R : Prog StakingRewards ([] ++ ps) Ξ} {pre : Prog StakingRewards ([] ++ ps) Δ}
    {Q : Prog StakingRewards Δ Ξ} (h : R = pre.join Q) :
    (Prog.cons (.call f args (.rets .nil) R) .nil : Prog StakingRewards Γ Γ) =
      .cons (.call f args (.rets .nil) (pre.join Q)) .nil := h ▸ rfl

/-- The two subtractions as they stand in `withdraw`: what runs before them (`updateReward` and
the `require`) keeps the sum, and from any state with the sum the total's subtraction succeeds once
the staker's did. Together: from a store with the sum it is never the one that fails. -/
theorem withdraw_total_checked : ∃ (Δ : Ctx) (args : Args StakingRewards _ [.val .uint])
    (pre : Prog StakingRewards ([] ++ [.val .uint]) Δ) (a : Simple StakingRewards Δ .uint)
    (Ε : Ctx) (rest : Prog StakingRewards Δ Ε),
    sumCall[StakingRewards]{ withdraw } =
      .cons (.call "withdraw" args (.rets .nil)
        (pre.join (.cons (debitStake a) (.cons (debitTotal a) rest)))) .nil ∧
    Keeps pooled pre ∧
    ∀ (σ : State StakingRewards Δ) (o), pooled σ.storage → Stmt.run σ (debitStake a) = .ok o →
      ∃ o', Stmt.run o.st (debitTotal a) = .ok o' := by
  refine ⟨_, _, _, _, _, _, called
    (joined (joined (joined (joined (joined (joined (joined (joined (joined (joined
      (pre := .nil) rfl)))))))))), ?_, fun _ _ => debitTotal_succeeds⟩
  apply keeps; intro σ hi; calm pooled

/-! ## Controls: concrete runs -/

private abbrev w (n : Nat) (h : PrimTy.uint.inRange n = true := by rfl) : Word := ⟨n, h⟩
/-- `1` calls the pool at `9`. The staking token at `5` answers `false` to `transferFrom` and
`true` to `transfer`. -/
private def tx : TTx :=
  { msgSender := w 1, selfAddress := w 9
    ext := [(⟨w 5, "transferFrom", [.uint (w 1), .uint (w 9), .uint (w 1)]⟩, .ok [⟨0, by decide⟩]),
      (⟨w 5, "transfer", [.uint (w 1), .uint (w 1)]⟩, .ok [⟨1, by decide⟩])] }
/-- The token at `5`, `balanceOf[1] = 3` and `totalSupply = n`. -/
private def store (n : Word) : Storage StakingRewards :=
  ((Storage.init StakingRewards).save (.ofRoot "stakingToken" rfl) (.prim (w 5)) |>.bind
    (·.save (stakes.cell (w 1)) (.prim (w 3))) |>.bind (·.save total (.prim n))).getD
    (Storage.init StakingRewards)
/-- A call with the argument `1` from `store n`. -/
private def entering (n : Word) : State StakingRewards [.old, .val .uint] :=
  { storage := store n, H := [], heap := Heap.empty, env := (store n, (w 1, ())), tx := tx }
/-- The run succeeds, with `balanceOf[1]` and `totalSupply` both `n`. -/
private def ends {Γ Δ : Ctx} {σ : State StakingRewards Γ} (n : Int) :
    TRes (Out StakingRewards σ.H Δ) → Bool
  | .ok o => decide (readWord o.st.storage (stakes.cell (w 1)) = n ∧
      readWord o.st.storage total = n)
  | .error _ => false

/-- `store 3` satisfies the invariant. -/
private theorem store_pooled : pooled (store (w 3)) := by
  unfold store
  cases h₀ : (Storage.init StakingRewards).save (.ofRoot "stakingToken" rfl) (.prim (w 5)) with
  | none => exact initial
  | some s₀ =>
    cases h₁ : s₀.save (stakes.cell (w 1)) (.prim (w 3)) with
    | none => simp only [Option.bind_some, h₁]; exact initial
    | some s₁ =>
      cases h₂ : s₁.save total (.prim (w 3)) with
      | none => simp only [Option.bind_some, h₁, h₂]; exact initial
      | some s₂ =>
        simp only [Option.bind_some, h₁, h₂, Option.getD_some]
        have i₀ : pooled s₀ := (Moved.off (k := w 1) (by decide) (by decide) h₀).keeps initial
        have t₀ : readWord s₀ total = 0 := by
          rw [Vault.read_off (q := total) (by decide) h₀]; decide +kernel
        have t₁ : readWord s₁ total = 0 := by
          rw [Vault.read_off (q := total)
            (by exact (by decide : "balanceOf" ≠ "totalSupply")) h₁, t₀]
        exact ((Moved.entry (d := 3) rfl (by decide) (by rw [stake_eq_zero i₀ t₀]; rfl) h₁).trans
          (.supply (d := 3) (by decide) (by rw [t₁]; rfl) h₂) (by decide)).keeps i₀

/-- The constructor succeeds from the initial storage, so `constructor_establishes` is not
vacuous. -/
theorem constructor_succeeds : (Prog.run (Γ := [.val .uint, .val .uint])
    { storage := Storage.init StakingRewards, H := [], heap := Heap.empty,
      env := (w 6, (w 5, ())), tx := tx }
    sumCall[StakingRewards]{ constructor }).isOk = true := by decide +kernel
/-- From a store with the invariant `stake(1)` succeeds although the token answers `false`: the
stake and the total go from 3 to 4. -/
theorem stake_false_token : pooled (entering (w 3)).storage ∧
    ends 4 (Prog.run (entering (w 3)) sumCall[StakingRewards]{ stake }) = true :=
  ⟨store_pooled, by decide +kernel⟩
/-- From the same store `withdraw(1)` succeeds: 3 to 2. -/
theorem withdraw_succeeds : pooled (entering (w 3)).storage ∧
    ends 2 (Prog.run (entering (w 3)) sumCall[StakingRewards]{ withdraw }) = true :=
  ⟨store_pooled, by decide +kernel⟩

/-- `balanceOf[1] = 3` with `totalSupply = 0` violates the invariant. -/
private theorem store_unpooled : ¬ pooled (store (w 0)) := fun hi => by
  have h : readWord (store (w 0)) (stakes.cell (w 1)) = 3 := by decide +kernel
  have := stake_eq_zero hi (by decide +kernel) (w 1); omega

/-- The run reverts. -/
private def reverts {α : Type} : TRes α → Bool
  | .error .revert => true
  | _ => false
private theorem reverted {α : Type} {r : TRes α} (h : reverts r = true) : r = .error .revert := by
  unfold reverts at h; split at h <;> first | rfl | cases h

/-- Without the invariant a withdrawal within the staker's balance can fail: `1` holds 3 and the
total is 0. `withdraw_succeeds` is the same call with the total at 3. -/
theorem unpooled_withdraw_fails : ∃ σ : State StakingRewards [.old, .val .uint],
    ¬ pooled σ.storage ∧
    (TEnv.get (.there .here) σ.env : Word).val ≤
      readWord σ.storage (stakes.cell σ.tx.msgSender) ∧
    Prog.run σ sumCall[StakingRewards]{ withdraw } = .error .revert := by
  refine ⟨entering (w 0), store_unpooled, by decide +kernel, ?_⟩
  exact reverted (by decide +kernel)

/-- In that store it is the total's subtraction that fails: the staker's succeeds. -/
theorem unpooled_debitTotal_fails :
    ∃ o : Out StakingRewards (entering (w 0)).H [.old, .val .uint],
    Stmt.run (entering (w 0)) (debitStake (.local (.there .here))) = .ok o ∧
      Stmt.run o.st (debitTotal (.local (.there .here))) = .error .revert := by
  have ok {α : Type} {x : TRes α} (h : x.isOk = true) : x = .ok (okVal x h) := by
    cases x <;> first | rfl | cases h
  exact ⟨_, ok (by decide +kernel), reverted (by decide +kernel)⟩

/-- Against a callee that may leave any storage, `withdraw` does not keep the sum. -/
theorem withdraw_needs_callee : ∃ (J : StateInv StakingRewards) (σ : State StakingRewards _),
    CalleeKeeps J (fun _ => True) ∧ pooled σ.storage ∧
      ¬ AfterC J σ sumCall[StakingRewards]{ withdraw } (pooled ·.storage) := by
  refine ⟨⟨fun _ => True, true⟩, entering (w 3), fun _ => .rfl, store_pooled,
    Reaches.refutes (Q := (·.storage = store (w 0))) (.inline rfl ?_)
      fun _ ht hi => store_unpooled (ht ▸ hi)⟩
  iterate 13 refine .silent rfl (by decide +kernel) ?_
  exact .bareCall (store (w 0)) trivial trivial fun _ hs => .nil fun _ hv => .nil (hv.trans hs)

/-- info: 'Solidity.Examples.SumInvariants.StakingPool.constructor_establishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_establishes
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.stake_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stake_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.withdraw_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.getReward_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getReward_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.duration_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms duration_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.min_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms min_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.lastTime_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lastTime_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.rewardPerToken_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewardPerToken_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.earned_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms earned_keeps
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.stake_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stake_callback
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.withdraw_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_callback
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.getReward_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms getReward_callback
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.stake_le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stake_le_total
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.stake_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stake_eq_zero
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.withdraw_total_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_total_checked
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.stake_false_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stake_false_token
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.withdraw_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_succeeds
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.unpooled_withdraw_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unpooled_withdraw_fails
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.withdraw_needs_callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms withdraw_needs_callee
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.debitTotal_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms debitTotal_succeeds
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.constructor_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_succeeds
/-- info: 'Solidity.Examples.SumInvariants.StakingPool.unpooled_debitTotal_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unpooled_debitTotal_fails
end Solidity.Examples.SumInvariants.StakingPool
