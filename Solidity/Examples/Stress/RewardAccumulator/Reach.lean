import Solidity.Examples.Stress.RewardAccumulator.Admin

/-! # Every sequence of calls

`Reach n s`: storage `s` is reached from deployment by returning calls, `n` of
them a `deposit` or a `withdraw`. The view functions and the getters write nothing and are
left out, and so are callbacks from the tokens, which the model does not run. -/
namespace Solidity.Examples.Stress.RewardAccumulator
open MappingSum

/-- One returning call of `P`, by any caller at any time, from storage `s` to `t`. -/
def Call {Γ Δ : Ctx} (P : Prog RA Γ Δ) (s t : St) : Prop :=
  ∃ (σ : State RA Γ) (o : Out RA σ.H Δ), σ.storage = s ∧ Prog.run σ P = .ok o ∧ o.st.storage = t

/-- Storages reachable from deployment, with the number of returned `deposit` and `withdraw` calls. -/
inductive Reach : Nat → St → Prop
  | deploy {t} : Call sumCall[RA]{ «constructor» } (Storage.init RA) t → Reach 0 t
  | transferOwnership {n s t} : Reach n s → Call sumCall[RA]{ transferOwnership } s t → Reach n t
  | acceptOwnership {n s t} : Reach n s → Call sumCall[RA]{ acceptOwnership } s t → Reach n t
  | setPaused {n s t} : Reach n s → Call sumCall[RA]{ setPaused } s t → Reach n t
  | setRewardPerSecond {n s t} : Reach n s → Call sumCall[RA]{ setRewardPerSecond } s t → Reach n t
  | addPool {n s t} : Reach n s → Call sumCall[RA]{ addPool } s t → Reach n t
  | setPool {n s t} : Reach n s → Call sumCall[RA]{ setPool } s t → Reach n t
  | massUpdatePools {n s t} : Reach n s → Call sumCall[RA]{ massUpdatePools } s t → Reach n t
  | updatePool {n s t} : Reach n s → Call sumCall[RA]{ updatePool } s t → Reach n t
  | harvest {n s t} : Reach n s → Call sumCall[RA]{ harvest } s t → Reach n t
  | emergencyWithdraw {n s t} : Reach n s → Call sumCall[RA]{ emergencyWithdraw } s t → Reach n t
  | deposit {n s t} : Reach n s → Call sumCall[RA]{ deposit } s t → Reach (n + 1) t
  | withdraw {n s t} : Reach n s → Call sumCall[RA]{ withdraw } s t → Reach (n + 1) t

theorem Call.keeps {Γ Δ : Ctx} {P : Prog RA Γ Δ} {I : St → Prop} {s t : St} (k : Keeps I P) (hi : I s)
    (h : Call P s t) : I t := by
  obtain ⟨σ, o, rfl, hr, rfl⟩ := h; exact k σ o hi hr
theorem Call.after {Γ Δ : Ctx} {P : Prog RA Γ Δ} {I : St → Prop} {s t : St}
    (k : ∀ σ : State RA Γ, σ.storage = s → After σ P.runC fun u => I u.storage) (h : Call P s t) : I t := by
  obtain ⟨σ, o, hs, hr, rfl⟩ := h; unfold Prog.run at hr; rw [Prog.runR_eq] at hr; exact k σ hs o hr

/-- Every reachable storage meets the invariant. -/
theorem Reach.inv {n s} (h : Reach n s) : Inv n s := by
  induction h with
  | deploy h => exact h.keeps (constructor_inv 0) init_inv
  | transferOwnership _ h ih => exact h.keeps (transferOwnership_inv _) ih
  | acceptOwnership _ h ih => exact h.keeps (acceptOwnership_inv _) ih
  | setPaused _ h ih => exact h.keeps (setPaused_inv _) ih
  | setRewardPerSecond _ h ih => exact h.keeps (setRewardPerSecond_inv _) ih
  | addPool _ h ih => exact h.keeps (addPool_inv _) ih
  | setPool _ h ih => exact h.keeps (setPool_inv _) ih
  | massUpdatePools _ h ih => exact h.keeps (massUpdatePools_inv _) ih
  | updatePool _ h ih => exact h.keeps (updatePool_inv _) ih
  | harvest _ h ih => exact h.keeps (harvest_inv _) ih
  | emergencyWithdraw _ h ih => exact h.keeps (emergencyWithdraw_inv _) ih
  | deposit _ h ih => exact h.after fun σ e => deposit_inv _ σ (e ▸ ih)
  | withdraw _ h ih => exact h.after fun σ e => withdraw_inv _ σ (e ▸ ih)

/-- The contract-wide property. No position's pending reward is negative, and all pending rewards with
all rewards paid exceed the emitted rewards by at most `(PREC - 1) / PREC` per `deposit` and `withdraw`.
`pending` is at the stored accumulator: what `pendingReward` adds for the time since the last update is
neither emitted nor pending here. -/
theorem pending_le_emitted {n s} (h : Reach n s) :
    (∀ p a, 0 ≤ pending s p a) ∧
      PREC * (wsum (fun p => wsum (pending s p)) + paid s) ≤ PREC * emitted s + (PREC - 1) * n :=
  ⟨pending_nonneg h.inv, pending_bound h.inv⟩

/-! ## The rounding term is needed

One pool, one unit of reward per second. One account stakes 2; after a second
two more stake 1 each, and each reward debt of one half is rounded to 0. Two
seconds later 3 units were emitted and 4 are pending. -/

/-- A word literal. -/
def word (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Word := ⟨n, h⟩
/-- The pool's token, at address 2, answers `true` to a `transferFrom` to this contract. -/
def tx (who time units : Word) : TTx :=
  { msgSender := who, timestamp := time,
    ext := [(⟨word 2, "transferFrom", [.uint who, .uint (word 0), .uint units]⟩, .ok [word 1])] }
/-- The storage after a call of `P` with the arguments `a` and `b`, last first. -/
def call2 {Δ : Ctx} (P : Prog RA [.val .uint, .val .uint] Δ) (t : TTx) (b a : Word) (s : St) : Option St :=
  match Prog.run ((({ State.init RA with storage := s, tx := t } : State RA []).push (t := .val .uint) a).push
    (t := .val .uint) b) P with | .ok o => some o.st.storage | .error _ => none
/-- `call2` for one argument. -/
def call1 {Δ : Ctx} (P : Prog RA [.val .uint] Δ) (t : TTx) (a : Word) (s : St) : Option St :=
  match Prog.run (({ State.init RA with storage := s, tx := t } : State RA []).push (t := .val .uint) a) P with
  | .ok o => some o.st.storage | .error _ => none
/-- `call1` for a function whose clauses read `\old`: a slot for the entry state follows the argument. -/
def call1Old {Δ : Ctx} (P : Prog RA [.old, .val .uint] Δ) (t : TTx) (a : Word) (s : St) : Option St :=
  let σ : State RA [] := { State.init RA with storage := s, tx := t }
  match Prog.run ((σ.push (t := .val .uint) a).push (t := .old) s) P with
  | .ok o => some o.st.storage | .error _ => none
theorem call2_call {Δ P t b a s u} (h : call2 (Δ := Δ) P t b a s = some u) : Call P s u := by
  unfold call2 at h; split at h <;> cases h; exact ⟨_, _, rfl, ‹_›, rfl⟩
theorem call1_call {Δ P t a s u} (h : call1 (Δ := Δ) P t a s = some u) : Call P s u := by
  unfold call1 at h; split at h <;> cases h; exact ⟨_, _, rfl, ‹_›, rfl⟩

/-- At time 8, tokens that answer `true` to these `(token, units)` transfers to the sender. -/
def pays (who : Word) (l : List (Word × Word)) : TTx :=
  { msgSender := who, timestamp := word 8, ext := l.map fun (t, u) =>
    (⟨t, "transfer", [.uint who, .uint u]⟩, .ok [word 1]) }
/-- The history above, one account per line. -/
def history : Option St :=
  (call2 sumCall[RA]{ «constructor» } (tx (word 9) (word 5) (word 0)) (word 1) (word 1) (Storage.init RA)).bind fun s =>
  (call2 sumCall[RA]{ addPool } (tx (word 9) (word 5) (word 0)) (word 1) (word 2) s).bind fun s =>
  (call2 sumCall[RA]{ deposit } (tx (word 11) (word 5) (word 2)) (word 2) (word 0) s).bind fun s =>
  (call2 sumCall[RA]{ deposit } (tx (word 12) (word 6) (word 1)) (word 1) (word 0) s).bind fun s =>
  (call2 sumCall[RA]{ deposit } (tx (word 13) (word 6) (word 1)) (word 1) (word 0) s).bind fun s =>
  call1 sumCall[RA]{ updatePool } (tx (word 14) (word 8) (word 0)) (word 0) s

/-- A loop whose condition is false is skipped: what the kernel computes of `TRun.loop`. -/
theorem loop_skip {C : Contract} {Γ Δ : Ctx} (c : Val C Γ .bool) (a : Ext Γ Δ) (P : TStep C Γ Δ) :
    TRun.loop c a P = fun σ => match c.evalT σ with
      | .ok false => .ok ⟨σ, List.prefix_refl _⟩ | _ => TRun.loop c a P σ := by
  funext σ; dsimp only; split
  · next h => exact TLoop.run_of_iterN (n := 1) (by simp only [TLoop.iterN, TLoop.step, h])
  · rfl
/-- What the three accounts are owed, what was paid and what was emitted at the end. -/
theorem history_values : history.map (fun s => [pending s (word 0) (word 11), pending s (word 0) (word 12),
    pending s (word 0) (word 13), paid s, emitted s]) = some [2, 1, 1, 0, 3] := by
  unfold history
  conv =>
    pattern (call2 sumCall[RA]{ addPool } _ _ _ _)
    unfold call2 Prog.run; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]; rw [loop_skip]
  decide +kernel

/-- The exits return and pay: from that history account 11 harvests 2, 12 withdraws its stake and is paid 1,
and 13 leaves with its stake alone. Listed: the total stake, what was paid and what is still owed to 13. -/
theorem exits_return : (history.bind fun s =>
    (call1 sumCall[RA]{ harvest } (pays (word 11) [(word 1, word 2)]) (word 0) s).bind fun s =>
    (call2 sumCall[RA]{ withdraw } (pays (word 12) [(word 1, word 1), (word 2, word 1)]) (word 1) (word 0) s).bind fun s =>
    call1Old sumCall[RA]{ emergencyWithdraw } (pays (word 13) [(word 2, word 1)]) (word 0) s).map
      (fun s => [staked s (word 0), paid s, pending s (word 0) (word 13)]) = some [2, 3, 0] := by
  unfold history
  conv =>
    pattern (call2 sumCall[RA]{ addPool } _ _ _ _)
    unfold call2 Prog.run; rw [Prog.runR_eq]; simp only [Prog.runC, Stmt.runC]; rw [loop_skip]
  decide +kernel

/-- Without the rounding term the property is false: three positions are owed more than was ever emitted. -/
theorem rounding_needed : ∃ s, Reach 3 s ∧ emitted s <
    pending s (word 0) (word 11) + pending s (word 0) (word 12) + pending s (word 0) (word 13) + paid s := by
  have e := history_values
  cases h : history with
  | none => rw [h] at e; cases e
  | some s =>
    rw [h] at e; simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at e
    obtain ⟨h1, h2, h3, h4, h5⟩ := e
    refine ⟨s, ?_, by rw [h1, h2, h3, h4, h5]; decide⟩
    unfold history at h
    obtain ⟨_, c1, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, c2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, c3, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, c4, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, c5, h⟩ := Option.bind_eq_some_iff.1 h
    exact ((((Reach.deploy (call2_call c1)).addPool (call2_call c2)).deposit (call2_call c3)).deposit
      (call2_call c4)).deposit (call2_call c5) |>.updatePool (call1_call h)
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.pending_le_emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pending_le_emitted
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.rounding_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rounding_needed
/-- info: 'Solidity.Examples.Stress.RewardAccumulator.exits_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exits_return
end Solidity.Examples.Stress.RewardAccumulator
