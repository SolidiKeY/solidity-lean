import Solidity.Examples.Goals.ReentrancyShowcase

/-!
# Which runs meet the claims about the locked lending position

`Goals.reentrancyShowcase` states box formulas, which a run that reverts meets.
This module says which of them completing runs meet too.

Two of the witnesses one would ask for do not exist:

* `liquidate_inv_reverts`: from a state in which `Locked.inv` holds, every run
  of `liquidate()` reverts, so `Locked.liquidateKeepsF` constrains reverting
  runs only.  `liquidate()` completes from an unhealthy, unlocked state
  (`liquidate_completes`), where the invariant is false (`not_inv_unhealthy`).
* `take_inv_storage`: from a state in which `Locked.inv` holds, a completed
  `take()` under the re-entrant callers ends in the storage it began with.
  Its writes show at the callback (`take_runs_through_callback`) and in the end
  from an unhealthy start, which `Locked.noLiquidationF` admits
  (`take_top_changes_storage`); from the invariant the storage changes only by
  an any-caller callee's own write (`take_any_changes_storage`).

`Reentry.Reach` records completed callbacks only, so no run of `take()` mentions
one that reverts.  `take_with_reverted_callbacks` states those beside the run, as
a `Trace` from the state the callee is given to the state it resumes from.
-/

namespace Solidity.Examples.NonVacuity.ReentrancyShowcase

open Reentrancy Reentrancy.Position
open _root_.List (prefix_refl)
open NoLock (execOfRun)
open Goals.ReentrancyShowcase (lockedSt lockedStart)

/-- The position with the given `healthy`, `locked` and `liquidated`, called by
the trader at address 1 (the contract is at 0); `nt` is the ledger so far. -/
def pos (h l q : Bool) (nt : Ledger := []) : State Locked [] :=
  { lockedStart with storage := lockedSt h l q, net := nt, tx := { msgSender := uintOfNat 1 } }

/-- The re-entrant callers of the goal. -/
abbrev callers : CallerModel Locked := .nonReentrant Locked.entries

/-- `Locked.inv` with callbacks from `transfer`, as `ValidM` reads it. -/
abbrev invJ : StateInv Locked := Locked.inv.fml.stateInv true

/-- The trivial invariant with callbacks from `transfer`. -/
abbrev topJ : StateInv Locked := Invariant.top.fml.stateInv true

/-- The state the callee is given when `take()` starts at `pos h false q`: the
position unhealthy and locked, the empty payment booked. -/
def atCallback (q : Bool) (nt : Ledger := []) : State Locked [] :=
  (pos false true q nt).pay (uintOfNat 1) 0

/-! ## The invariant and the lock test, read on the slots -/

theorem inv_iff (σ : State Locked []) {h l q : Bool} (e : σ.storage = lockedSt h l q) :
    holds σ Locked.inv.fml ↔ h = true ∨ l = true := by
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := σ
  cases e
  cases h
  · cases l
    · exact iff_of_false (fun h => h
        ⟨by with_unfolding_all exact fun e => (nomatch e),
          by with_unfolding_all exact fun e => (nomatch e)⟩) (by decide)
    · exact iff_of_true (fun h => h.2 (by with_unfolding_all rfl)) (.inr rfl)
  · exact iff_of_true (fun h => h.1 (by with_unfolding_all rfl)) (.inl rfl)

theorem held_iff (h l q : Bool) : Locked.entries.held (lockedSt h l q) ↔ l = true := by
  cases l
  · exact iff_of_false (by with_unfolding_all exact fun e => nomatch e) (by decide)
  · exact iff_of_true (by with_unfolding_all rfl) rfl

theorem storage_eq : (st : Storage Locked) → ∃ h l q, st = lockedSt h l q
  | .cons (.prim h) (.cons (.prim l) (.cons (.prim q) .nil)) => ⟨h, l, q, rfl⟩

/-- **The invariant is not always true**: an unhealthy, unlocked position. -/
theorem not_inv_unhealthy (q : Bool) : ¬ holds (pos false false q) Locked.inv.fml :=
  fun h => absurd ((inv_iff _ rfl).1 h) (by decide)

/-- **The invariant is neither always true nor always false.** -/
theorem inv_contingent :
    (∃ σ : State Locked [], holds σ Locked.inv.fml) ∧
      ∃ σ : State Locked [], ¬ holds σ Locked.inv.fml :=
  ⟨⟨pos true false false, (inv_iff _ rfl).2 (.inl rfl)⟩, _, not_inv_unhealthy false⟩

/-! ## The premises that cannot be met -/

/-- **`liquidate()` never completes under the invariant**: from a state in which
`Locked.inv` holds, its only outcome is a revert, under every caller model. -/
theorem liquidate_inv_reverts {M : CallerModel Locked} {J : StateInv Locked}
    {σ : State Locked []} (hi : holds σ Locked.inv.fml) {o : COut Locked σ.H []}
    (h : ExecPM M J σ Locked.liquidate o) : o = .halt .revert := by
  have e := ExecP.eq_run (ExecPM.toExecP h) rfl
  obtain ⟨a, l, q, hs⟩ := storage_eq σ.storage
  have hv := (inv_iff σ hs).1 hi
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := σ
  cases hs
  rw [e]
  cases a <;> cases l <;> first | exact absurd hv (by decide) | with_unfolding_all rfl

section Runs

variable {C : Contract} {M : CallerModel C} {J : StateInv C} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}
  {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}

/-- A completed sequence completes its first statement and then the rest. -/
theorem cons_ok {o : Out C σ.H Γ₂} (h : ExecPM M J σ (.cons s P) (.ok o)) :
    ∃ o₁ o₂, ExecSM M J σ s (.ok o₁) ∧ ExecPM M J o₁.st P (.ok o₂) ∧
      o.st.storage = o₂.st.storage := by
  generalize hc : (COut.ok o : COut C σ.H Γ₂) = c at h
  cases h with
  | @cons _ _ _ _ _ _ o₁ o₂ hs hP =>
    cases o₂ with
    | ok o₂ => cases hc; exact ⟨o₁, o₂, hs, hP, rfl⟩
    | halt _ | violated => cases hc
  | halt _ | violated _ => cases hc

/-- `cons_ok` where the first statement calls nobody back. -/
theorem cons_run {o : Out C σ.H Γ₂} (h : ExecPM M J σ (.cons s P) (.ok o))
    (hs : Stmt.callsBack J.pay s = false) :
    ∃ o₁ o₂, s.run σ = .ok o₁ ∧ ExecPM M J o₁.st P (.ok o₂) ∧ o.st.storage = o₂.st.storage := by
  obtain ⟨o₁, o₂, h₁, h₂, e⟩ := cons_ok h
  refine ⟨o₁, o₂, ?_, h₂, e⟩
  have e := ExecS.eq_run (ExecSM.toExecS h₁) hs
  revert e
  cases s.run σ with
  | ok _ => intro e; cases e; rfl
  | error _ => exact fun e => nomatch e

/-- `ExecPM.cons` for a completed run. -/
theorem step {o₁ : Out C σ.H Γ₁} {o₂ : Out C o₁.st.H Γ₂} (hs : ExecSM M J σ s (.ok o₁))
    (hP : ExecPM M J o₁.st P (.ok o₂)) : ExecPM M J σ (.cons s P) (.ok (Out.cat o₁ o₂)) :=
  .cons hs hP

/-- `step` for a statement that calls nobody back, by its typed run. -/
theorem stepRun (σ : State C Γ) (o₁ : Out C σ.H Γ₁) {o₂ : Out C o₁.st.H Γ₂}
    (hs : s.run σ = .ok o₁) (hf : s.forks = false) (hP : ExecPM M J o₁.st P (.ok o₂)) :
    ExecPM M J σ (.cons s P) (.ok (Out.cat o₁ o₂)) :=
  .cons (execOfRun hf hs) hP

end Runs

/-- A payment completed while the lock is held leaves the storage as it was. -/
theorem pay_storage {J : StateInv Locked} {σ : State Locked []} {r a : Val Locked [] .uint}
    {o : Out Locked σ.H []} (hh : Locked.entries.held σ.storage)
    (h : ExecSM callers J σ (.transfer r a) (.ok o)) : o.st.storage = σ.storage := by
  generalize hc : (COut.ok o : COut Locked σ.H []) = c at h
  cases h with
  | det _ =>
    refine TRun.transfer_storage (r := r) (a := a) ?_
    change _ = COut.ofRes (TRun.transfer r a σ) at hc
    revert hc
    cases TRun.transfer r a σ with
    | ok _ => intro hc; cases hc; rfl
    | error _ => exact fun hc => nomatch hc
  | transferHalt _ _ | transferViolated _ _ _ => cases hc
  | transferResume _ ht _ _ hA =>
    cases hc
    have hs := TRun.transfer_storage ht
    exact (Reentry.inertAt (fun _ => rfl) _ _ _ _ (hs ▸ hh) hA).1.trans hs

/-- **From the invariant, a completed `take()` leaves the storage as it was**
under the re-entrant callers: the start is healthy and unlocked, the end too,
and the lock turns every callback away. -/
theorem take_inv_storage {J : StateInv Locked} {σ : State Locked []}
    (hi : holds σ Locked.inv.fml) {o : Out Locked σ.H []}
    (h : ExecPM callers J σ Locked.take (.ok o)) : o.st.storage = σ.storage := by
  obtain ⟨a, l, q, hs⟩ := storage_eq σ.storage
  have hv := (inv_iff σ hs).1 hi
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := σ
  cases hs
  obtain ⟨o₁, _, r₁, h, e₁⟩ := cons_run h rfl
  cases l with
  | true => revert r₁; with_unfolding_all exact fun r => nomatch r
  | false =>
    cases a with
    | false => exact absurd hv (by decide)
    | true =>
      injection r₁ with r₁; subst r₁
      obtain ⟨_, _, r₂, h, e₂⟩ := cons_run h rfl
      injection r₂ with r₂; subst r₂
      obtain ⟨_, _, r₃, h, e₃⟩ := cons_run h rfl
      injection r₃ with r₃; subst r₃
      obtain ⟨o₄, _, h₄, h, e₄⟩ := cons_ok h
      have r₄ : o₄.st.storage = lockedSt false true q :=
        (pay_storage (by with_unfolding_all exact rfl) h₄).trans (by with_unfolding_all rfl)
      obtain ⟨⟨st, H', heap', env', net', sb', tx'⟩, ext⟩ := o₄
      cases r₄
      obtain ⟨_, _, r₅, h, e₅⟩ := cons_run h rfl
      injection r₅ with r₅; subst r₅
      obtain ⟨_, _, r₆, h, e₆⟩ := cons_run h rfl
      injection r₆ with r₆; subst r₆
      cases h
      rw [e₁, e₂, e₃, e₄, e₅, e₆]
      with_unfolding_all rfl

/-! ## `take()` and `liquidate()` complete -/

/-- **`take()` through a callback**: whatever storage, ledger and balance the
model lets the callee leave, `take()` completes from them, healthy and unlocked. -/
theorem take_completes {M : CallerModel Locked} {J : StateInv Locked} (hp : J.pay = true)
    (h q h' l' q' : Bool) {nt₀ nt : Ledger} {sb : PrimTy.uint.Denote}
    (hout : J.at (atCallback q nt₀))
    (hin : J.at ((atCallback q nt₀).havoc (lockedSt h' l' q') nt sb))
    (hA : M.Allows J (atCallback q nt₀) (lockedSt h' l' q') nt sb) :
    ∃ o, ExecPM M J (pos h false q nt₀) Locked.take (.ok o) ∧
      o.st = (atCallback q nt₀).havoc (lockedSt true false q') nt sb :=
  ⟨_, stepRun (pos h false q nt₀) ⟨pos h false q nt₀, prefix_refl _⟩ rfl rfl <|
    stepRun (pos h false q nt₀) ⟨pos h true q nt₀, prefix_refl _⟩ rfl rfl <|
    stepRun (pos h true q nt₀) ⟨pos false true q nt₀, prefix_refl _⟩ rfl rfl <|
    step (.transferResume (σ := pos false true q nt₀) (o₁ := ⟨atCallback q nt₀, prefix_refl _⟩)
      hp (by with_unfolding_all rfl) hout hin hA) <|
    stepRun _ _ rfl rfl <| stepRun _ _ rfl rfl .nil,
    by with_unfolding_all rfl⟩

theorem inv_atCallback (q : Bool) (nt : Ledger) : invJ.at (atCallback q nt) :=
  (inv_iff _ rfl).2 (.inr rfl)

/-- `σ` satisfies the premise of the box formula `φ` about the program `P`. -/
def Premise (φ : Fml Locked []) (P : Prog Locked [] []) (σ : State Locked []) : Prop :=
  ∃ a ψ, φ = .imp a (.modal .box P .nil ψ) ∧ holds σ a

/-- **The state the lock guards is reached inside `take()`**: from a healthy or
unhealthy unlocked position, `take()` runs to the callback with the lock held,
the invariant true and the storage changed. -/
theorem take_runs_through_callback (h q : Bool) :
    ∃ (s₁ s₂ s₃ : Stmt Locked [] []) (r a : Val Locked [] .uint) (P : Prog Locked [] []),
      Locked.take = .cons s₁ (.cons s₂ (.cons s₃ (.cons (.transfer r a) P))) ∧
      Prog.run (pos h false q) (.cons s₁ (.cons s₂ (.cons s₃ .nil))) =
        .ok ⟨pos false true q, prefix_refl _⟩ ∧
      TRun.transfer r a (pos false true q) = .ok ⟨atCallback q, prefix_refl _⟩ ∧
      Locked.entries.held (atCallback q).storage ∧ holds (atCallback q) Locked.inv.fml ∧
      (atCallback q).storage ≠ (pos h false q).storage :=
  ⟨_, _, _, _, _, _, rfl, by with_unfolding_all rfl, by with_unfolding_all rfl,
    (held_iff false true q).2 rfl, inv_atCallback q [], fun e => by cases e⟩

/-- **A completing `take()` from the invariant**, both formulas' premises true,
each formula's invariant owed at the callback: the callee changes nothing and
the storage ends as it began, which `take_inv_storage` shows it must. -/
theorem take_completes_inv :
    holds (pos true false false) Locked.inv.fml ∧
      Premise Locked.takeKeepsF Locked.take (pos true false false) ∧
      Premise Locked.noLiquidationF Locked.take (pos true false false) ∧
      ∀ J, J = invJ ∨ J = topJ → ∃ o, ExecPM callers J (pos true false false) Locked.take (.ok o) ∧
        o.st.storage = lockedSt true false false := by
  have hi := (inv_iff (pos true false false) rfl).2 (.inl rfl)
  refine ⟨hi, ⟨_, _, rfl, hi⟩, ⟨_, _, rfl, by with_unfolding_all rfl⟩, fun J hJ => ?_⟩
  have hc : J.pay = true ∧ J.at (atCallback false) := by
    rcases hJ with rfl | rfl
    · exact ⟨rfl, inv_atCallback false []⟩
    · exact ⟨rfl, trivial⟩
  obtain ⟨o, h, e⟩ := take_completes (M := callers) hc.1 true false false true false hc.2 hc.2
    (CallerModel.allows_refl _ _ _)
  exact ⟨o, h, by rw [e]; rfl⟩

/-- **A completing `take()` from the invariant with a changed storage**, under the
any-caller model: the change is the callee's, which liquidates; `take()`'s own
writes cancel out.  The invariant holds after. -/
theorem take_any_changes_storage :
    Premise Locked.takeKeepsF Locked.take (pos true false false) ∧
      ∃ o, ExecPM .any invJ (pos true false false) Locked.take (.ok o) ∧
        o.st.storage ≠ (pos true false false).storage ∧ holds o.st Locked.inv.fml := by
  obtain ⟨o, h, e⟩ := take_completes (M := .any) (J := invJ) (nt := []) (sb := uintOfNat 0)
    rfl true false false true true (inv_atCallback false []) ((inv_iff _ rfl).2 (.inr rfl)) trivial
  refine ⟨take_completes_inv.2.1, o, h, ?_, ?_⟩ <;> rw [e]
  · exact fun e => by cases e
  · exact (inv_iff _ rfl).2 (.inl rfl)

/-- **A completing `take()` that changes the storage under the re-entrant
callers**: from an unhealthy position, which `Locked.noLiquidationF` admits and
the invariant does not. -/
theorem take_top_changes_storage :
    Premise Locked.noLiquidationF Locked.take (pos false false false) ∧
      ¬ holds (pos false false false) Locked.inv.fml ∧
      ∃ o, ExecPM callers topJ (pos false false false) Locked.take (.ok o) ∧
        o.st.storage = lockedSt true false false ∧
        o.st.storage ≠ (pos false false false).storage := by
  obtain ⟨o, h, e⟩ := take_completes (M := callers) (J := topJ) rfl false false false true false
    trivial trivial (CallerModel.allows_refl _ _ _)
  refine ⟨⟨_, _, rfl, by with_unfolding_all rfl⟩, not_inv_unhealthy false, o, h, ?_, ?_⟩ <;> rw [e]
  · rfl
  · exact fun e => by cases e

/-- **A completing `liquidate()`**: from an unhealthy, unlocked position, under
every caller model, it liquidates.  The invariant is false there
(`not_inv_unhealthy`), as `liquidate_inv_reverts` shows it must be. -/
theorem liquidate_completes (M : CallerModel Locked) (J : StateInv Locked) (nt : Ledger) :
    ∃ o, ExecPM M J (pos false false false nt) Locked.liquidate (.ok o) ∧
      o.st = pos false false true nt ∧ o.st.storage ≠ (pos false false false nt).storage :=
  ⟨_, stepRun (pos false false false nt) ⟨pos false false false nt, prefix_refl _⟩ rfl rfl <|
    stepRun (pos false false false nt) ⟨pos false false false nt, prefix_refl _⟩ rfl rfl <|
    stepRun (pos false false false nt) ⟨pos false false true nt, prefix_refl _⟩ rfl rfl .nil,
    by with_unfolding_all rfl, fun e => by cases e⟩

/-! ## Callbacks that the lock turns away -/

/-- A callback of `f` from `g` that reverts: `Reentry.Call`'s transaction and
frame, with a reverting run. -/
def RevertedCall {C : Contract} (R : Reentry C) (J : StateInv C) (f : R.Entry)
    (g : State C []) : Prop :=
  ∃ tx : TTx, tx.selfAddress = g.tx.selfAddress ∧ tx.msgValue.1 = 0 ∧
    ExecP J (Reentry.frame g tx) (R.body f) (.halt .revert)

/-- What a callee did from `g`, the last call first: each entry it called back,
`true` for a call that completed as the lock let it, `false` for one that
reverted and so changed nothing. -/
inductive Trace {C : Contract} (R : Reentry C) (J : StateInv C) (g : State C []) :
    List (R.Entry × Bool) → State C [] → Prop where
  | nil : Trace R J g [] g
  | reverts {log : List (R.Entry × Bool)} {g' : State C []} {f : R.Entry} :
      Trace R J g log g' → RevertedCall R J f g' → Trace R J g ((f, false) :: log) g'
  | completes {log : List (R.Entry × Bool)} {g' g'' : State C []} {f : R.Entry} :
      Trace R J g log g' → (R.guarded f = false ∨ ¬ R.held g'.storage) → R.Call J f g' g'' →
        Trace R J g ((f, true) :: log) g''

/-- What a traced callee leaves, the caller model allows. -/
theorem Trace.reach {C : Contract} {R : Reentry C} {J : StateInv C} {g g' : State C []}
    {log : List (R.Entry × Bool)} (h : Trace R J g log g') : R.Reach J g g' := by
  induction h with
  | nil => exact .refl _
  | reverts _ _ ih => exact ih
  | completes _ hl hc ih => exact .tail ih ⟨_, hl, hc⟩

/-- **While the lock is held, a call into either entry reverts**, whatever its
transaction; `Locked.guards` says that no such call completes. -/
theorem locked_call_reverts {J : StateInv Locked} {g : State Locked []}
    (hh : Locked.entries.held g.storage) (f : Entry) (tx : TTx) :
    ExecP J (Reentry.frame g tx) (Locked.entries.body f) (.halt .revert) := by
  obtain ⟨h, l, q, hs⟩ := storage_eq g.storage
  obtain ⟨st, H, heap, env, net, sb, tx₀⟩ := g
  cases hs
  cases (held_iff h l q).1 hh
  cases f with
  | take => exact .halt (ExecS.det rfl)
  | liquidate => cases h <;> exact ExecP.of_run (P := Locked.liquidate) rfl

/-- **`take()` completes with a callee that calls both entries back**: from the
callback's state the callee tries `liquidate()` and then `take()`, the lock
reverts both, and `take()` completes from the state `g` this leaves.  The run
itself, which knows completed callbacks only, does not record the attempts. -/
theorem take_with_reverted_callbacks :
    ∃ g, Trace Locked.entries invJ (atCallback false) [(.take, false), (.liquidate, false)] g ∧
      ∃ o, ExecPM callers invJ (pos true false false) Locked.take (.ok o) ∧
        o.st = g.havoc (lockedSt true false false) g.net g.selfBalance := by
  have hr (f : Entry) : RevertedCall Locked.entries invJ f (atCallback false) :=
    ⟨{}, rfl, rfl, locked_call_reverts ((held_iff false true false).2 rfl) f {}⟩
  have ht := Trace.reverts (.reverts .nil (hr .liquidate)) (hr .take)
  exact ⟨_, ht, take_completes rfl true false false true false (inv_atCallback false [])
    (inv_atCallback false []) ht.reach⟩

/-- **The lock is the reason**: at the callback's state with only the lock
cleared, either entry can be called back, completes and changes the storage;
with the lock held (`Locked.guards`) neither completes. -/
theorem unlocked_call_completes (f : Entry) :
    (∃ g', Locked.entries.Call invJ f
        ((atCallback false).havoc (lockedSt false false false) (atCallback false).net) g' ∧
      g'.storage ≠ lockedSt false false false) ∧
    ∀ g', ¬ Locked.entries.Call invJ f (atCallback false) g' := by
  refine ⟨?_, fun g' => Locked.guards _ f rfl _ g' ((held_iff false true false).2 rfl)⟩
  cases f with
  | take =>
    obtain ⟨o, h, e⟩ := take_completes (M := .any) (J := invJ) (nt₀ := (atCallback false).net)
      rfl false false false true false (inv_atCallback _ _) (inv_atCallback _ _)
      (CallerModel.allows_refl _ _ _)
    refine ⟨_, ⟨(pos false false false).tx, o, rfl, rfl, ExecPM.toExecP h, rfl⟩, ?_⟩
    rw [e]
    exact fun e => by cases e
  | liquidate =>
    obtain ⟨o, h, -, hs⟩ := liquidate_completes .any invJ (atCallback false).net
    exact ⟨_, ⟨(pos false false false).tx, o, rfl, rfl, ExecPM.toExecP h, rfl⟩, hs⟩

/-! ## One lock test removed -/

/-- The locked position's slots, for the contract whose `liquidate()` does not
test the lock. -/
def HalfLocked : Contract := contract!{ bool healthy; bool locked; bool liquidated; }

section HalfLockedSec

local instance : InContract := ⟨HalfLocked⟩

open scoped Scoped

/-- `Locked.take`, unchanged. -/
def HalfLocked.take : Prog HalfLocked [] [] :=
  sol{ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
    healthy = true; locked = false; }

/-- `Locked.liquidate` without `require(!locked)`. -/
def HalfLocked.liquidate : Prog HalfLocked [] [] :=
  sol{ require(!healthy); liquidated = true; }

/-- The re-entrant callers; `guarded` says which entries are listed as guarded. -/
def HalfLocked.entries (guarded : Entry → Bool) : Reentry HalfLocked where
  Entry := Entry
  body
    | .take => HalfLocked.take
    | .liquidate => HalfLocked.liquidate
  guarded := guarded
  held := fun st =>
    holds ({ storage := st, H := [], heap := Heap.empty, env := () } : State HalfLocked [])
      dl!{ locked == true }

/-- `Locked.noLiquidationF` for this contract, about `HalfLocked.take`. -/
def HalfLocked.noLiquidationF : Fml HalfLocked [] := dl!{
  liquidated == false →
    [ require(!locked); locked = true; healthy = false; payable(msg.sender).transfer(0);
      healthy = true; locked = false; ]
      liquidated == false }

theorem HalfLocked.noLiquidationF_body :
    ∃ a φ, HalfLocked.noLiquidationF = .imp a (.modal .box HalfLocked.take .nil φ) := ⟨_, _, rfl⟩

end HalfLockedSec

/-- Only `take()` tests the lock. -/
def takeOnly (f : Entry) : Bool := f == .take

/-- `HalfLocked`'s position, called as `pos` is. -/
def halfPos (h l q : Bool) : State HalfLocked [] :=
  { storage := .cons (.prim h) (.cons (.prim l) (.cons (.prim q) .nil)), H := [],
    heap := Heap.empty, env := (), tx := { msgSender := uintOfNat 1 } }

/-- The state `HalfLocked.take` gives its callee, `liquidated` as given. -/
def halfAtCallback (q : Bool) : State HalfLocked [] := (halfPos false true q).pay (uintOfNat 1) 0

/-- Without its lock test, `liquidate()` completes while the lock is held. -/
theorem half_call (g : Entry → Bool) (J : StateInv HalfLocked) :
    (HalfLocked.entries g).held (halfAtCallback false).storage ∧
      (HalfLocked.entries g).Call J .liquidate (halfAtCallback false) (halfAtCallback true) :=
  ⟨by with_unfolding_all exact rfl, {}, _, rfl, rfl, ExecP.of_run rfl, by with_unfolding_all rfl⟩

/-- **The lock's claims fail**: `Guards` if `liquidate()` is still listed as
guarded, and that calls into the entries leave a locked position unchanged
(`Locked.guards` and `Locked.reachAny_eq` for `Locked`). -/
theorem half_lock_fails (J : StateInv HalfLocked) :
    (¬ (HalfLocked.entries fun _ => true).Guards J) ∧
      ∀ g, ∃ σ σ', (HalfLocked.entries g).held σ.storage ∧
        (HalfLocked.entries g).ReachAny J σ σ' ∧ σ' ≠ σ :=
  ⟨fun h => h .liquidate rfl _ _ (half_call _ J).1 (half_call _ J).2, fun g =>
    ⟨_, _, (half_call g J).1, .tail (.refl _) ⟨_, (half_call g J).2⟩,
      fun e => by have e := congrArg State.storage e; cases e⟩⟩

/-- `take()` completes with the position liquidated by its callee. -/
theorem half_take_liquidated : ∃ o,
    ExecPM (.nonReentrant (HalfLocked.entries takeOnly)) (Invariant.top.fml.stateInv true)
      (halfPos true false false) HalfLocked.take (.ok o) ∧
      o.st.storage = (halfPos true false true).storage :=
  ⟨_, stepRun (halfPos true false false) ⟨halfPos true false false, prefix_refl _⟩ rfl rfl <|
    stepRun (halfPos true false false) ⟨halfPos true true false, prefix_refl _⟩ rfl rfl <|
    stepRun (halfPos true true false) ⟨halfPos false true false, prefix_refl _⟩ rfl rfl <|
    step (.transferResume (σ := halfPos false true false)
      (o₁ := ⟨halfAtCallback false, prefix_refl _⟩) (st := (halfAtCallback true).storage)
      (nt := (halfAtCallback true).net) (sb := (halfAtCallback true).selfBalance) rfl
      (by with_unfolding_all rfl) trivial trivial
      (.tail (.refl _) ⟨.liquidate, .inl rfl, (half_call _ _).2⟩)) <|
    stepRun _ _ rfl rfl <| stepRun _ _ rfl rfl .nil,
    by with_unfolding_all rfl⟩

/-- **The claim fails**: a position not liquidated before `take()` is liquidated
during it by a re-entrant `liquidate()`, the lock held.  `liquidate()` is listed as
unguarded, as its body is; `half_lock_fails` refutes the listing as guarded. -/
theorem half_noLiquidation_fails :
    ¬ ValidM (.nonReentrant (HalfLocked.entries takeOnly)) (.withCallback .top)
      HalfLocked.noLiquidationF := by
  intro h
  obtain ⟨⟨⟨st, _, _, _, _, _, _⟩, _⟩, r, e⟩ := half_take_liquidated
  cases e
  have post := h (halfPos true false false) (by with_unfolding_all rfl) _ r _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at post
  exact absurd post (by with_unfolding_all exact fun e => nomatch e)

/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.liquidate_inv_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms liquidate_inv_reverts
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.take_inv_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_inv_storage
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.inv_contingent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inv_contingent
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.take_runs_through_callback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_runs_through_callback
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.take_completes_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_completes_inv
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.take_any_changes_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_any_changes_storage
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.take_top_changes_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_top_changes_storage
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.liquidate_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms liquidate_completes
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.take_with_reverted_callbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms take_with_reverted_callbacks
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.unlocked_call_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unlocked_call_completes
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.half_lock_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms half_lock_fails
/-- info: 'Solidity.Examples.NonVacuity.ReentrancyShowcase.half_noLiquidation_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms half_noLiquidation_fails

end Solidity.Examples.NonVacuity.ReentrancyShowcase
