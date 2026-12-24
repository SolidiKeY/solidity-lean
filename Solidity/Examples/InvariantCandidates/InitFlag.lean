import Solidity.Goals.InvariantCandidatesFiltered
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Close

/-!
# Filtering implications between the flags of an initialisable contract

`init()` may run once: it requires `!ready`, sets `limit` and then `ready`.
`stop()` requires `ready`; `resume()` clears `stopped`.

| | candidate | |
|---|---|---|
| 0 | `ready → limit ≠ 0` | kept |
| 1 | `stopped → ready` | kept |
| 2 | `¬ready → limit = 0` | kept |
| 3 | `¬ready` | dropped in round 1, by `init()` |
| 4 | `¬stopped` | dropped in round 2, by `stop()` |

Candidate 4 outlives round 1 because candidate 3 is still assumed there, and
under it the `require` of `stop()` fails.

* `kept_three`: the kernel evaluates the filter; `most`: no other oracle keeps
  candidate 3 or 4.
* `kept_inductive`: from the goal `invariantCandidatesFiltered`, the kept
  conjunction is inductive.
* `init_breaks`, `stop_breaks`: the runs that break candidates 3 and 4.
* `stopped_limit`: in every storage a deployment and calls can reach,
  `stopped → limit ≠ 0`.
* `claim_dropped`, `claim_not_inductive`: that claim is not inductive on its own:
  `stop()` breaks it from `ready`, `limit = 0`, a storage that candidate 0
  excludes (`gap_unreachable`).
-/

namespace Solidity.Examples.InvariantCandidates.InitFlag

open Solidity Solidity.Houdini
open scoped Solidity.Scoped

def C : Contract := contract!{
  bool ready; bool stopped; uint limit;
  constructor() { ready = false; stopped = false; limit = 0; }
  function init() public { require(!ready); limit = 7; ready = true; }
  function stop() public { require(ready); stopped = true; }
  function resume() public { stopped = false; }
}

def S : System C := houdiniSites[C](fun _ => [])

example : S = {
  entries := [{ name := "constructor", prog := sol[C]{ constructor(); } }],
  steps := [{ name := "init", prog := sol[C]{ init(); } },
            { name := "stop", prog := sol[C]{ stop(); } },
            { name := "resume", prog := sol[C]{ resume(); } }] } := by rfl

example : S.steps.map (·.name) = C.funs.map (·.1) := by decide +kernel

/-! ## The candidates -/

/-- The flag `r` is set. -/
def flag (r : String) (h : C.rootType r = some (.prim .bool) := by rfl) : Spec C [] :=
  .eq (.app2 .find (.app0 .storage) (.app0 (.root r h))) (Tm.lit (p := .bool) true)

def limitZero : Spec C [] :=
  .eq (.app2 .find (.app0 .storage) (.app0 (.root "limit" rfl)))
    (Tm.lit (p := .uint) ⟨0, by decide⟩)

def cs : List (Spec C []) :=
  [.imp (flag "ready") (.not limitZero),
   .imp (flag "stopped") (flag "ready"),
   .imp (.not (flag "ready")) limitZero,
   .not (flag "ready"),
   .not (flag "stopped")]

/-! ## The oracle -/

section Widen

variable {C : Contract} {S : System C} {cs : List (Spec C [])}

theorem sat_conj {σ : State C []} : ∀ {ks : List Nat},
    Spec.sat σ (conjAt cs ks) ↔ ∀ i ∈ ks, Spec.sat σ (cand cs i)
  | [] => by simp [conjAt, conj, Spec.sat]
  | [i] => by simp [conjAt, conj]
  | i :: j :: ks => by
    have := sat_conj (σ := σ) (ks := j :: ks)
    simp only [conjAt, List.map, conj, Spec.sat, List.forall_mem_cons] at this ⊢
    rw [this]

/-- `o` is `d`, up to more assumed candidates. -/
def covers : Ob → Ob → Bool
  | .establish s i, .establish s' i' => s == s' && i == i'
  | .preserve s ks i, .preserve s' ks' i' => s == s' && i == i' && ks.all ks'.contains
  | _, _ => false

theorem covers_valid : ∀ {d o : Ob}, covers d o = true →
    Spec.Valid (d.spec S cs) → Spec.Valid (o.spec S cs)
  | .establish _ _, .establish _ _, hc, h => by
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact h
  | .preserve _ _ _, .preserve _ _ _, hc, h => by
    simp only [covers, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hc
    obtain ⟨⟨rfl, rfl⟩, hks⟩ := hc
    exact fun σ hp => h σ ⟨hp.1, sat_conj.2 fun i hi => sat_conj.1 hp.2 i (hks i hi)⟩
  | .establish _ _, .preserve _ _ _, hc, _ | .preserve _ _ _, .establish _ _, hc, _ => by
    simp [covers] at hc

/-- A table of derived obligations, each also used under more assumptions. -/
def widened (ds : List Ob) (h : ∀ d ∈ ds, Proves C .all [] .nil (d.spec S cs).toFml) :
    Oracle Spec.Valid S cs where
  check o := ds.any (covers · o)
  sound o ho := by
    obtain ⟨d, hd, hc⟩ := List.any_eq_true.1 ho
    exact covers_valid hc (Proves.valid (h d hd))

end Widen

macro "init_flag_obligation" : tactic => `(tactic| (
  simp only [Ob.spec, S, cs, cand, conjAt, conj, List.map, List.getD, Site.establishes,
    Site.preserves, flag, limitZero, Spec.toFml]
  sol_prove
  all_goals sol_leaf
  all_goals sol_close))

/-- What the walk leaves open for the constructor and `init()`. -/
def initObs : List Ob :=
  [.establish 0 2, .preserve 0 [0, 1, 2] 1, .preserve 0 [0, 1, 2] 2, .preserve 0 [0, 1, 2] 4]

/-- For `stop()`; the last two hold because its `require` fails under candidate 3. -/
def stopObs : List Ob :=
  [.preserve 1 [0, 1, 2] 0, .preserve 1 [0, 1, 2] 1, .preserve 1 [0, 1, 2] 2,
   .preserve 1 [0, 1, 2, 3, 4] 3, .preserve 1 [0, 1, 2, 3, 4] 4]

/-- For `resume()`. -/
def resumeObs : List Ob :=
  [.preserve 2 [0, 1, 2] 0, .preserve 2 [0, 1, 2] 2, .preserve 2 [0, 1, 2, 3, 4] 3]

theorem init_derived : ∀ o ∈ initObs, Proves C .all [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [initObs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> init_flag_obligation

theorem stop_derived : ∀ o ∈ stopObs, Proves C .all [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [stopObs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> init_flag_obligation

theorem resume_derived : ∀ o ∈ resumeObs, Proves C .all [] .nil (o.spec S cs).toFml := by
  intro o ho
  simp only [resumeObs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;> init_flag_obligation

/-- A derived obligation, or the walk: in this order the walk runs only on what
the tables do not cover. -/
def O : Oracle Spec.Valid S cs :=
  (((widened initObs init_derived).or (widened stopObs stop_derived)).or
    (widened resumeObs resume_derived)).or (Oracle.walk (.plain .all 4000) S cs)

/-! ## The filter, round by round -/

/-- The walk alone leaves an obligation of each kept candidate open. -/
example : failures (Oracle.walk (.plain .all 4000) S cs) [0, 1, 2] =
    [.preserve 1 [0, 1, 2] 0, .preserve 0 [0, 1, 2] 1, .establish 0 2] := by decide +kernel

example : failures O [0, 1, 2, 3, 4] = [.preserve 0 [0, 1, 2, 3, 4] 3] := by decide +kernel
example : failures O [0, 1, 2, 4] = [.preserve 1 [0, 1, 2, 4] 4] := by decide +kernel
example : failures O [0, 1, 2] = [] := by decide +kernel

theorem kept_three : filter O 3 = some [0, 1, 2] := by decide +kernel

/-- **The kept conjunction is inductive**, from the goal. -/
theorem kept_inductive :
    Inductive Spec.Valid S (.and (.imp (flag "ready") (.not limitZero))
      (.and (.imp (flag "stopped") (flag "ready")) (.imp (.not (flag "ready")) limitZero))) :=
  have goal : Goals.invariantCandidatesFiltered := invariant_candidates_filtered
  (goal.1 C S cs O 3 [0, 1, 2] kept_three (List.cons_ne_nil _ _)).2

/-! ## Runs -/

def store (ready stopped : Bool) (limit : Nat) : Storage C :=
  .cons (.prim ready) (.cons (.prim stopped) (.cons (.prim (uintOfNat limit)) .nil))

/-- `s` run from the storage `st` ends in the storage `st'`. -/
def Runs (s : Site C) (st st' : Storage C) : Prop :=
  (Prog.run (State.ofStorage st) s.prog).map (·.st.storage) = .ok st'

theorem at_ready {r s : Bool} {n : Nat} :
    Spec.sat (State.ofStorage (store r s n)) (flag "ready") ↔ r = true := by
  constructor
  · rintro ⟨v, h1, h2⟩; exact Option.some.inj (h1.trans h2.symm)
  · rintro rfl; exact ⟨true, by with_unfolding_all rfl, rfl⟩

theorem at_stopped {r s : Bool} {n : Nat} :
    Spec.sat (State.ofStorage (store r s n)) (flag "stopped") ↔ s = true := by
  constructor
  · rintro ⟨v, h1, h2⟩; exact Option.some.inj (h1.trans h2.symm)
  · rintro rfl; exact ⟨true, by with_unfolding_all rfl, rfl⟩

theorem at_limit {r s : Bool} {n : Nat} :
    Spec.sat (State.ofStorage (store r s n)) limitZero ↔ uintOfNat n = uintOfNat 0 := by
  constructor
  · rintro ⟨v, h1, h2⟩; exact Option.some.inj (h1.trans h2.symm)
  · intro h; exact ⟨uintOfNat 0, congrArg some h, rfl⟩

/-- The claim of the example. -/
def claim : Spec C [] := .imp (flag "stopped") (.not limitZero)

/-- Evaluate candidates at concrete storages. -/
macro "at_store" : tactic => `(tactic| (
  simp only [conjAt, conj, List.map, cand, cs, claim, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.forall_mem_cons, Spec.sat, at_ready,
    at_stopped, at_limit]
  decide))

theorem deploy_run : Runs (S.entries.getD 0 default) (Storage.init C) (store false false 0) := by
  with_unfolding_all rfl

/-- **`init()` breaks candidate 3**: from the deployed storage, where every
candidate holds, it returns to one where candidate 3 fails. -/
theorem init_breaks : Runs (S.steps.getD 0 default) (store false false 0) (store true false 7) ∧
    Spec.sat (State.ofStorage (store false false 0)) (conjAt cs [0, 1, 2, 3, 4]) ∧
    ¬ Spec.sat (State.ofStorage (store true false 7)) (cand cs 3) :=
  ⟨by with_unfolding_all rfl, by at_store, by at_store⟩

/-- **`stop()` breaks candidate 4**: it runs next, from a storage where the
candidates of round 2 hold. -/
theorem stop_breaks : Runs (S.steps.getD 1 default) (store true false 7) (store true true 7) ∧
    Spec.sat (State.ofStorage (store true false 7)) (conjAt cs [0, 1, 2, 4]) ∧
    ¬ Spec.sat (State.ofStorage (store true true 7)) (cand cs 4) :=
  ⟨by with_unfolding_all rfl, by at_store, by at_store⟩

/-- The storages of a deployed contract: the constructor from the default
storage, then calls that return, each in any state with the current storage. -/
inductive Reach : Storage C → Prop
  | deploy {σ : State C []} {s} {o} : σ.storage = Storage.init C → s ∈ S.entries →
      Prog.run σ s.prog = .ok o → Reach o.st.storage
  | call {σ : State C []} {s} {o} : Reach σ.storage → s ∈ S.steps →
      Prog.run σ s.prog = .ok o → Reach o.st.storage

theorem Runs.out {s : Site C} {st st' : Storage C} (h : Runs s st st') :
    ∃ o, Prog.run (State.ofStorage st) s.prog = .ok o ∧ o.st.storage = st' := by
  unfold Runs at h
  cases hr : Prog.run (State.ofStorage st) s.prog with
  | error e => simp [hr, Except.map] at h
  | ok o => exact ⟨o, rfl, by simpa [hr, Except.map] using h⟩

/-- Both storages the breaking runs end in are reached. -/
theorem breaks_reached : Reach (store true false 7) ∧ Reach (store true true 7) := by
  obtain ⟨_, h, e⟩ := deploy_run.out
  have r0 := e ▸ Reach.deploy (σ := State.ofStorage _) rfl (.head _) h
  obtain ⟨_, h, e⟩ := init_breaks.1.out
  have r1 := e ▸ Reach.call (σ := State.ofStorage _) r0 (.head _) h
  obtain ⟨_, h, e⟩ := stop_breaks.1.out
  exact ⟨r1, e ▸ Reach.call (σ := State.ofStorage _) r1 (.tail _ (.head _)) h⟩

/-- A site's box, read at a run that returns. -/
theorem site_sat {s : Site C} (hs : s ∈ S.entries ++ S.steps) {J φ : Spec C []} {σ : State C []}
    {o} (hr : Prog.run σ s.prog = .ok o) (hJ : Spec.sat σ J)
    (h : Spec.Valid (s.preserves J φ)) : Spec.sat o.st φ := by
  have hp : s.pre = .tt := by
    simp only [S, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> rfl
  have := h σ ⟨hp ▸ trivial, hJ⟩
  simpa only [Spec.sat, hr] using this

theorem cand_storage (σ : State C []) (i : Nat) :
    Spec.sat σ (cand cs i) ↔ Spec.sat (State.ofStorage σ.storage) (cand cs i) :=
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => Iff.rfl

/-- An inductive list of candidates holds in every reached storage. -/
theorem reach_sat {ks : List Nat} (hJ : Inductive Spec.Valid S (conjAt cs ks)) {st : Storage C}
    (h : Reach st) : ∀ i ∈ ks, Spec.sat (State.ofStorage st) (cand cs i) := by
  induction h with
  | @deploy σ s o _ hs hr =>
    intro i hi
    have hv : Spec.Valid (s.preserves .tt (conjAt cs ks)) := fun τ hp => hJ.1 s hs τ hp.1
    exact (cand_storage _ i).1
      (sat_conj.1 (site_sat (J := .tt) (List.mem_append_left _ hs) hr trivial hv) i hi)
  | @call σ s o _ hs hr ih =>
    intro i hi
    exact (cand_storage _ i).1 (sat_conj.1 (site_sat (List.mem_append_right _ hs) hr
      (sat_conj.2 fun j hj => (cand_storage σ j).2 (ih j hj)) (hJ.2 s hs)) i hi)

/-- **No oracle keeps candidate 3 or 4.** -/
theorem most (O' : Oracle Spec.Valid S cs) {n : Nat} {ks : List Nat}
    (h : filter O' n = some ks) : ∀ i ∈ ks, i ∈ [0, 1, 2] := by
  obtain ⟨hlt, hJ⟩ := filter_sound (fun _ _ _ _ => sat_boxAnd) O' h
  intro i hi
  have hi5 : i < 5 := hlt i hi
  match i with
  | 0 | 1 | 2 => decide
  | 3 => exact (init_breaks.2.2 (reach_sat hJ breaks_reached.1 3 hi)).elim
  | 4 => exact (stop_breaks.2.2 (reach_sat hJ breaks_reached.2 4 hi)).elim

/-! ## The claim -/

/-- **Whenever the contract is stopped, `limit` is not `0`**, from the kept conjunction. -/
theorem stopped_limit (σ : State C []) (h : Reach σ.storage) : Spec.sat σ claim := by
  have H := reach_sat (ks := [0, 1, 2]) kept_inductive h
  exact fun hs => H 0 (by decide) (H 1 (by decide) hs)

/-- `ready` with `limit = 0` is not reached: candidate 0 excludes it. -/
theorem gap_unreachable : ¬ Reach (store true false 0) := fun h =>
  absurd (reach_sat (ks := [0, 1, 2]) kept_inductive h 0 (by decide)) (by at_store)

/-- From that storage, where the claim holds, `stop()` breaks the claim. -/
theorem claim_breaks : Runs (S.steps.getD 1 default) (store true false 0) (store true true 0) ∧
    Spec.sat (State.ofStorage (store true false 0)) claim ∧
    ¬ Spec.sat (State.ofStorage (store true true 0)) claim :=
  ⟨by with_unfolding_all rfl, by at_store, by at_store⟩

/-- **The claim alone is not inductive.** -/
theorem claim_not_inductive : ¬ Inductive Spec.Valid S claim := fun h => by
  obtain ⟨o, hr, e⟩ := claim_breaks.1.out
  have H : Spec.sat (State.ofStorage o.st.storage) claim :=
    site_sat (List.mem_append_right _ (.tail _ (.head _))) hr claim_breaks.2.1
      (h.2 _ (.tail _ (.head _)))
  exact claim_breaks.2.2 (e ▸ H)

def claimOracle : Oracle Spec.Valid S [claim] := Oracle.walk (.plain .all 4000) S [claim]

example : failures claimOracle [0] = [.preserve 1 [0] 0] := by decide +kernel

/-- As the only candidate the claim is dropped. -/
theorem claim_dropped : filter claimOracle 2 = some [] := by decide +kernel

/-- **No oracle keeps the claim alone.** -/
theorem claim_never_kept (O' : Oracle Spec.Valid S [claim]) (n : Nat) :
    filter O' n ≠ some [0] := fun h =>
  claim_not_inductive (filter_sound (fun _ _ _ _ => sat_boxAnd) O' h).2

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.kept_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kept_three

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.kept_inductive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms kept_inductive

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.init_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_breaks

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.stop_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stop_breaks

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.breaks_reached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms breaks_reached

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.most' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms most

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.stopped_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms stopped_limit

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.gap_unreachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms gap_unreachable

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.claim_not_inductive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms claim_not_inductive

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.claim_dropped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms claim_dropped

/-- info: 'Solidity.Examples.InvariantCandidates.InitFlag.claim_never_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms claim_never_kept

end Solidity.Examples.InvariantCandidates.InitFlag
