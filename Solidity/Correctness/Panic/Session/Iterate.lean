import Solidity.Correctness.IntrinsicSession.Laws.Common

/-!
# Iterating a session step

The iteration of a session over any deployment and any one-action step, and what holds of it
whatever they are. `Session/Step.lean` has the panic-carrying ones.

`iterate k` is the run through `k` actions together with the world it stands at, none once the
session has ended or stopped. `Semantics.IntrinsicSession.go` recurses on the first action;
this recursion is on the last one, so one more action is one more unfolding.
-/

namespace Solidity.Correctness.Panic.Session

open Solidity.Roadmap
open Solidity.Semantics.IntrinsicSession
open Solidity.ContractWorld (World)

variable {contracts : List Contract}

/-- `a` below `b` below `c`. -/
theorem _root_.Solidity.Semantics.IntrinsicSession.Run.Le.trans {a b c : Run contracts}
    (ab : a.Le b) (bc : b.Le c) : a.Le c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.trans bc.2.2⟩

/-- A run and the boundary world it stands at, none when it ended or stopped. -/
structure Reached (contracts : List Contract) where
  run : Run contracts
  here : Option (World (catalog contracts))

/-- The run `ρ` with one more step: its events and world, or the end when it stops. -/
def extend (ρ : Run contracts) (s : StepOut (catalog contracts)) : Reached contracts :=
  if s.stops then ⟨⟨⟨ρ.pfx.events, none⟩, ρ.worlds, ρ.frames ++ s.frames⟩, none⟩
  else ⟨⟨⟨ρ.pfx.events ++ s.events, none⟩, ρ.worlds ++ [s.world], ρ.frames ++ s.frames⟩,
    some s.world⟩

/-- A one-action step, as `Semantics.IntrinsicSession.step`. -/
abbrev StepFn (contracts : List Contract) :=
  List Event → Nat → World (catalog contracts) → Action → StepOut (catalog contracts)

variable (e : SessionEnv) (step : StepFn contracts) (deploy : StepOut (catalog contracts))
  (start : SessionWorld contracts)

/-- The `n`-th action, if the session still stands at a boundary. -/
def advance (n : Nat) (ρ : Reached contracts) : Reached contracts :=
  match ρ.here with
  | none => ρ
  | some w =>
    let h := ρ.run.pfx.events
    match e.requests h n with
    | none => ⟨{ ρ.run with pfx := ⟨h, lastOutcome h⟩ }, none⟩
    | some a => extend ρ.run (step h n w a)

/-- **The session through `k` actions** from its start: a boundary world, or the deployment. -/
def iterate : Nat → Reached contracts
  | 0 => match start with
    | .boundary w => ⟨⟨⟨[], none⟩, [], []⟩, some w⟩
    | .fresh => extend ⟨⟨[], none⟩, [], []⟩ deploy
  | k + 1 => advance e step k (iterate k)

variable {e step deploy start} {k n m : Nat} {h : List Event} {w : World (catalog contracts)}
  {a : Action}

/-- The session stands at `w` after `n` actions with the history `h`. -/
def At (e : SessionEnv) (step : StepFn contracts) (deploy : StepOut (catalog contracts))
    (start : SessionWorld contracts) (h : List Event) (n : Nat) (w : World (catalog contracts)) :
    Prop :=
  (iterate e step deploy start n).here = some w ∧ (iterate e step deploy start n).run.pfx.events = h

theorem extend_final (ρ : Run contracts) (s : StepOut (catalog contracts)) :
    (extend ρ s).run.pfx.final = none := by unfold extend; split <;> rfl

/-- A final observation is the last outcome shown, and a session at a boundary has none. -/
theorem iterate_final (k : Nat) : let ρ := iterate e step deploy start k
    (ρ.run.pfx.final = none ∨ ρ.run.pfx.final = lastOutcome ρ.run.pfx.events) ∧
      (ρ.here ≠ none → ρ.run.pfx.final = none) := by
  induction k with
  | zero =>
    unfold iterate
    split <;> simp [extend_final]
  | succ k ih =>
    simp only [iterate, advance]
    split
    · exact ih
    · split <;> simp [extend_final]

theorem extend_le {ρ : Run contracts} (open_ : ρ.pfx.final = none)
    (s : StepOut (catalog contracts)) : ρ.Le (extend ρ s).run := by
  unfold extend
  split
  · exact ⟨⟨List.prefix_refl _, .inl open_⟩, List.prefix_refl _, List.prefix_append _ _⟩
  · exact ⟨⟨List.prefix_append _ _, .inl open_⟩, List.prefix_append _ _, List.prefix_append _ _⟩

/-- **More actions extend the run** in its prefix, worlds and frames. -/
theorem iterate_mono (le : k ≤ m) :
    (iterate e step deploy start k).run.Le (iterate e step deploy start m).run := by
  induction le with
  | refl => exact Run.Le.refl _
  | step _ ih =>
    refine ih.trans ?_
    rename_i m _
    have fin := (iterate_final (e := e) (step := step) (deploy := deploy) (start := start) m).2
    simp only [iterate, advance]
    split
    · exact Run.Le.refl _
    · rename_i here
      have fin := fin (by rw [here]; exact Option.some_ne_none _)
      split
      · exact ⟨⟨List.prefix_refl _, .inl fin⟩, List.prefix_refl _, List.prefix_refl _⟩
      · exact extend_le fin _

/-- An ended or stopped session stays as it is. -/
theorem iterate_ended (ended : (iterate e step deploy start k).here = none) (le : k ≤ m) :
    iterate e step deploy start m = iterate e step deploy start k := by
  induction le with
  | refl => rfl
  | step _ ih => rw [iterate, ih, advance, ended]

/-- What holds of the events of the deployment and of every step holds of all events. -/
theorem iterate_events {P : Event → Prop} (dep : ∀ x ∈ deploy.events, P x)
    (steps : ∀ h n w a, ∀ x ∈ (step h n w a).events, P x) :
    ∀ k, ∀ x ∈ (iterate e step deploy start k).run.pfx.events, P x := by
  have ext : ∀ (ρ : Run contracts) s, (∀ x ∈ ρ.pfx.events, P x) →
      (∀ x ∈ s.events, P x) → ∀ x ∈ (extend ρ s).run.pfx.events, P x := by
    intro ρ s hρ hs
    unfold extend
    split
    · exact hρ
    · exact fun x mem => (List.mem_append.1 mem).elim (hρ x) (hs x)
  intro k
  induction k with
  | zero =>
    unfold iterate
    split
    · exact fun _ mem => nomatch mem
    · exact ext _ _ (fun _ mem => nomatch mem) dep
  | succ k ih =>
    simp only [iterate, advance]
    split
    · exact ih
    · split
      · exact ih
      · exact ext _ _ ih (steps _ _ _ _)

/-- Every world listed is one the session stood at. -/
theorem iterate_listed : ∀ k, ∀ w ∈ (iterate e step deploy start k).run.worlds,
    ∃ n, n ≤ k ∧ (iterate e step deploy start n).here = some w := by
  have ext : ∀ (ρ : Run contracts) s, ∀ w ∈ (extend ρ s).run.worlds,
      w ∈ ρ.worlds ∨ (extend ρ s).here = some w := by
    intro ρ s w
    unfold extend
    split
    · exact .inl
    · exact fun mem => (List.mem_append.1 mem).imp_right fun one =>
        congrArg some (List.mem_singleton.1 one).symm
  intro k
  induction k with
  | zero =>
    intro w mem
    refine ⟨0, Nat.le_refl _, ?_⟩
    unfold iterate at mem ⊢
    split at mem
    · cases mem
    · exact (ext _ _ w mem).resolve_left fun no => nomatch no
  | succ k ih =>
    intro w mem
    have old := fun mem => (ih w mem).imp fun _ => And.imp_left (Nat.le_trans · (Nat.le_succ k))
    by_cases new : (iterate e step deploy start (k + 1)).here = some w
    · exact ⟨_, Nat.le_refl _, new⟩
    · simp only [iterate, advance] at mem new
      split at mem
      · exact old mem
      · split at mem
        · exact old mem
        · refine old ((ext _ _ w mem).resolve_right ?_)
          simp_all

/-! ## One action at a boundary -/

theorem At.succ (b : At e step deploy start h n w) (next : e.requests h n = some a) :
    iterate e step deploy start (n + 1) =
      extend (iterate e step deploy start n).run (step h n w a) := by
  obtain ⟨here, rfl⟩ := b
  simp only [iterate, advance, here, next]

/-- **A completed action** leads to the next boundary, whose world is listed. -/
theorem At.next (b : At e step deploy start h n w) (next : e.requests h n = some a)
    (completes : (step h n w a).stops = false) :
    At e step deploy start (h ++ (step h n w a).events) (n + 1) (step h n w a).world ∧
      (step h n w a).world ∈ (iterate e step deploy start (n + 1)).run.worlds := by
  unfold At
  rw [b.succ next, extend, completes]
  exact ⟨⟨rfl, by rw [← b.2]; rfl⟩, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩

/-- **An action that stops the session** leaves its history and worlds for good. -/
theorem At.stops (b : At e step deploy start h n w) (next : e.requests h n = some a)
    (stop : (step h n w a).stops = true) (lt : n < m) :
    let ρ := (iterate e step deploy start n).run
    iterate e step deploy start m =
      ⟨⟨⟨h, none⟩, ρ.worlds, ρ.frames ++ (step h n w a).frames⟩, none⟩ := by
  have eq := b.succ next
  rw [extend, stop, if_pos rfl, b.2] at eq
  rw [iterate_ended (by rw [eq]) lt, eq]

/-- **No further action**: the history is final, with its last outcome. -/
theorem At.idle (b : At e step deploy start h n w) (idle : e.requests h n = none) (lt : n < m) :
    iterate e step deploy start m =
      ⟨{ (iterate e step deploy start n).run with pfx := ⟨h, lastOutcome h⟩ }, none⟩ := by
  have eq : iterate e step deploy start (n + 1) = ⟨{ (iterate e step deploy start n).run with
      pfx := ⟨h, lastOutcome h⟩ }, none⟩ := by
    simp only [iterate, advance, b.1, b.2, idle]
  rw [iterate_ended (by rw [eq]) lt, eq]

/-- A boundary past the start is one action after an earlier one. -/
theorem At.pred (b : At e step deploy start h (n + 1) w) :
    ∃ h₀ w₀ a, At e step deploy start h₀ n w₀ ∧ e.requests h₀ n = some a ∧
      (step h₀ n w₀ a).stops = false ∧ h = h₀ ++ (step h₀ n w₀ a).events := by
  obtain ⟨here, rfl⟩ := b
  cases was : (iterate e step deploy start n).here with
  | none => simp [iterate, advance, was] at here
  | some w₀ =>
    cases next : e.requests (iterate e step deploy start n).run.pfx.events n with
    | none => simp [iterate, advance, was, next] at here
    | some a =>
      have eq := At.succ ⟨was, rfl⟩ next
      cases stop : (step _ n w₀ a).stops with
      | true => rw [eq, extend, stop] at here; cases here
      | false => exact ⟨_, w₀, a, ⟨was, rfl⟩, next, stop, by rw [eq, extend, stop]; rfl⟩

/-- **Two steps that agree wherever the first shows nothing** give the same session up to a
boundary with an empty history, if the deployment shows something. -/
theorem At.quiet {step' : StepFn contracts} {deploy' : StepOut (catalog contracts)}
    (shows : deploy.stops = false → deploy.events ≠ [])
    (same : ∀ n w a, (step [] n w a).stops = false → (step [] n w a).events = [] →
      step' [] n w a = step [] n w a) :
    ∀ {n w}, At e step deploy start [] n w →
      iterate e step' deploy' start n = iterate e step deploy start n
  | 0, w, b => by
    cases start with
    | boundary => rfl
    | fresh =>
      obtain ⟨here, events⟩ := b
      cases go : deploy.stops <;> simp only [iterate, extend, go] at here events
      · exact absurd events (shows go)
      · cases here
  | n + 1, w, b => by
    obtain ⟨h₀, w₀, a, b₀, next, go, eq⟩ := b.pred
    obtain ⟨rfl, silent⟩ := List.append_eq_nil_iff.1 eq.symm
    have ih := At.quiet (deploy' := deploy') shows same b₀
    rw [b₀.succ next, At.succ (step := step') (w := w₀) ⟨by rw [ih]; exact b₀.1,
      by rw [ih]; exact b₀.2⟩ next, ih, same n w₀ a go silent]

end Solidity.Correctness.Panic.Session
