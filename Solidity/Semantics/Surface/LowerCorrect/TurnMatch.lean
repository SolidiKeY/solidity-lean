import Solidity.Semantics.RunWk

/-!
# Two loops related turn by turn

Two loops on `TLoop`, `(body, c)` on states `α` and `(body', c')` on states
`β`, with a relation `R` between their states and `Q` between their outcomes.
When from `R`-related states one step of each either goes on in both, to
`R`-related states, or is done in both, with `Q`-related outcomes:

* after every number of turns both loops go on `R`-related or both are done
  `Q`-related (`TLoop.iterN_match`), so one is ever done iff the other is
  (`TLoop.done_iff_of_match`);
* their runs are `Q`-related, when `Q` relates divergence to divergence
  (`TLoop.run_match`).

`TLoop.run_rel` takes the hypotheses apart, for the condition, the body and
the exit, and `TLoop.run_map_eq` concludes that the outcomes are equal once
the final states are projected.  `TLoop.run_map` (`Semantics/RunWk.lean`) is
the case where `R` is the graph of a function.  The last section checks them
on a loop stopped by a three-way flag against one stopped by a Boolean.
-/

namespace Solidity

/-! ## Outcomes related -/

/-- Two outcomes related by `S`: `S`-related states, or the same halt. -/
def TRes.Rel {α β : Type} (S : α → β → Prop) : TRes α → TRes β → Prop
  | .ok a, .ok b => S a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- Outcomes whose states agree once projected are equal once projected. -/
theorem TRes.Rel.map_eq {α β γ : Type} {p : α → γ} {q : β → γ} {x : TRes α} {y : TRes β}
    (h : TRes.Rel (fun a b => p a = q b) x y) : x.map p = y.map q := by
  match x, y, h with
  | .ok _, .ok _, h => exact congrArg Except.ok h
  | .error _, .error _, h => exact congrArg Except.error h

namespace TLoop

variable {α β : Type} {body : α → TRes α} {c : α → TRes Bool} {body' : β → TRes β}
  {c' : β → TRes Bool} {R : α → β → Prop}

/-! ## Turns and runs -/

section Match

variable {Q : TRes α → TRes β → Prop}

/-- **Loops whose steps match, match after every number of turns**: both go
on, in `R`-related states, or both are done, with `Q`-related outcomes. -/
theorem iterN_match
    (hs : ∀ a b, R a b → Sum.LiftRel R Q (step body c a) (step body' c' b)) :
    (n : Nat) → {a : α} → {b : β} → R a b →
      Sum.LiftRel R Q (iterN body c n a) (iterN body' c' n b)
  | 0, _, _, h => .inl h
  | n + 1, a, b, h => by
    have h₁ := hs a b h
    simp only [iterN]
    revert h₁
    cases step body c a <;> cases step body' c' b <;> intro h₁ <;> cases h₁
    · exact iterN_match hs n ‹_›
    · exact .inr ‹_›

/-- Of two loops whose steps match, one is ever done iff the other is. -/
theorem done_iff_of_match
    (hs : ∀ a b, R a b → Sum.LiftRel R Q (step body c a) (step body' c' b))
    {a : α} {b : β} (h : R a b) :
    (∃ r n, iterN body c n a = .inr r) ↔ ∃ r n, iterN body' c' n b = .inr r := by
  constructor <;> rintro ⟨r, n, hn⟩ <;> have hm := iterN_match hs n h <;> rw [hn] at hm <;>
    generalize hi : iterN _ _ n _ = i at hm <;> cases hm <;> exact ⟨_, n, hi⟩

/-- **Loops whose steps match run to `Q`-related outcomes**; `hdiv` is for
the two that are never done. -/
theorem run_match
    (hs : ∀ a b, R a b → Sum.LiftRel R Q (step body c a) (step body' c' b))
    (hdiv : Q (.error .diverge) (.error .diverge)) {a : α} {b : β} (h : R a b) :
    Q (run body c a) (run body' c' b) := by
  by_cases hex : ∃ r n, iterN body c n a = .inr r
  · obtain ⟨r, n, hn⟩ := hex
    have hm := iterN_match hs n h
    rw [hn] at hm
    generalize hi : iterN body' c' n b = i at hm
    cases hm with
    | inr hq => rwa [run_of_iterN hn, run_of_iterN hi]
  · have hex' := mt (done_iff_of_match hs h).mpr hex
    simpa only [run, hex, hex', dite_false] using hdiv

end Match

/-! ## The condition and the body apart -/

/-- **Loops matched by condition and body run alike.**  From `R`-related
states the conditions have one outcome (`hc`: both false, both true or the
same halt); when it is true the bodies halt alike or leave `R`-related states
(`hb`), and when it is false the states are `S`-related (`hx`).  Then the runs
halt alike, divergence included, or end in `S`-related states. -/
theorem run_rel {S : α → β → Prop}
    (hc : ∀ a b, R a b → c a = c' b)
    (hb : ∀ a b, R a b → c a = .ok true → TRes.Rel R (body a) (body' b))
    (hx : ∀ a b, R a b → c a = .ok false → S a b) {a : α} {b : β} (h : R a b) :
    TRes.Rel S (run body c a) (run body' c' b) := by
  refine run_match (R := R) (fun a b h => ?_) rfl h
  have hb := hb a b h
  have hx := hx a b h
  simp only [step, ← hc a b h]
  match hca : c a with
  | .error _ => exact .inr rfl
  | .ok false => exact .inr (hx hca)
  | .ok true =>
    have hb := hb hca
    match body a, body' b, hb with
    | .ok _, .ok _, hb => exact .inl hb
    | .error _, .error _, hb => exact .inr hb

/-- **Loops matched by condition and body have equal outcomes, their final
states projected**: `run_rel` where the states the loops end in have equal
projections, so what either keeps for itself (a stop flag) is dropped. -/
theorem run_map_eq {γ : Type} {p : α → γ} {q : β → γ}
    (hc : ∀ a b, R a b → c a = c' b)
    (hb : ∀ a b, R a b → c a = .ok true → TRes.Rel R (body a) (body' b))
    (hx : ∀ a b, R a b → c a = .ok false → p a = q b) {a : α} {b : β} (h : R a b) :
    (run body c a).map p = (run body' c' b).map q :=
  (run_rel hc hb hx h).map_eq

end TLoop

/-! ## A checked instance

A counter stopped as `stop` says.  One loop keeps a three-way flag beside the
count; the other keeps two Booleans, `go` and `ret`. -/

namespace TurnMatchCheck

/-- How a turn leaves the first loop. -/
inductive Flag where
  | go
  | done
  | ret
  deriving DecidableEq

/-- The second loop's state. -/
structure Flags where
  go : Bool
  ret : Bool
  count : Nat

variable (stop : Nat → Flag)

/-- The count after a turn: one more when the loop goes on. -/
def next (n : Nat) : Nat := if stop n = .go then n + 1 else n

/-- The first loop, on a count and a three-way flag. -/
noncomputable def flagRun : Nat × Flag → TRes (Nat × Flag) :=
  TLoop.run (fun s => .ok (next stop s.1, stop s.1)) (fun s => .ok (decide (s.2 = .go)))

/-- The second loop, on two Booleans and a count. -/
noncomputable def boolRun : Flags → TRes Flags :=
  TLoop.run (fun s => .ok ⟨decide (stop s.count = .go), decide (stop s.count = .ret),
    next stop s.count⟩) (fun s => .ok s.go)

/-- For every `stop` the loops agree on the count and on whether they
returned; the flags `go` and `done` are projected away. -/
theorem flagRun_eq_boolRun (n : Nat) :
    (flagRun stop (n, .go)).map (fun s => (s.1, decide (s.2 = .ret))) =
      (boolRun stop ⟨true, false, n⟩).map (fun s => (s.count, s.ret)) :=
  TLoop.run_map_eq
    (R := fun s t => s.1 = t.count ∧ decide (s.2 = .go) = t.go ∧ decide (s.2 = .ret) = t.ret)
    (fun _ _ h => congrArg Except.ok h.2.1)
    (fun _ _ h _ => by simp only [TRes.Rel, h.1, and_self])
    (fun _ _ h _ => Prod.ext h.1 h.2.2) ⟨rfl, rfl, rfl⟩

/-- Stopped by a return at 3, the first loop ends there. -/
theorem flagRun_ends :
    flagRun (fun n => if n < 3 then .go else .ret) (0, .go) = .ok (3, .ret) :=
  TLoop.run_of_iterN (n := 5) rfl

/-- So the second one ends at 3 too, having returned. -/
theorem boolRun_ends :
    (boolRun (fun n => if n < 3 then .go else .ret) ⟨true, false, 0⟩).map
      (fun s => (s.count, s.ret)) = .ok (3, true) := by
  rw [← flagRun_eq_boolRun, flagRun_ends]; rfl

/-- Never stopped, the first loop diverges. -/
theorem flagRun_diverges (n : Nat) : flagRun (fun _ => .go) (n, .go) = .error .diverge :=
  TLoop.run_induct (P := fun s : Nat × Flag => s.2 = .go) (Q := (· = .error .diverge)) rfl
    (fun s h => by simp only [TLoop.step, h, decide_true]) rfl

/-- So the second one diverges. -/
theorem boolRun_diverges (n : Nat) :
    (boolRun (fun _ => .go) ⟨true, false, n⟩).map (fun s => (s.count, s.ret)) =
      .error .diverge := by
  rw [← flagRun_eq_boolRun, flagRun_diverges]; rfl

end TurnMatchCheck

end Solidity

/-! ## Axioms -/

/-- info: 'Solidity.TLoop.iterN_match' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.TLoop.iterN_match
/-- info: 'Solidity.TLoop.done_iff_of_match' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.TLoop.done_iff_of_match
/-- info: 'Solidity.TLoop.run_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TLoop.run_match
/-- info: 'Solidity.TLoop.run_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TLoop.run_rel
/-- info: 'Solidity.TLoop.run_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TLoop.run_map_eq
/-- info: 'Solidity.TurnMatchCheck.boolRun_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TurnMatchCheck.boolRun_ends
/-- info: 'Solidity.TurnMatchCheck.boolRun_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.TurnMatchCheck.boolRun_diverges
