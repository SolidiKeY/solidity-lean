import Solidity.Calculus.LabelledOld.Sound
import Solidity.Examples.LabelledOld.Programs
import Solidity.Tools.Run

/-!
# The loop example runs

From a state with `age == 2`, `Grow.program` turns twice and ends: what its
claims say of the runs that end is said of this one.
-/

namespace Solidity.Examples.LabelledOld.Grow

open Solidity.LabelledOld

/-- A state with `age == 2`. -/
def aged : State StandardExample [] := match Prog.runT State.exampleStore (sol[StandardExample]{ age = 2; }) with
  | .ok σ => σ
  | .error _ => State.exampleStore

/-- A loop's run, by at most `n` turns. -/
def turns {α : Type} (body : α → TRes α) (c : α → TRes Bool) : Nat → α → Option (TRes α)
  | 0, _ => none
  | n + 1, s => match TLoop.step body c s with
    | .inl t => turns body c n t
    | .inr r => some r

/-- A run that ends within `n` turns is the loop's run. -/
theorem run_of_turns {α : Type} {body : α → TRes α} {c : α → TRes Bool} : (n : Nat) → (s : α) →
    {r : TRes α} → turns body c n s = some r → TLoop.run body c s = r
  | n + 1, s, r, h => by
    unfold turns at h
    rw [TLoop.run_unfold]
    revert h
    cases TLoop.step body c s with
    | inl t => exact run_of_turns n t
    | inr r' => exact Option.some.inj

/-- Where the loop starts: `total == 5`, `before` captured there and `i == 0`. -/
noncomputable def start : Except THalt (Config StandardExample [.val .uint]) :=
  (Labelled.code (sol[StandardExample]{ total = total + 5; }) <| .label "before" <|
    .code (sol[StandardExample]{ uint i = 0; }) .nil).run (aged, History.entry aged)

/-- `Grow.program` ends without a revert from `aged`. -/
theorem ends : ∃ t, program.run (aged, History.entry aged) = .ok t := by
  have hs : start.toOption.isSome = true := by decide +kernel
  have ht : (start.toOption.bind fun s => (turns
      (fun s => ((Labelled.code body .nil).run s).map (Labelled.dropC (Labelled.code body .nil).ext))
      (fun s => guard.evalT s.1) 3 s).bind (·.toOption)).isSome = true := by decide +kernel
  have hr : program.run (aged, History.entry aged) = start.bind fun s =>
      (TLoop.run (fun s => ((Labelled.code body .nil).run s).map
        (Labelled.dropC (Labelled.code body .nil).ext)) (fun s => guard.evalT s.1) s).bind
        (Labelled.assert grown .nil).run := by
    unfold start program
    show Except.bind (Prog.runSt aged _) _ = Except.bind (Except.bind (Prog.runSt aged _) _) _
    cases Prog.runSt aged _ with
    | error => rfl
    | ok τ =>
      have h : ∀ (Q : Labelled StandardExample [.val .uint] [.val .uint]) (s : Config StandardExample []),
          (Labelled.code (sol[StandardExample]{ uint i = 0; }) Q).run s =
            ((Labelled.code (sol[StandardExample]{ uint i = 0; }) .nil).run s).bind Q.run := by
        intro Q s
        show Except.bind (Prog.runSt s.1 _) _ = Except.bind (Except.bind (Prog.runSt s.1 _) _) _
        cases Prog.runSt s.1 _ <;> rfl
      exact h _ _
  rw [hr]
  cases h : start with
  | error => rw [h] at hs; cases hs
  | ok s =>
    rw [h] at ht
    change ((turns _ _ 3 s).bind _).isSome = true at ht
    cases hn : turns (fun s => ((Labelled.code body .nil).run s).map
        (Labelled.dropC (Labelled.code body .nil).ext)) (fun s => guard.evalT s.1) 3 s with
    | none => rw [hn] at ht; cases ht
    | some r =>
      rw [hn] at ht
      show ∃ t, Except.bind (TLoop.run _ _ s) _ = _
      rw [run_of_turns 3 s hn]
      cases r with
      | error => cases ht
      | ok t => exact ⟨t, rfl⟩

end Solidity.Examples.LabelledOld.Grow
