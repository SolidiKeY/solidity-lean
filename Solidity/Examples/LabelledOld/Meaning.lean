import Solidity.Examples.LabelledOld.Programs

/-!
# What labelled programs mean, on the examples

The marks erase to the Solidity program, a claim is read where the run comes
to it, and a label some path misses.
-/

namespace Solidity.Examples.LabelledOld

open Solidity.LabelledOld

local instance meaningContract : InContract := ⟨StandardExample⟩

/-- Without its marks the loop example is this Solidity. -/
theorem Grow.erase_program : Grow.program.erase =
    sol{ total = total + 5; uint i = 0; while (i < age) { total = total + 1; i = i + 1; } } := rfl

/-- The loop example runs as that Solidity does. -/
theorem Grow.run_program (s : Config StandardExample []) :
    (Grow.program.run s).map Prod.fst = Prog.runSt s.1
      (sol{ total = total + 5; uint i = 0; while (i < age) { total = total + 1; i = i + 1; } }) :=
  Grow.erase_program ▸ Labelled.run_erase Grow.program s

/-- Right after `label here;` the total is the one at `here`. -/
theorem sameSince_captured (s : Config StandardExample []) :
    sameSince.Holds (s.1, s.2.capture (.named "here") s.1) := by
  refine ⟨s.1.withEnv (TEnv.olds s.1.net s.1.storage s.1.env), ?_, ?_⟩
  · simp only [sameSince, TwoState.since, recall, History.capture, if_true, Option.bind_some,
      Option.map_some]
  · rfl

/-- The read inside the branch holds on every run, from the runs themselves. -/
theorem insideBranch_correct : Correct .tt insideBranch (.now .tt) := by
  intro σ _
  refine ⟨fun B t h => ?_, ?_⟩
  · cases h with
    | thn _ h => cases h with
      | label h => cases h with
        | here => exact sameSince_captured _
        | assert h => cases h
    | els _ h => cases h
    | join _ h => cases h
  · obtain ⟨b, hb⟩ : ∃ b, someTest.evalT σ = .ok b := ⟨_, rfl⟩
    show Modality.box.afterRunTR _ (Except.bind (Except.bind (someTest.evalT σ) _) _)
    rw [hb]
    cases b <;> exact ⟨⟨_, rfl, trivial⟩, fun h => by cases h⟩

/-- The read after one branch misses the label on the other. -/
theorem oneBranch_misses : MissesLabel oneBranch (.now .tt) :=
  .inl ⟨_, _, .named "here", .join (.els .nil .nil) .here, .head _, by decide⟩

/-- The read after the loop misses the label where the loop is not entered. -/
theorem afterLoop_misses : MissesLabel afterLoop (.now .tt) :=
  .inl ⟨_, _, .named "here", .done .here, .head _, by decide⟩

end Solidity.Examples.LabelledOld
