import Solidity.Goals.EndCleanup

/-! Pins and checks for the end-of-project cleanup goals. -/

namespace Solidity.Goals

/--
info: open Solidity.Goals.masterIsHeadlineCone ← Solidity.EndCleanup.master_is_headline_cone plan ec0-end-cleanup-goals
open Solidity.Goals.endCleanupPreserves ← Solidity.EndCleanup.end_cleanup_preserves plan ec0-end-cleanup-goals
proved Solidity.Goals.sizeRatchetGated ← Solidity.EndCleanup.size_ratchet_gated plan ec0-end-cleanup-goals
-/
#guard_msgs in
#roadmap_goal masterIsHeadlineCone endCleanupPreserves sizeRatchetGated

open Solidity.EndCleanup

#guard area "Solidity.Backend.Foo.Bar" == "Backend"
#guard area "Solidity.AST" == "AST"
#guard isGoalModule "Solidity.Goals.EndCleanup" && !isGoalModule "Solidity.GoalsX"
#guard isExample "Solidity.Examples.Goals.EndCleanup" && !isExample "Solidity.Backend.X"

private def thm : Statement := ⟨"Solidity.Main.compiler_correct", "Solidity.Backend.H", "P", "[propext]"⟩

/-- A goal module imports a headline module, which imports a helper; `Dead` is imported
by nothing. -/
private def tree : Tree where
  modules := [⟨"Solidity.Goals.G", ["Solidity.Backend.H"], 10⟩,
    ⟨"Solidity.Backend.H", ["Solidity.Backend.Helper"], 30⟩,
    ⟨"Solidity.Backend.Helper", [], 5⟩, ⟨"Solidity.Yul.Dead", [], 7⟩]
  openGoals := ["Solidity.Goals.g"]
  goalProofs := ["Solidity.Main.compiler_correct"]
  statements := [thm]

private def pins : Pins where
  statements := [thm]
  keptExamples := []
  areaCaps := [("Goals", 10), ("Backend", 35), ("Yul", 7)]

#guard tree.areaLines "Backend" == 35
#guard tree.areaLines "Absent" == 0

-- The helper is in the cone of the goal module; the dead module is in no cone.
example : Solidity.Controls.ImportClosure tree.Imports "Solidity.Goals.G" "Solidity.Backend.Helper" :=
  .step (.step .root ⟨_, .head _, rfl, .head _⟩)
    ⟨_, .tail _ (.head _), rfl, .head _⟩

example : ¬ tree.HeadlineCone pins := by
  intro h
  obtain ⟨r, root, reach⟩ := h ⟨"Solidity.Yul.Dead", [], 7⟩ (by simp [tree])
  -- Only `Dead` itself reaches `Dead`, and it is no root.
  have : ∀ x, Solidity.Controls.ImportClosure tree.Imports r x → x = "Solidity.Yul.Dead" →
      r = "Solidity.Yul.Dead" := by
    intro x hx
    induction hx with
    | root => exact id
    | step _ edge _ =>
      intro rfl
      obtain ⟨m, hm, -, hc⟩ := edge
      simp [tree] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> simp at hc
  have hr := this _ reach rfl
  subst hr
  unfold Tree.Root at root
  revert root
  decide

-- Statements and caps hold; one more line in `Backend` breaks its cap.
example : (∀ s ∈ pins.statements, s ∈ tree.statements) ∧
    ∀ a ∈ tree.areas, ∃ cap, (a, cap) ∈ pins.areaCaps ∧ tree.areaLines a ≤ cap := by
  refine ⟨by simp [pins, tree], fun a ha => ?_⟩
  have : tree.areas = ["Goals", "Backend", "Backend", "Yul"] := by decide
  rw [this] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨10, by decide, by decide⟩
  all_goals first | exact ⟨35, by decide, by decide⟩ | exact ⟨7, by decide, by decide⟩

private def grown : Tree := { tree with modules := ⟨"Solidity.Backend.New", [], 1⟩ :: tree.modules }

private theorem grown_backend : "Backend" ∈ grown.areas := by decide

example : ¬ grown.Preserves pins := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨cap, hcap, hle⟩ := h "Backend" grown_backend
  simp [pins] at hcap
  subst hcap
  exact absurd hle (by decide)

-- The pins must cover the finish proofs, and the caps must cut.
example : ¬ tree.Preserves pins := by
  rintro ⟨h, -⟩
  obtain ⟨s, hs, he⟩ := h "Solidity.Backend.compiler_total" (by decide)
  simp [pins, thm] at hs
  subst hs
  exact absurd he (by decide)

example : Pins.CapsCut ⟨[], [], [("Yul", 1)]⟩ := by
  refine ⟨fun a cap pre hc hp => ?_, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have : ("Yul", pre) ∈ preCutLines → pre = 201106 := by
    intro h; simp [preCutLines] at h; exact h
  rw [this hp]; decide

example : ¬ Pins.CapsCut ⟨[], [], [("Yul", 300000)]⟩ := fun h =>
  absurd (h.1 "Yul" 300000 201106 (.head _) (by decide)) (by decide)

-- Growth is admitted only with a named goal open at the base.
example : (Change.mk tree grown ["Solidity.Goals.g"]).SizeAdmitted :=
  .inr ⟨_, .head _, .head _, by decide⟩

-- Naming a cleanup goal does not admit growth.
example : ¬ (Change.mk { tree with openGoals := cleanupGoals } grown
    ["Solidity.Goals.masterIsHeadlineCone"]).SizeAdmitted := by
  rintro (h | ⟨g, hg, -, hc⟩)
  · exact absurd (h "Backend" grown_backend) (by decide)
  · simp at hg; subst hg; exact hc (by decide)

example : ¬ (Change.mk tree grown ["Solidity.Goals.other"]).SizeAdmitted := by
  rintro (h | ⟨g, hg, ho, -⟩)
  · exact absurd (h "Backend" grown_backend) (by decide)
  · simp at hg; subst hg; simp [tree] at ho

example : (Change.mk grown tree []).SizeAdmitted := by
  refine .inl fun a ha => ?_
  have : tree.areas = ["Goals", "Backend", "Backend", "Yul"] := by decide
  simp only [this, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide

end Solidity.Goals
