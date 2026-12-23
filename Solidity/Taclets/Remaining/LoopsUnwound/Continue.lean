import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsDoWhile.Residual
import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Leaves
import Solidity.Taclets.Remaining.LoopsUnwound.Turns

/-!
# `invariantDoWhileContinueInFirstIteration`, one turn unwound

The bound `n` is a parameter, so the loop left keeps an invariant.  With `I && !first` the
obligation is derived.  Three of its four leaves pass the closer's heartbeats as they stand,
so each is proved from its loop head on: `head_facts` reads the invariant there as
`i <= n`, `1 <= i`, `s + 1 = i` and `!first`, and arithmetic does the rest.  With `I` alone a
leaf is false (`doWhileContinueKept_residual`).
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity Solidity.Tools Solidity.Taclets.Remaining.LoopsDoWhile
open scoped Scoped

/-- `invariantDoWhileContinueInFirstIteration`, one turn unwound, the loop left with
`i <= n && i >= 1 && s + 1 == i && !first`. -/
def doWhileContinue : Fml Solkey.Taclets.Loops [] :=
  unwindFml (literal% Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem)

/-- From a leaf to what is left of it at the loop head, the invariant read as `h1` … `h4`. -/
local macro "head_facts" : tactic => `(tactic| (
  refine fromHead rfl ?_
  intro σ
  sol_close_eval
  intro b hI
  have hf : (b ⟨.val .uint, .there (.there (.there .here))⟩).val ≤
        (σ.locV (.val .uint) (.there (.there (.there (.there .here))))).val ∧
      1 ≤ (b ⟨.val .uint, .there (.there (.there .here))⟩).val ∧
      (b ⟨.val .uint, .there (.there .here)⟩).val + 1 =
        (b ⟨.val .uint, .there (.there (.there .here))⟩).val ∧
      b ⟨.val .bool, .there .here⟩ = false := by
    revert hI
    generalize b ⟨.val .bool, .there .here⟩ = f
    generalize b ⟨.val .uint, .there (.there (.there .here))⟩ = i
    generalize b ⟨.val .uint, .there (.there .here)⟩ = s
    by_cases hs : s.val + 1 = i.val <;>
      cases f <;> simp <;> (repeat' split) <;> simp_all [CloseS.uintOf, PrimTy.inRange]
  clear hI
  obtain ⟨h1, h2, h3, h4⟩ := hf
  all_goals sol_close_saturate
  all_goals (try sol_close_landed)
  all_goals try (intros; sol_close_reads_all)
  all_goals try (subst_vars; sol_close_reads_all)
  all_goals (try intros)))

/-- The body preserves the invariant where it does not `continue`. -/
theorem doWhileContinue_preserved : leafOf% leaf1 doWhileContinue := by
  head_facts
  rw [if_pos (by omega), if_pos (by omega)]
  rfl

/-- It does not `continue` past the first turn: `i + 1 == 1` is false. -/
theorem doWhileContinue_continues : leafOf% leaf2 doWhileContinue := by
  head_facts
  sol_close_finish

/-- At the exit `s == n - 1`. -/
theorem doWhileContinue_sum : leafOf% leaf3 doWhileContinue := by
  head_facts
  sol_close_finish

/-- At the exit `i == n`. -/
theorem doWhileContinue_exit : leafOf% leaf4 doWhileContinue := by
  head_facts
  sol_close_finish

theorem doWhileContinue_proved : ⊢ doWhileContinue := by
  sol_prove (steps := 512)
  case leaf1 => exact doWhileContinue_preserved
  case leaf2 => exact doWhileContinue_continues
  case leaf3 => exact doWhileContinue_sum
  case leaf4 => exact doWhileContinue_exit

/-- **`invariantDoWhileContinueInFirstIteration` holds in the model.** -/
theorem doWhileContinue_valid :
    Fml.Valid Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem :=
  valid_of_unwindFml doWhileContinue_proved

end Solidity.Taclets.Remaining.LoopsUnwound
