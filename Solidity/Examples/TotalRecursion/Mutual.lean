import Solidity.Calculus.TotalRecursion.Goal
import Solidity.Examples.TotalRecursion.Functions

/-!
# Two mutually recursive functions

`down(n)` calls `step(n)`, which calls `down(n - 1)`: the measures `(n, 1)` and
`(n, 0)` decrease at both calls, the first at an unchanged `n`.
-/

namespace Solidity.Examples.TotalRecursion.Mutual

open Solidity.TotalRecursion
open scoped Scoped

local instance : InContract := ⟨Decreasing⟩

/-- The functions of the group. -/
inductive Pair where
  | down | step
  deriving DecidableEq

def downCall := sol{ uint z = down(3); }

def Down : RecGroup Decreasing Pair 2 where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body
    | .down => rec_frame% downCall "down" ["down" ↦ Pair.down, "step" ↦ Pair.step]
    | .step => rec_frame% downCall "step" ["down" ↦ Pair.down, "step" ↦ Pair.step]
  requires
    | .down => cdlIn![uint n]{ n <= 100 }
    | .step => cdlIn![uint n]{ n <= 100 && n > 0 }
  ensures _ := cdlIn![uint n, old, oldNet, uint r]{ r == n }
  measure
    | .down => .cons (param .here) (.cons (.simple (.lit 1 rfl)) .nil)
    | .step => .cons (param .here) (.cons (.simple (.lit 0 rfl)) .nil)
  bound := (101, 2, ())
  funs := [.down, .step]
  complete i := by cases i <;> decide

/-- What `requires` says of the state. -/
theorem down_box (i : Pair) (σ : State Decreasing [.val .uint]) (h : holds σ (Down.requires i)) :
    σ.env.1.1 ≤ 100 := by
  cases i
  · exact of_decide_eq_true (Option.some.inj h)
  · exact of_decide_eq_true (Option.some.inj h.1)

/-- `step(n)` is at `(n, 0) < (n, 1)`, `down(n - 1)` at `(n - 1, 1) < (n, 0)`. -/
theorem down_measured : Down.Measured fun _ => .pure where
  defined i σ h := by
    have := down_box i σ h
    cases i
    · exact ⟨_, rfl, show σ.env.1.1.toNat < 101 by omega, show 1 < 2 by decide, trivial⟩
    · exact ⟨_, rfl, show σ.env.1.1.toNat < 101 by omega, show 0 < 2 by decide, trivial⟩
  frame i d t r ih := by
    cases i with
    | down =>
      replace ih := ih .step
      dsimp only [Down] at ih ⊢
      refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
      · apply FunContract.ofValidCtx [.user "n"]
        at_literals sol_symex_rec
        case h₁ => sol_close
        case h₂ =>
          rec_contract ih
          case pre => at_literals sol_symex; sol_close
          case post => at_literals sol_symex; sol_close
      · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
        rfl
    | step =>
      replace ih := ih .down
      dsimp only [Down] at ih ⊢
      refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
      · apply FunContract.ofValidCtx [.user "n"]
        at_literals sol_symex_rec
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post => at_literals sol_symex; sol_close
      · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
        rfl
  unbounded i d s t h := by
    cases i <;> dsimp only [Down] at h ⊢ <;> unbounded h

/-- The source's call: each call of `step` from a frame of `down` opens a fresh
unrolling, whose calls of `down` take the frame below that one. -/
theorem down_callBody (D : Nat) : Down.callBody D .down = fun _ => recUnroll Prog.recBase
    (fun n t => Down.body .down (fun _ => D) (fun
      | .down => t
      | .step => fun _ => recUnroll Prog.recBase (fun n' t' =>
          Down.body .step (fun | .down => n | .step => n') (fun | .down => t | .step => t')) D)) D :=
  rfl

/-- At most `100 * 2 + 1` tuples are below the measure. -/
theorem down_weight (σ : State Decreasing [.val .uint]) (h : holds σ (Down.requires .down)) :
    holds σ (Down.requires .down) ∧ weight Down.bound (Down.rank .down σ) < recDepth := by
  refine ⟨h, ?_⟩
  have := down_box .down σ h
  show σ.env.1.1.toNat * 2 + (1 * 1 + 0) < 1024
  omega

/-- The mutual recursion's diamond, by the total contract. -/
theorem down_total : ⊨ᶠ dl!{ x <= 100 → ⟨ z = down(x); ⟩ z == x } := by
  have h := down_measured.contract .down recDepth down_weight
  rw [down_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- `down(3)`. -/
def downArgs : Args Decreasing [.val .uint] [.val .uint] :=
  Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl))

example : downCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "down" recDepth downArgs (.val .uint (.fresh "se" 2) (some .here))
      (Down.callBody recDepth .down)) .nil) := by rw [down_callBody]; rfl

/-- **Strictly**: the source's call `z = down(3);` runs to `.ok`. -/
theorem down_runs (σ : State Decreasing [.val .uint]) :
    ∃ o, Stmt.run σ (.callRec "down" recDepth downArgs
      (.val .uint (.fresh "se" 2) (some .here)) (Down.callBody recDepth .down)) = .ok o := by
  have hr : holds (σ.withEnv (show TEnv Decreasing σ.H [.val .uint] from
      ((⟨3, rfl⟩ : PrimTy.uint.Denote), ()))) (Down.requires .down) := rfl
  obtain ⟨_, _, _, h⟩ := (recursive_decreases _ _ _ Down).1 (.inr ⟨_, down_measured⟩) .down
    recDepth _ _ "down" downArgs (.val .uint (.fresh "se" 2) (some .here)) σ _ rfl hr
    (down_weight _ hr).2
  exact ⟨_, h⟩

end Solidity.Examples.TotalRecursion.Mutual
