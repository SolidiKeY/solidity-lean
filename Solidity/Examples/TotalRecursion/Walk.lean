import Solidity.Calculus.TotalRecursion.Goal
import Solidity.Examples.TotalRecursion.Functions

/-!
# A recursion on two counters, measured lexicographically
-/

namespace Solidity.Examples.TotalRecursion.Walk

open Solidity.TotalRecursion
open scoped Scoped

local instance : InContract := ⟨Decreasing⟩

def walkCall := sol{ uint z = walk(3, 4); }

/-- `walk`, `measured_by (m, n)`: `n` grows back to 5 when `m` drops. -/
def Walk : RecGroup Decreasing Unit 2 where
  ps _ := [.val .uint, .val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% walkCall "walk" ["walk" ↦ ()]
  requires _ := cdlIn![uint m, uint n]{ m <= 100 && n <= 5 }
  ensures _ := cdlIn![uint m, uint n, old, oldNet, uint r]{ r == 0 }
  measure _ := .cons (param (.there .here)) (.cons (param .here) .nil)
  bound := (101, 6, ())
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-- What `requires` says of the state. -/
theorem walk_box (σ : State Decreasing [.val .uint, .val .uint]) (h : holds σ (Walk.requires ())) :
    σ.env.2.1.1 ≤ 100 ∧ σ.env.1.1 ≤ 5 :=
  ⟨of_decide_eq_true (Option.some.inj h.1), of_decide_eq_true (Option.some.inj h.2)⟩

/-- `walk(m, n - 1)` keeps `m`; `walk(m - 1, 5)` lowers it. -/
theorem walk_measured : Walk.Measured fun _ => .pure where
  defined _ σ h :=
    have := walk_box σ h
    ⟨_, rfl, show σ.env.2.1.1.toNat < 101 by omega, show σ.env.1.1.toNat < 6 by omega, trivial⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Walk] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "n", .user "m"]
      at_literals sol_symex_rec
      case h₂.h₂ => sol_close
      all_goals
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post => at_literals sol_symex; sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Walk] at h ⊢
    unbounded h

/-- The source's call runs the group's body. -/
theorem walk_callBody (D : Nat) : Walk.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Walk.body () (fun _ => n) (fun _ => t)) D := rfl

/-- At most `100 * 6 + 5` tuples are below the measure. -/
theorem walk_weight (σ : State Decreasing [.val .uint, .val .uint])
    (h : holds σ (Walk.requires ())) :
    holds σ (Walk.requires ()) ∧ weight Walk.bound (Walk.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have := walk_box σ h
  show σ.env.2.1.1.toNat * 6 + (σ.env.1.1.toNat * 1 + 0) < 1024
  omega

/-- The walk's diamond, by the total contract. -/
theorem walk_total : ⊨ᶠ dl!{ x <= 100 → y <= 5 → ⟨ z = walk(x, y); ⟩ z == 0 } := by
  have h := walk_measured.contract () recDepth walk_weight
  rw [walk_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- `walk(3, 4)`. -/
def walkArgs : Args Decreasing [.val .uint] [.val .uint, .val .uint] :=
  (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl))).snoc .uint (.fresh "se" 2)
    (.simple (.lit 4 rfl))

example : walkCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "walk" recDepth walkArgs (.val .uint (.fresh "se" 3) (some .here))
      (Walk.callBody recDepth ())) .nil) := by rw [walk_callBody]; rfl

/-- **Strictly**: the source's call `z = walk(3, 4);` runs to `.ok`. -/
theorem walk_runs (σ : State Decreasing [.val .uint]) :
    ∃ o, Stmt.run σ (.callRec "walk" recDepth walkArgs
      (.val .uint (.fresh "se" 3) (some .here)) (Walk.callBody recDepth ())) = .ok o := by
  have hr : holds (σ.withEnv (show TEnv Decreasing σ.H [.val .uint, .val .uint] from
      ((⟨4, rfl⟩ : PrimTy.uint.Denote), (⟨3, rfl⟩ : PrimTy.uint.Denote), ())))
      (Walk.requires ()) := ⟨rfl, rfl⟩
  obtain ⟨_, _, _, h⟩ := (recursive_decreases _ _ _ Walk).1 (.inr ⟨_, walk_measured⟩) ()
    recDepth _ _ "walk" walkArgs (.val .uint (.fresh "se" 3) (some .here)) σ _ rfl hr
    (walk_weight _ hr).2
  exact ⟨_, h⟩

end Solidity.Examples.TotalRecursion.Walk
