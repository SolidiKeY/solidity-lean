import Solidity.Examples.TotalRecursion.Functions

/-!
# A recursion on two counters, measured lexicographically
-/

namespace Solidity.Examples.TotalRecursion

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

/-- **The walk, totally.** -/
theorem walk_total : ⊨ᶠ dl!{ x <= 100 → y <= 5 → ⟨ z = walk(x, y); ⟩ z == 0 } := by
  have h := walk_measured.contract () recDepth walk_weight
  rw [walk_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

end Solidity.Examples.TotalRecursion
