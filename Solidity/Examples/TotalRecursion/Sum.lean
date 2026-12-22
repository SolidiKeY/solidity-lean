import Solidity.Calculus.TotalRecursion.Goal
import Solidity.Examples.TotalRecursion.Functions

/-!
# A recursive sum, measured by its second argument
-/

namespace Solidity.Examples.TotalRecursion

open Solidity.TotalRecursion
open scoped Scoped

local instance : InContract := ⟨Decreasing⟩

def addCall := sol{ uint z = add(3, 4); }

/-- `add`, `measured_by y`. -/
def Add : RecGroup Decreasing Unit 1 where
  ps _ := [.val .uint, .val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% addCall "add" ["add" ↦ ()]
  requires _ := cdlIn![uint x, uint y]{ x <= 1000 && y <= 1000 }
  ensures _ := cdlIn![uint x, uint y, old, oldNet, uint r]{ r == x + y }
  measure _ := .cons (param .here) .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

theorem add_measured : Add.Measured fun _ => .pure where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (param .here) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Add, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "y", .user "x"]
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex
                    sol_close
        case post => at_literals sol_symex; sol_close
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Add] at h ⊢
    unbounded h

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem add_callBody (D : Nat) : Add.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Add.body () (fun _ => n) (fun _ => t)) D := rfl

example : addCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "add" recDepth ((Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl))).snoc .uint
      (.fresh "se" 2) (.simple (.lit 4 rfl))) (.val .uint (.fresh "se" 3) (some .here)) (Add.callBody recDepth ()))
      .nil) := by rw [add_callBody]; rfl

/-- The arguments are at most 1000: the measure is, and a call has more frames. -/
theorem add_weight (σ : State Decreasing [.val .uint, .val .uint])
    (h : holds σ (Add.requires ())) :
    holds σ (Add.requires ()) ∧ weight Add.bound (Add.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have h : σ.env.1.1 ≤ 1000 := of_decide_eq_true (Option.some.inj h.2)
  show σ.env.1.1.toNat * 1 + 0 < 1024
  omega

/-- **The sum, totally**: the call returns `x + y`. -/
theorem add_total : ⊨ᶠ dl!{ x <= 1000 → y <= 1000 → ⟨ z = add(x, y); ⟩ z == x + y } := by
  have h := add_measured.contract () recDepth add_weight
  rw [add_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- The arguments `3` and `4`. -/
def addArgs : Args Decreasing [.val .uint] [.val .uint, .val .uint] :=
  (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl))).snoc .uint (.fresh "se" 2)
    (.simple (.lit 4 rfl))

/-- **Strictly**: the source's call `z = add(3, 4);` runs to `.ok`, 1024 frames
deep, in every state; a diamond alone also accepts an exhausted run. -/
theorem add_runs (σ : State Decreasing [.val .uint]) :
    ∃ o, Stmt.run σ (.callRec "add" recDepth addArgs
      (.val .uint (.fresh "se" 3) (some .here)) (Add.callBody recDepth ())) = .ok o := by
  have hr : holds (σ.withEnv (show TEnv Decreasing σ.H [.val .uint, .val .uint] from
      ((⟨4, rfl⟩ : PrimTy.uint.Denote), (⟨3, rfl⟩ : PrimTy.uint.Denote), ()))) (Add.requires ()) :=
    ⟨rfl, rfl⟩
  obtain ⟨_, _, _, h⟩ := (recursive_decreases _ _ _ Add).1 (.inr ⟨_, add_measured⟩) () recDepth
    _ _ "add" addArgs (.val .uint (.fresh "se" 3) (some .here)) σ _ rfl hr (add_weight _ hr).2
  exact ⟨_, h⟩

/-! The obligation of a frame, as KeY's: the measure is `r` where it is entered,
and smaller at the call. -/

/--
info: ⊨ᶠ
  dl{
    ∀ uint x;
      ∀ uint y;
        ((x <= 1000 ∧ y <= 1000) ∧ y = ‹r.fst› ∧ true) →
          { old := storage ‖ oldNet := net }
            { r := 0 } ⟨ if (y == 0) {r = x;} else {uint se4;se4 = add(x, y - 1);r = se4 + 1;}; ⟩ r = x + y }
---
info: ⊨ᶠ
  dl{
    ∀ uint x;
      ∀ uint y;
        ((x <= 1000 ∧ y <= 1000) ∧ y = ‹r.fst› ∧ true) →
          { old := storage ‖ oldNet := net }
            { r := 0 }
              { se5 := y == 0 }
                (se5 = false →
                    { se4 := 0 }
                      { se1 := x }
                        { se2 := y - 1 } ((se1 <= 1000 ∧ se2 <= 1000) ∧ (se2 < ‹r.fst› ∨ se2 = ‹r.fst› ∧ false))) }
-/
#guard_msgs in
example (d : Unit → Nat) (t : (j : Unit) → Unit → Add.Body j) (r : LoopLex.UIntTuple 1)
    (ih : RecContract .pure (t () ()) (.and (Add.requires ()) (below (Add.measure ()) r))
      (Add.ensures ()) .diamond) :
    FunContract (Γ := []) (.val .uint (.user "r") none) (Add.body () d t)
      (.and (Add.requires ()) (equals (Add.measure ()) r)) (Add.ensures ()) .diamond := by
  dsimp only [Add] at ih ⊢
  apply FunContract.ofValidCtx [.user "y", .user "x"]
  at_literals sol_step
  run_tac do Lean.logInfo (← Lean.Elab.Tactic.getMainTarget)
  at_literals sol_symex_rec
  case h₁ => sol_close
  case h₂ =>
    rec_contract ih
    case pre =>
      at_literals sol_symex
      run_tac do Lean.logInfo (← Lean.Elab.Tactic.getMainTarget)
      sol_close
    case post => at_literals sol_symex; sol_close

end Solidity.Examples.TotalRecursion
