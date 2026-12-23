import Solidity.Examples.TotalRecursion.Functions

/-!
# A recursion that does not decrease is refused

`stay(n)` calls itself with `n` unless `n` is 0.  Its partial contract
`n == 1` / `false` holds at every depth: each unrolling is exhausted.  So no
measure, of any length and with any bound, has either obligation.
-/

namespace Solidity.Examples.TotalRecursion.Refused

open Solidity.TotalRecursion
open scoped Scoped

local instance : InContract := ⟨Decreasing⟩

def stayCall := sol{ uint z = stay(1); }

/-- `stay`, `measured_by m`, for any `m`. -/
def Stay {k : Nat} (m : LoopMetrics Decreasing [.val .uint] k) (b : LoopMetrics.NatTuple k) :
    RecGroup Decreasing Unit k where
  ps _ := [.val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% stayCall "stay" ["stay" ↦ ()]
  requires _ := cdlIn![uint n]{ true }
  ensures _ := cdlIn![uint n, old, oldNet, uint r]{ true }
  measure _ := m
  bound := b
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

variable {k : Nat} (m : LoopMetrics Decreasing [.val .uint] k) (b : LoopMetrics.NatTuple k)

/-- The source's call runs the group's body, `recDepth` frames deep. -/
theorem stay_callBody (D : Nat) : (Stay m b).callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => (Stay m b).body () (fun _ => n) (fun _ => t)) D := rfl

example : stayCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "stay" recDepth (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 1 rfl)))
      (.val .uint (.fresh "se" 2) (some .here)) ((Stay m b).callBody recDepth ())) .nil) := by
  rw [stay_callBody]; rfl

/-- Entered at 1, `stay` ends at no depth. -/
theorem stay_never (D : Nat) :
    RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure ((Stay m b).callBody D () ())
      cdlIn![uint n]{ n == 1 } (.not .tt) .box := by
  change RecContract (ps := [.val .uint]) (rs := [.val .uint]) .pure (recUnroll Prog.recBase
    (fun n (t : Unit → Prog Decreasing [.val .uint, .val .uint] [.val .uint, .val .uint]) =>
      (Stay m b).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Stay]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- **No measure**: neither obligation holds of `stay`. -/
theorem stay_refused : ¬ (Stay m b).Decreases ∧ ∀ μ, ¬ (Stay m b).Measured μ :=
  (Stay m b).refused (i := ()) (Γ := []) (.val .uint (.user "r") none)
    ((State.init Decreasing).push (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote))
    trivial (req := cdlIn![uint n]{ n == 1 }) rfl (stay_never m b)

end Solidity.Examples.TotalRecursion.Refused
