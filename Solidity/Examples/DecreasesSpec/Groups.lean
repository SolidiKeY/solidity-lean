import Solidity.Examples.DecreasesSpec.Measures

/-!
# The groups of a `decreases` declaration, and their calls

`Specified` is `Decreasing` with contracts.  `decreases_group` assembles a
self-recursion, a lexicographic one and a mutual one from it and the clauses
`decls`; `Measured` is proved as for a group written by hand (`TotalRecursion/`).
-/

namespace Solidity.Examples.DecreasesSpec

open Solidity.DecreasesSpec Solidity.TotalRecursion
open TotalRecursion (Decreasing)

/-- `requires` and `ensures`. -/
def specs : List (String × List SpecExpr × List SpecExpr) := [
  ("add", [spec!(x <= 1000 && y <= 1000)], [spec!(\result == x + y)]),
  ("walk", [spec!(m <= 100 && n <= 5)], [spec!(\result == 0)]),
  ("down", [spec!(n <= 100)], [spec!(\result == n)]),
  ("step", [spec!(n <= 100 && n > 0)], [spec!(\result == n)])]

def Specified : Contract := { Decreasing with funs := Decreasing.funs.map fun (f, d) =>
  (f, match Semantics.lookupBy f specs with
    | some (req, ens) => { d with spec := { d.spec with requires := req, ensures := ens } }
    | none => d) }

local instance : InContract := ⟨Specified⟩

def addCall := sol{ uint z = add(3, 4); }
def walkCall := sol{ uint z = walk(3, 4); }
def downCall := sol{ uint z = down(3); }

inductive Pair where
  | down | step
  deriving DecidableEq

/-- `add`, `measured_by y`. -/
decreases_group Add := addCall decls ["add" ↦ ()]

/-- `walk`, `measured_by (m, n)`. -/
decreases_group Walk := walkCall decls ["walk" ↦ ()]

/-- `down` and `step`, `measured_by (n, 1)` and `(n, 0)`. -/
decreases_group Down := downCall decls ["down" ↦ Pair.down, "step" ↦ Pair.step]

example : Reads Specified decls Down fun | .down => "down" | .step => "step" := Down.reads

/-- error: decreases_group: the recursive group of down is [down, step] -/
#guard_msgs in
decreases_group Half := downCall decls ["down" ↦ ()]

/-- error: stay has no `decreases` clause -/
#guard_msgs in
decreases_group Stay := downCall decls ["stay" ↦ ()]

/-! ## The obligations -/

/-- A frame's contract, the calls by `ih`. -/
local macro "frame_by " ih:ident ctx:term : tactic => `(tactic| (
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx $ctx
    at_literals sol_symex_rec
    all_goals first
      | (rec_contract $ih
         case pre => at_literals sol_symex; sol_close
         case post => at_literals sol_symex; sol_close)
      | sol_close
  · simp only [Prog.within, Stmt.within, ($ih).2.1, Bool.and_true]
    rfl))

theorem add_measured : Add.Measured fun _ => .pure where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (.simple (.local .here)) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Add] at ih ⊢
    frame_by ih [.user "y", .user "x"]
  unbounded _ d s t h := by dsimp only [Add] at h ⊢; unbounded h

theorem walk_box (σ : State Specified [.val .uint, .val .uint]) (h : holds σ (Walk.requires ())) :
    σ.env.2.1.1 ≤ 100 ∧ σ.env.1.1 ≤ 5 :=
  ⟨of_decide_eq_true (Option.some.inj h.1), of_decide_eq_true (Option.some.inj h.2)⟩

theorem walk_measured : Walk.Measured fun _ => .pure where
  defined _ σ h :=
    have := walk_box σ h
    ⟨_, rfl, show σ.env.2.1.1.toNat < 101 by omega, show σ.env.1.1.toNat < 6 by omega, trivial⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Walk] at ih ⊢
    frame_by ih [.user "n", .user "m"]
  unbounded _ d s t h := by dsimp only [Walk] at h ⊢; unbounded h

theorem down_box (i : Pair) (σ : State Specified [.val .uint]) (h : holds σ (Down.requires i)) :
    σ.env.1.1 ≤ 100 := by
  cases i
  · exact of_decide_eq_true (Option.some.inj h)
  · exact of_decide_eq_true (Option.some.inj h.1)

theorem down_measured : Down.Measured fun _ => .pure where
  defined i σ h := by
    have := down_box i σ h
    cases i
    · exact ⟨_, rfl, show σ.env.1.1.toNat < 101 by omega, show 1 < 2 by decide, trivial⟩
    · exact ⟨_, rfl, show σ.env.1.1.toNat < 101 by omega, show 0 < 2 by decide, trivial⟩
  frame i d t r ih := by
    cases i with
    | down => replace ih := ih .step; dsimp only [Down] at ih ⊢; frame_by ih [.user "n"]
    | step => replace ih := ih .down; dsimp only [Down] at ih ⊢; frame_by ih [.user "n"]
  unbounded i d s t h := by cases i <;> dsimp only [Down] at h ⊢ <;> unbounded h

/-! ## Calls -/

/-- Every source call of `walk` within its `requires` returns: at most
`100 * 6 + 5` tuples are below the measure, by the clause's bounds. -/
theorem walk_returns {Γ Γ' : Ctx} {args : Args Specified Γ [.val .uint, .val .uint]}
    (ret : CallRet Γ [.val .uint] Γ') {σ : State Specified Γ}
    {a : TEnv Specified σ.H [.val .uint, .val .uint]} (ha : args.evalT σ = .ok a)
    (hr : holds (σ.withEnv a) (Walk.requires ())) :
    ∃ o, Stmt.run σ (.callRec "walk" recDepth args ret (Walk.callBody recDepth ())) = .ok o :=
  (Walk.reads.call walk_measured () recDepth ret ha hr (by
    have := walk_box _ hr
    show (σ.withEnv a).env.2.1.1.toNat * 6 + ((σ.withEnv a).env.1.1.toNat * 1 + 0) < 1024
    omega)).2

/-- Every source call of `down` within its `requires` returns. -/
theorem down_returns {Γ Γ' : Ctx} {args : Args Specified Γ [.val .uint]}
    (ret : CallRet Γ [.val .uint] Γ') {σ : State Specified Γ}
    {a : TEnv Specified σ.H [.val .uint]} (ha : args.evalT σ = .ok a)
    (hr : holds (σ.withEnv a) (Down.requires .down)) :
    ∃ o, Stmt.run σ (.callRec "down" recDepth args ret (Down.callBody recDepth .down)) = .ok o :=
  (Down.reads.call down_measured .down recDepth ret ha hr (by
    have := down_box .down _ hr
    show (σ.withEnv a).env.1.1.toNat * 2 + (1 * 1 + 0) < 1024
    omega)).2

/-- info: 'Solidity.DecreasesSpec.Reads.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reads.entry

/-- info: 'Solidity.Examples.DecreasesSpec.down_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms down_returns

end Solidity.Examples.DecreasesSpec
