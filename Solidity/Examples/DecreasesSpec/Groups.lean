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
open TotalRecursion.Mutual (Pair)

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

/-- `add`, `measured_by y`. -/
decreases_group Add := addCall decls ["add" ↦ ()]

/-- `walk`, `measured_by (m, n)`. -/
decreases_group Walk := walkCall decls ["walk" ↦ ()]

/-- `down` and `step`, `measured_by (n, 1)` and `(n, 0)`. -/
decreases_group Down := downCall decls ["down" ↦ Pair.down, "step" ↦ Pair.step]

/-- error: decreases_group: the recursive group of down is [down, step] -/
#guard_msgs in
decreases_group Half := downCall decls ["down" ↦ ()]

/-- error: stay has no `decreases` clause -/
#guard_msgs in
decreases_group Stay := downCall decls ["stay" ↦ ()]

/-- error: decreases_group: Solidity.Examples.DecreasesSpec.decls is no program of a named contract -/
#guard_msgs in
decreases_group Bad := decls decls ["add" ↦ ()]

def PostParameters : Contract := contract!{
  ensures n == 0;
  function changes(uint n, uint frozen) returns (uint r) {
    if (n == 0) { return frozen; }
    { n -= 1; }
    return changes(n, frozen);
  }
  ensures \forall uint n; frozen >= n -> \result == frozen;
  function keepsReadOnly(uint n, uint frozen) returns (uint r) {
    if (n == 0) { return frozen; }
    n -= 1;
    return keepsReadOnly(n, frozen);
  }
}

def postDecls : List Clause :=
  [⟨"changes", [⟨spec!(n), none⟩]⟩, ⟨"keepsReadOnly", [⟨spec!(n), none⟩]⟩]

def changesCall := sol[PostParameters]{ uint z = changes(3, 4); }
def keepsReadOnlyCall := sol[PostParameters]{ uint z = keepsReadOnly(3, 4); }

/-- error: decreases_group: changes writes parameter "n", which its postcondition reads -/
#guard_msgs in
decreases_group Changes := changesCall postDecls ["changes" ↦ ()]

-- This writes the parameter n, but the quantified n is a different binding.
decreases_group KeepsReadOnly := keepsReadOnlyCall postDecls ["keepsReadOnly" ↦ ()]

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
    σ.env.2.1.1.toNat < 101 ∧ σ.env.1.1.toNat < 6 := by
  have hm : σ.env.2.1.1 ≤ 100 := of_decide_eq_true (Option.some.inj h.1)
  have hn : σ.env.1.1 ≤ 5 := of_decide_eq_true (Option.some.inj h.2)
  omega

theorem walk_measured : Walk.Measured fun _ => .pure where
  defined _ σ h := ⟨_, rfl, (walk_box σ h).1, (walk_box σ h).2, trivial⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Walk] at ih ⊢
    frame_by ih [.user "n", .user "m"]
  unbounded _ d s t h := by dsimp only [Walk] at h ⊢; unbounded h

theorem down_box (i : Pair) (σ : State Specified [.val .uint]) (h : holds σ (Down.requires i)) :
    σ.env.1.1.toNat < 101 := by
  have : σ.env.1.1 ≤ 100 := match i with
    | .down => of_decide_eq_true (Option.some.inj h)
    | .step => of_decide_eq_true (Option.some.inj h.1)
  omega

theorem down_measured : Down.Measured fun _ => .pure where
  defined i σ h := by cases i <;> exact ⟨_, rfl, down_box _ σ h, Nat.le_of_ble_eq_true rfl, trivial⟩
  frame i d t r ih := by
    cases i with
    | down => replace ih := ih .step; dsimp only [Down] at ih ⊢; frame_by ih [.user "n"]
    | step => replace ih := ih .down; dsimp only [Down] at ih ⊢; frame_by ih [.user "n"]
  unbounded i d s t h := by cases i <;> dsimp only [Down] at h ⊢ <;> unbounded h

/-! ## Calls

Of the bodies the groups' programs run (`Add.source_add`, `Walk.source_walk`,
`Down.source_down`), from any state, with any arguments that meet `requires`. -/

variable {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') {σ : State Specified Γ}
  {args : Args Specified Γ [.val .uint, .val .uint]} {a : TEnv Specified σ.H [.val .uint, .val .uint]}

theorem add_returns (ha : args.evalT σ = .ok a) (hr : holds (σ.withEnv a) (Add.requires ())) :
    ∃ o, Stmt.run σ (.callRec "add" recDepth args ret (Add.callBody recDepth ())) = .ok o :=
  (Add.reads.call add_measured () recDepth ret ha hr (by
    have : (σ.withEnv a).env.1.1 ≤ 1000 := of_decide_eq_true (Option.some.inj hr.2)
    show (σ.withEnv a).env.1.1.toNat * 1 + 0 < 1024
    omega)).2

/-- At most `100 * 6 + 5` tuples are below the measure, by the clause's bounds. -/
theorem walk_returns (ha : args.evalT σ = .ok a) (hr : holds (σ.withEnv a) (Walk.requires ())) :
    ∃ o, Stmt.run σ (.callRec "walk" recDepth args ret (Walk.callBody recDepth ())) = .ok o :=
  (Walk.reads.call walk_measured () recDepth ret ha hr (by
    have := walk_box _ hr
    show (σ.withEnv a).env.2.1.1.toNat * 6 + ((σ.withEnv a).env.1.1.toNat * 1 + 0) < 1024
    omega)).2

theorem down_returns {args : Args Specified Γ [.val .uint]} {a : TEnv Specified σ.H [.val .uint]}
    (ha : args.evalT σ = .ok a) (hr : holds (σ.withEnv a) (Down.requires .down)) :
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
