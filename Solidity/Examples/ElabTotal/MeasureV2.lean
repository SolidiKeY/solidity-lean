import Solidity.Examples.ElabTotal.Guard
import Solidity.Syntax.Elab.MeasureV2

/-!
# Checks: the v2 measure of the elaborator knot

* The knot of a functional (`ElabV2.fix`) runs, satisfies its equation where
  the functional is stable, and admits induction over its runs (`down`).
* The two documented cycles are ascents in `ElabV2.rank`: `forT` is above its
  lowering `blk`, and `x = 0;` is below the expression `x = 0`, so neither
  `elabStmtP blk → forT` nor `x = 0; → revert E(x = 0);` is a decrease.
* The call arm's body scopes (`ElabAgree.elabCallRetCore_agree`) are below it.
-/

namespace Solidity.Examples.ElabTotalMeasureV2

open Solidity Semantics ElabV2 ElabCallHeight ElabLoopMeasure
open Solidity.Examples.ElabTotalMeasure Solidity.Examples.ElabTotalGuard

section Knot

/-- A functional with one entry per number: `n + 1` calls `n`. -/
def down (k : Knot Nat fun _ => Nat) : Knot Nat fun _ => Nat
  | 0 => pure 0
  | n + 1 => k n

/-- The entry itself as its measure. -/
def byEntry (n : Nat) (_ : ElabScope) : Nat := n

#guard match (fix byEntry down 5).runFrom' sc0 ([], 0) with
  | .ok n => n == 0
  | .error _ => false

/-- `down` calls below its entry, so its knot satisfies its equation. -/
example : fix byEntry down = down (fix byEntry down) := by
  refine fix_fixed fun n sc => ?_
  cases n with
  | zero => rfl
  | succ n => exact if_pos (Nat.lt_succ_self n)

/-- Induction over the knot's runs, with no decrease: every entry returns `0`. -/
example : Sat (fun _ _ _ b _ => b = 0) (fix byEntry down) := by
  refine fix_induction _ fun K hK n sc st b st' m m' hr => ?_
  cases n with
  | zero => cases hr; rfl
  | succ n => exact hK n sc st b st' m m' hr

end Knot

section Cycles

/-- et3a's cycle: the lowered block is below its `for` loop (one source loop
fewer), so `elabStmtP blk → forT` is not a decrease. -/
example : WellFoundedRelation.rel (rank C0 (.stmt blk) sc0) (rank C0 (.stmt forT) sc0) :=
  rank_stmt C0 sc0 (.inl rfl) (.inl (by decide))

example : ¬ WellFoundedRelation.rel (rank C0 (.stmt forT) sc0) (rank C0 (.stmt blk) sc0) := by
  decide

/-- et3b's cycle: `revert E(x = 0);` is above the expression `x = 0`, which is
above the statement `x = 0;` it writes; so `x = 0; → revert E(x = 0);` is not
a decrease. -/
example : WellFoundedRelation.rel (rank C0 (.hoist aE) sc0) (rank C0 (.stmt sS) sc0) :=
  rank_own C0 sc0 (List.mem_cons_self ..)

example : WellFoundedRelation.rel (rank C0 (.stmt aS) sc0) (rank C0 (.hoist aE) sc0) :=
  rank_written C0 sc0 (.inl rfl) rfl (by decide)

example : ¬ WellFoundedRelation.rel (rank C0 (.stmt sS) sc0) (rank C0 (.stmt aS) sc0) := by
  decide

end Cycles

section CallArm

variable (C : Contract) (sc sc' : ElabScope) (s : RawStmt) (f : String) (args : List RawExpr)
  (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)

/-- The inlined body's scope (`elabCallRetCore_agree`, `hin`). -/
example (ht : sc'.top = false) (hr : sc'.recs = sc.recs)
    (h : ctor = true ∨ ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i) :
    WellFoundedRelation.rel (rank C (.stmt s) sc')
      (rank C (.callRet f args res resW targets ctor resNew selfFrame) sc) :=
  rank_body C sc sc' s f args res resW targets ctor resNew selfFrame ht (.inl ⟨hr, h⟩)

/-- A recursive callee's fresh frame (`elabCallRetCore_agree`, `hfr`). -/
example (hrec : isRecursiveC C f = true) (hn : sc.recs.find? (·.name == f) = none)
    (rf : RecFrame) (hf : rf.name = f) (ht : sc'.top = false) (hr : sc'.recs = rf :: sc.recs) :
    WellFoundedRelation.rel (rank C (.stmt s) sc')
      (rank C (.callRet f args res resW targets ctor resNew selfFrame) sc) :=
  rank_body C sc sc' s f args res resW targets ctor resNew selfFrame ht
    (.inr ⟨hrec, hn, rf, hf, hr⟩)

/-- A `while` loop's lowering, in a branch's scope. -/
example [FreshNames] (a : RawLoopSpec) (c : RawExpr) (b out : List RawStmt) (st st' : ECtx × Nat)
    (m m' : CallMemo)
    (h : (((lowerLoops none [.whileLoop a c b]).run sc).run st).run m = .ok ((out, st'), m'))
    (s' : RawStmt) (hs : s' ∈ out) :
    WellFoundedRelation.rel (rank C (.stmt s') { sc with top := false })
      (rank C (.stmt (.whileLoop a c b)) sc) :=
  rank_lowered C none _ rfl sc st st' m m' out h (callRank_branch C sc) hs

end CallArm

end Solidity.Examples.ElabTotalMeasureV2
