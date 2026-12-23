import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsReturn.Instance

/-!
# `taclets/Loops.sol`: a `return` out of an invariant loop

`invariantReturnLeavesLoop` and `invariantReturnFromNestedLoop` stay pending: both hold in
the model (`…_valid`), and for both the invariant rule leaves two goals that are false
(`…_not_proves`).

The lowering turns `return e;` in a loop into `r = e; ret = true;` and the loop's condition
into `!ret && c`.  `whileInvariantBox` then asks

* `r == 0` of the body's end, also where the body has just returned, with `r == 7` (`r == 5`);
* the postcondition of every exit the invariant allows, also of `ret` with `r == 0`, which no
  run reaches.

Its break test removes both: an iteration that breaks goes on to the rest of the program
(`Fml.invPost`), and the exit assumes no break (`Fml.invHyp`).  `lowerLoops` asks for it (the
annotation's `brk`) where the body may `break`, not where it may `return`.  A loop annotated
with an invariant has no other step (`loopStep`).
-/

open Solidity Solidity.Tools Solidity.Taclets.LoopsReturn
open scoped Scoped

namespace Solidity.Taclets.LoopsReturn

/-- The contract's initial storage, no local. -/
def σ0 : State Solkey.Taclets.Loops [] :=
  ({ st := Storage.init Solkey.Taclets.Loops, args := [] } : Cand Solkey.Taclets.Loops).tstate _

/-! ## `findThree`: `if (i == 3) return 7;` under `i <= n && i <= 3 && r == 0` -/

/-- Left of `invariantReturnLeavesLoop`, "invariant preserved" where `!ret` is false
after the body: `…, {anon(r, ret, i)}, i <= n && i <= 3 && r == 0, !ret && i < n,
{r := i == 3 ? 7 : r}, {ret := i == 3 ? true : ret}, !ret = false ⟹
i <= n && i <= 3 && r == 0`. -/
def returnLeavesLoopPreserved : Prop :=
  residual% leaf2 Solkey.Taclets.Loops.invariantReturnLeavesLoop.problem

/-- The leaf is false at `n = 4` and the head `i = 3`, `r = 0`, `ret = false`: the body
leaves `r = 7`. -/
theorem returnLeavesLoopPreserved_not_proves : ¬ returnLeavesLoopPreserved :=
  not_proves [4] [fun | 1 => some 3 | _ => some 0] σ0 (by decide +kernel)

/-- Left of `invariantReturnLeavesLoop`, "use case": `…, {anon(r, ret, i)},
i <= n && i <= 3 && r == 0, (!ret && i < n) = false, {r := ret ? r : 1} ⟹ r == 7`. -/
def returnLeavesLoopExit : Prop :=
  residual% leaf3 Solkey.Taclets.Loops.invariantReturnLeavesLoop.problem

/-- The leaf is false at `n = 4` and the head `i = 0`, `r = 0`, `ret = true`. -/
theorem returnLeavesLoopExit_not_proves : ¬ returnLeavesLoopExit :=
  not_proves [4] [fun | 0 => some 1 | _ => some 0] σ0 (by decide +kernel)

/-- `invariantReturnLeavesLoop`, its loop unwound: the fourth iteration returns. -/
def returnLeavesLoopUnwound : Fml Solkey.Taclets.Loops [] :=
  unwound% 4 Solkey.Taclets.Loops.invariantReturnLeavesLoop.problem

theorem returnLeavesLoopUnwound_proved : ⊢ returnLeavesLoopUnwound := by
  sol_prove (steps := 512)

/-- **`invariantReturnLeavesLoop` holds in the model**: a loop's annotation plays no part in
its run (`Stmt.runSt_loop_ann`). -/
theorem returnLeavesLoop_valid :
    Fml.Valid Solkey.Taclets.Loops.invariantReturnLeavesLoop.problem :=
  returnLeavesLoopUnwound_proved.fmlValid

/-! ## `returnFromInnerLoop`: `if (i == 1 && j == 1) return 5;` under `j <= 2 && r == 0` -/

/-- Left of `invariantReturnFromNestedLoop`, the inner loop's "invariant preserved"
where `i == 1` and `!ret` is false after the body: `…, {anon(r, ret, i)}, i <= n && r == 0,
!ret && i < n, {j := 0}, {anon(r, ret, j)}, j <= 2 && r == 0, !ret && j < 2, i == 1,
{r := j == 1 ? 5 : r}, {ret := j == 1 ? true : ret}, !ret = false ⟹ j <= 2 && r == 0`. -/
def returnFromNestedLoopPreserved : Prop :=
  residual% leaf3 Solkey.Taclets.Loops.invariantReturnFromNestedLoop.problem

/-- The leaf is false at `n = 2` and the heads `i = 1`, `j = 1`, both with `r = 0`,
`ret = false`: the inner body leaves `r = 5`. -/
theorem returnFromNestedLoopPreserved_not_proves : ¬ returnFromNestedLoopPreserved :=
  not_proves [2] [fun | 1 => some 1 | _ => some 0, fun | 0 => some 1 | _ => some 0] σ0
    (by decide +kernel)

/-- Left of `invariantReturnFromNestedLoop`, the outer loop's "use case" where `r == 5` is
false: `…, {anon(r, ret, i)}, i <= n && r == 0, (!ret && i < n) = false,
{r := ret ? r : 2}, (r == 5) = false ⟹ r == 2`. -/
def returnFromNestedLoopExit : Prop :=
  residual% leaf9 Solkey.Taclets.Loops.invariantReturnFromNestedLoop.problem

/-- The leaf is false at `n = 2` and the head `i = 0`, `r = 0`, `ret = true`. -/
theorem returnFromNestedLoopExit_not_proves : ¬ returnFromNestedLoopExit :=
  not_proves [2] [fun | 0 => some 1 | _ => some 0] σ0 (by decide +kernel)

/-- `invariantReturnFromNestedLoop`, its loops unwound: the second iteration of the outer
returns from the second of the inner. -/
def returnFromNestedLoopUnwound : Fml Solkey.Taclets.Loops [] :=
  unwound% 2 Solkey.Taclets.Loops.invariantReturnFromNestedLoop.problem

theorem returnFromNestedLoopUnwound_proved : ⊢ returnFromNestedLoopUnwound := by
  sol_prove (steps := 512)

/-- **`invariantReturnFromNestedLoop` holds in the model.** -/
theorem returnFromNestedLoop_valid :
    Fml.Valid Solkey.Taclets.Loops.invariantReturnFromNestedLoop.problem :=
  returnFromNestedLoopUnwound_proved.fmlValid

/--
info: 'Solidity.Taclets.LoopsReturn.returnLeavesLoopPreserved_not_proves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms returnLeavesLoopPreserved_not_proves

/--
info: 'Solidity.Taclets.LoopsReturn.returnLeavesLoopExit_not_proves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms returnLeavesLoopExit_not_proves

/-- info: 'Solidity.Taclets.LoopsReturn.returnLeavesLoop_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returnLeavesLoop_valid

/--
info: 'Solidity.Taclets.LoopsReturn.returnFromNestedLoopPreserved_not_proves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms returnFromNestedLoopPreserved_not_proves

/--
info: 'Solidity.Taclets.LoopsReturn.returnFromNestedLoopExit_not_proves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms returnFromNestedLoopExit_not_proves

/-- info: 'Solidity.Taclets.LoopsReturn.returnFromNestedLoop_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms returnFromNestedLoop_valid

end Solidity.Taclets.LoopsReturn
