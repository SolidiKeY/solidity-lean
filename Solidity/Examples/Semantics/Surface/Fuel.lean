import Solidity.Semantics.Surface.Lower
import Solidity.Semantics.Surface.RunFuel

/-!
# Surface loops run by the kernel

Fixed programs over two `uint` locals `x` and `y`, run with fuel 8 in the
kernel: the source by `XProg.runTopF`, its lowering (`XProg.lowerLoops`) by
`Stmt.runF`.  Each run equation is `Eq.refl`, which only the kernel evaluates
(`kernel_rfl`): the elaborator's `rfl` runs out of memory on these runs.
`Runs X σ r` says both give `r`, written out with the final locals; where `r`
is not `diverge`, `Runs.typed` carries that to the typed runs.  This is a
check of fixed inputs, not the lowering's correctness (`LowerLoopsCorrect`).
-/

namespace Solidity.SurfaceFuel

open Lean Meta Elab Tactic in
/-- Closes `a = b` by `Eq.refl a`, left to the kernel to check when the
declaration is added. -/
local elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

def C0 : Contract := {vars := []}

/-- The locals `x` (innermost) and `y`. -/
abbrev G : Ctx := [.val .uint, .val .uint]

def x : Idx G (.val .uint) := .here
def y : Idx G (.val .uint) := .there .here

/-- The state with `x` and `y` at the given values. -/
def st (a b : Int) (ha : PrimTy.uint.inRange a = true := by decide)
    (hb : PrimTy.uint.inRange b = true := by decide) : State C0 G :=
  { storage := Storage.init C0, H := [], heap := Heap.empty, env := (⟨a, ha⟩, ⟨b, hb⟩, ()) }

/-- A run that ends normally with `x` and `y` at the given values. -/
def ends (a b : Int) (ha : PrimTy.uint.inRange a = true := by decide)
    (hb : PrimTy.uint.inRange b = true := by decide) : TRes (Out C0 [] G) :=
  .ok ⟨st a b ha hb, List.prefix_refl _⟩

/-- The source with fuel 8 and its lowering with fuel 8 both give `r`. -/
def Runs (X : XProg C0 G G) (σ : State C0 G) (r : TRes (Out C0 σ.H G)) : Prop :=
  ∃ s, X.lowerLoops = .ok s ∧ X.runTopF 8 σ = r ∧ s.runF 8 σ = r

/-- The source and its lowering agree, fuel 8. -/
theorem Runs.agree {X : XProg C0 G G} {σ : State C0 G} {r : TRes (Out C0 σ.H G)}
    (h : Runs X σ r) : ∃ s, X.lowerLoops = .ok s ∧ X.runTopF 8 σ = s.runF 8 σ :=
  let ⟨s, hs, hX, hr⟩ := h
  ⟨s, hs, hX.trans hr.symm⟩

/-- An outcome other than `diverge` is that of both typed runs. -/
theorem Runs.typed {X : XProg C0 G G} {σ : State C0 G} {r : TRes (Out C0 σ.H G)}
    (h : Runs X σ r) (hr : r ≠ .error .diverge) :
    ∃ s, X.lowerLoops = .ok s ∧ X.runTop σ = r ∧ s.run σ = r :=
  let ⟨s, hs, hX, hs'⟩ := h
  ⟨s, hs, XProg.runTop_of_runTopF hX hr,
    ((Stmt.runF_approx 8 s σ).eq (hs' ▸ hr)).symm.trans hs'⟩

/-! ## The programs -/

def lit (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : Val C0 G .uint :=
  .simple (.lit n h)

/-- `i == n`. -/
def eq (i : Idx G (.val .uint)) (n : Val C0 G .uint) : Val C0 G .bool :=
  .binop .eqB rfl rfl (.simple (.local i)) n

/-- `i < n`. -/
def lt (i : Idx G (.val .uint)) (n : Val C0 G .uint) : Val C0 G .bool :=
  .binop .lt rfl rfl (.simple (.local i)) n

/-- `i++`. -/
def inc (i : Idx G (.val .uint)) : Stmt C0 G G := .incDec .postInc rfl (.local i)

/-- A sequence of statements that declare nothing. -/
def seq : List (XStmt C0 G G) → XProg C0 G G
  | [] => .nil
  | s :: ss => .cons s (seq ss)

/-- `if (c) s`. -/
def when (c : Val C0 G .bool) (s : XStmt C0 G G) : XStmt C0 G G := .ite c (seq [s]) .nil

/-- `for (; c; x++) { … }`. -/
def for_ (c : Val C0 G .bool) (body : List (XStmt C0 G G)) : XStmt C0 G G :=
  .loop .auto .nil c (seq body) (.cons (inc x) .nil)

/-- `do { … } while (c);`. -/
def do_ (body : List (XStmt C0 G G)) (c : Val C0 G .bool) : XStmt C0 G G :=
  .doWhile .auto (seq body) .nil c

/-- `for (; x < 5; x++) { if (x == 2) break; y++; }  y++;` -/
def forBreak : XProg C0 G G :=
  seq [for_ (lt x (lit 5)) [when (eq x (lit 2)) .brk, .stmt (inc y)], .stmt (inc y)]

theorem forBreak_runs : Runs forBreak (st 0 0) (ends 2 3) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `for (; x < 4; x++) { if (x == 2) continue; y++; }  y++;` -/
def forContinue : XProg C0 G G :=
  seq [for_ (lt x (lit 4)) [when (eq x (lit 2)) .cont, .stmt (inc y)], .stmt (inc y)]

theorem forContinue_runs : Runs forContinue (st 0 0) (ends 4 4) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `for (; x < 5; x++) { if (x == 2) return; y++; }  y++;` -/
def forReturn : XProg C0 G G :=
  seq [for_ (lt x (lit 5)) [when (eq x (lit 2)) .ret, .stmt (inc y)], .stmt (inc y)]

theorem forReturn_runs : Runs forReturn (st 0 0) (ends 2 2) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `do { x++; if (x == 2) break; y++; } while (x < 5);  y++;` -/
def doBreak : XProg C0 G G :=
  seq [do_ [.stmt (inc x), when (eq x (lit 2)) .brk, .stmt (inc y)] (lt x (lit 5)), .stmt (inc y)]

theorem doBreak_runs : Runs doBreak (st 0 0) (ends 2 2) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `do { x++; if (x == 2) continue; if (x == 4) continue; y++; } while (x < 4);  y++;`:
the first `continue` goes on with the loop, the second meets a false condition. -/
def doContinue : XProg C0 G G :=
  seq [do_ [.stmt (inc x), when (eq x (lit 2)) .cont, when (eq x (lit 4)) .cont, .stmt (inc y)]
    (lt x (lit 4)), .stmt (inc y)]

theorem doContinue_runs : Runs doContinue (st 0 0) (ends 4 3) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `do { x++; if (x == 2) return; y++; } while (x < 5);  y++;` -/
def doReturn : XProg C0 G G :=
  seq [do_ [.stmt (inc x), when (eq x (lit 2)) .ret, .stmt (inc y)] (lt x (lit 5)), .stmt (inc y)]

theorem doReturn_runs : Runs doReturn (st 0 0) (ends 2 1) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `for (; x < 3; x++) { do { y++; break; } while (true); }`: the `break`
ends the inner loop only. -/
def nestedBreak : XProg C0 G G :=
  seq [for_ (lt x (lit 3)) [do_ [.stmt (inc y), .brk] (.simple (.bool true))]]

theorem nestedBreak_runs : Runs nestedBreak (st 0 0) (ends 3 3) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `for (; x < 5; x++) { if (x == 2) revert(); }` -/
def loopRevert : XProg C0 G G :=
  seq [for_ (lt x (lit 5)) [when (eq x (lit 2)) (.stmt .revert)]]

theorem loopRevert_runs : Runs loopRevert (st 0 0) (.error .revert) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `for (; x < 5; x++) { assert(x < 2); }` -/
def loopAssert : XProg C0 G G :=
  seq [for_ (lt x (lit 5)) [.stmt (.assert (lt x (lit 2)))]]

theorem loopAssert_runs : Runs loopAssert (st 0 0) (.error .panic) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- `for (; true; ) {}` is not done at fuel 8: both runs say `diverge`,
which claims nothing of the typed run (`Runs.typed`). -/
def spin : XProg C0 G G := seq [.loop .auto .nil (.simple (.bool true)) .nil .nil]

theorem spin_runs : Runs spin (st 0 0) (.error .diverge) :=
  ⟨_, rfl, by kernel_rfl, by kernel_rfl⟩

/-- On one program, the agreement with fuel. -/
theorem forBreak_agree : ∃ s, forBreak.lowerLoops = .ok s ∧
    forBreak.runTopF 8 (st 0 0) = s.runF 8 (st 0 0) := forBreak_runs.agree

/-- On one program, the typed runs. -/
theorem forBreak_typed : ∃ s, forBreak.lowerLoops = .ok s ∧
    forBreak.runTop (st 0 0) = ends 2 3 ∧ s.run (st 0 0) = ends 2 3 :=
  forBreak_runs.typed nofun

/-! ## Axioms -/

/-- info: 'Solidity.XStmt.run_of_runF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XStmt.run_of_runF

/-- info: 'Solidity.XProg.run_of_runF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.run_of_runF

/-- info: 'Solidity.XProg.runTop_of_runTopF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms XProg.runTop_of_runTopF

/-- info: 'Solidity.SurfaceFuel.nestedBreak_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nestedBreak_runs

end Solidity.SurfaceFuel
