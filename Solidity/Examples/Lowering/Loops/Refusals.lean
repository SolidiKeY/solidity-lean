import Solidity.Correctness.Lowering.Loops.Refusals

/-!
# What `lowerLoops` refuses, by example

For each source of errors in `Correctness/Lowering/Loops/Refusals.lean`, refused programs
and accepted neighbours. The kernel cannot evaluate `RawStmt.hasJump` (`RawStmt.anyDeep` is
a `partial def`), so its values are hypotheses there and `#guard`s run them.
-/

namespace Solidity.Examples.Lowering.Loops.Refusals

open Solidity Solidity.Correctness.Lowering.Loops.Refusals

variable [FreshNames]

private def c : RawExpr := .name "c"
private def loop (b : List RawStmt) : RawStmt := .whileLoop {} c b
private def try_ (ok err pnc other : List RawStmt) : RawStmt :=
  .tryCall (.name "a") "f" [] [] ok err none pnc other

/-- `b` in each block a statement other than a loop has. -/
private def places (b : List RawStmt) : List RawStmt :=
  [.block b, .unchecked b, .checked .checking b, .ite c b [], .ite c [] b,
    try_ b [] [] [], try_ [] b [] [], try_ [] [] b [], try_ [] [] [] b]

/-- Refused in every place, two blocks deep. -/
example (rs : Option (List String)) (j : RawStmt) (hj : j = .brk ∨ j = .cont) :
    ∀ s ∈ places [.block [j]], Refused (lowerLoops rs [s]) := by
  have h : (places [.block [j]]).all (fun s => strayList [s]) = true := by
    rcases hj with rfl | rfl <;> rfl
  exact fun s hs => lowerLoops_refuses_stray rs [s] (List.all_eq_true.1 h s hs)

/-- Accepted in every place when a loop is around the jump. -/
example (rs : Option (List String)) (j : RawStmt) (hj : j = .brk ∨ j = .cont) :
    ∀ s ∈ places [loop [.block [j]]], Succeeds (lowerLoops rs [s]) := by
  have h : (places [loop [.block [j]]]).all (fun s => acceptedList rs false [s]) = true := by
    rcases hj with rfl | rfl <;> rfl
  exact fun s hs => lowerLoops_succeeds rs [s] (List.all_eq_true.1 h s hs)

/-- Outside every loop, a `break` after a `return` is still read. -/
example : Refused (lowerLoops (some []) [.ret none, .brk]) := lowerLoops_refuses_stray _ _ rfl

/-- `while (c) { try a.f() { b } … }`, a `break` of a loop inside the `try` included
(`b` is `while (c) { break; }`), though that one is not misplaced. -/
example (rs : Option (List String)) (b : List RawStmt) (h : (try_ b [] [] []).hasJump = true) :
    Refused (lowerLoops rs [loop [try_ b [] [] []]]) := by
  simp only [try_] at h
  simpa [acceptedList, acceptedStmt, errorSource, loop, try_, h]
    using lowerLoops_decided rs [loop [try_ b [] [] []]]

/-- Without a jump that `try` is accepted. -/
example (rs : Option (List String)) (h : (try_ [.revert] [] [] []).hasJump = false) :
    Succeeds (lowerLoops rs [loop [try_ [.revert] [] [] []]]) := by
  simp only [try_] at h
  exact lowerLoops_succeeds rs _ (by simp [acceptedList, acceptedStmt, errorSource, loop, try_, h])

example (rs) (s : RawStmt) (hs : (s matches .tryCall ..) = true) (h : s.hasJump = true) :=
  lowerStmt_refuses_try rs s hs h { inLoop := true } rfl
#guard (try_ [.brk] [] [] []).hasJump
#guard (try_ [loop [.brk]] [] [] []).hasJump
#guard !(try_ [.revert] [] [] []).hasJump

/-- For a `break` outside the loops of the `try` itself no value of `hasJump` is needed. -/
example (rs : Option (List String)) : Refused (lowerLoops rs [loop [try_ [.brk] [] [] []]]) := by
  simpa [acceptedList, acceptedStmt, errorSource, loop, try_]
    using lowerLoops_decided rs [loop [try_ [.brk] [] [] []]]

/-- `while (c) return 1;` where no function is around, or it returns nothing. -/
example (rs : Option (List String)) (h : rs = none ∨ rs = some []) :
    Refused (lowerLoops rs [loop [.ret (some (.num 1))]]) := by
  have := lowerLoops_decided rs [loop [.ret (some (.num 1))]]
  rcases h with rfl | rfl <;> exact this

/-- The same where it returns one value, and outside a loop. -/
example : Succeeds (lowerLoops (some ["r"]) [loop [.ret (some (.num 1))]]) ∧
    Succeeds (lowerLoops none [.ret (some (.num 1))]) :=
  ⟨lowerLoops_succeeds _ _ rfl, lowerLoops_succeeds _ _ rfl⟩

/-- Not read, so accepted: in a loop, a `try` with a jump after a `break`; and jumps in
a `for`'s initializer and update, though the initializer is outside every loop. -/
example (rs : Option (List String)) :
    Succeeds (lowerLoops rs [loop [.brk, try_ [.brk] [] [] []]]) ∧
    Succeeds (lowerLoops rs [.forLoop {} [.brk] none [.cont] []]) :=
  ⟨lowerLoops_decided rs [loop [.brk, try_ [.brk] [] [] []]],
    lowerLoops_decided rs [.forLoop {} [.brk] none [.cont] []]⟩

/-- info: 'Solidity.Correctness.Lowering.Loops.Refusals.lowerLoops_decided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowerLoops_decided
/-- info: 'Solidity.Correctness.Lowering.Loops.Refusals.lowerLoops_refuses_stray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowerLoops_refuses_stray
/-- info: 'Solidity.Correctness.Lowering.Loops.Refusals.lowerStmt_refuses_try' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowerStmt_refuses_try
/-- info: 'Solidity.Correctness.Lowering.Loops.Refusals.lowerLoops_succeeds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowerLoops_succeeds

end Solidity.Examples.Lowering.Loops.Refusals
