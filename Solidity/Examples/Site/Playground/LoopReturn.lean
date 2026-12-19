import Solidity.Site.Playground.LoopReturn

/-! # Checks for `hasLoopReturn` and loop annotations

An annotated `while` with a `return` inside, and its `unrollLoops`: the
annotation is gone, the loop `return` is still seen, so `lowerBodyLoops`
renames both bodies alike. `hasReturnDeep` agrees with `RawStmt.hasReturn` on
the samples. -/

namespace Solidity.Examples.Site.Playground.LoopReturn

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime
open Solidity.Site.Playground.LoopReturnProof

/-- `while (i < n) /*@ loop_invariant i <= n; decreases n - i; */ { if (i == 3) return; i++; }` -/
def annotated : RawStmt :=
  .whileLoop { inv := [.binop .le (.name "i") (.name "n")],
               dec := some (.binop .sub (.name "n") (.name "i")) }
    (.binop .lt (.name "i") (.name "n"))
    [.ite (.binop .eqB (.name "i") (.num 3)) [.ret none] [], .incDec .postInc (.name "i")]

/-- The body `{ uint i = 0; <annotated> }` nested in a block, and a loop with no `return`. -/
def body : List RawStmt :=
  [.decl (.named "uint256") "i" (some (.num 0)), .block [annotated],
   .whileLoop {} (.bool false) [.incDec .postInc (.name "i")]]

#guard hasLoopReturn annotated
#guard (unrollStmt annotated) matches .whileLoop {} _ _
#guard hasLoopReturn (unrollStmt annotated)
#guard body.any hasLoopReturn && (unrollLoops body).any hasLoopReturn
#guard !hasLoopReturn (.whileLoop {} (.bool false) [.incDec .postInc (.name "i")])
#guard !hasLoopReturn (.ite (.bool true) [.ret none] [])
-- `hasReturnDeep` is `RawStmt.hasReturn` on the samples.
#guard (annotated :: unrollStmt annotated :: body).all fun s => hasReturnDeep s == s.hasReturn
#guard hasReturnDeep (.ite (.bool true) [.ret none] []) && !hasReturnDeep (.block [])

/-- The theorem on the sample: the rename branch of `lowerBodyLoops` agrees. -/
example : (unrollLoops body).any hasLoopReturn = body.any hasLoopReturn :=
  any_hasLoopReturn_unrollLoops body

example : hasLoopReturn (unrollStmt annotated) = hasLoopReturn annotated :=
  hasLoopReturn_unrollStmt annotated

/-- `lowerBodyLoops` renames the body and its `unrollLoops` alike. -/
example : (unrollLoops body).any hasLoopReturn = true :=
  (lowerBodyLoops_cond_unrollLoops body).2 (by decide)

/-- The `return` test's equation and invariance on the sample. -/
example : hasReturnDeep annotated = ((annotated matches .ret _) ||
    annotated.blocks.any (·.any hasReturnDeep)) := hasReturnDeep_eq annotated

example : (unrollLoops body).any hasReturnDeep = body.any hasReturnDeep :=
  any_hasReturnDeep_unrollLoops body

/-! ## Axioms

Within `propext`, `Classical.choice`, `Quot.sound`. -/

/--
info: 'Solidity.Site.Playground.LoopReturnProof.hasLoopReturn_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hasLoopReturn_eq

/--
info: 'Solidity.Site.Playground.LoopReturnProof.hasLoopReturn_unrollStmt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hasLoopReturn_unrollStmt

/--
info: 'Solidity.Site.Playground.LoopReturnProof.any_hasLoopReturn_unrollLoops' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms any_hasLoopReturn_unrollLoops

/-- info: 'Solidity.Site.Playground.LoopReturnProof.hasReturnDeep_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms hasReturnDeep_eq

end Solidity.Examples.Site.Playground.LoopReturn
