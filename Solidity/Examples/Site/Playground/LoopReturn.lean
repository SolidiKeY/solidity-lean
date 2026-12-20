import Solidity.Site.Playground.LoopReturnUnroll

/-! # Checks for `hasLoopReturn` and loop annotations

An annotated `while` with a `return` inside, and its `unrollLoops`: the
annotation is gone, the loop `return` is still seen, so `lowerBodyLoops`
renames both bodies alike. The `#guard`s run the compiled `partial def`s; the
defining equations `HasLoopReturnEq` and `HasReturnEq` are checked on the
samples. -/

namespace Solidity.Examples.Site.Playground.LoopReturn

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime
open Solidity.Site.Playground.LoopReturnProof

/-- `while (i < n) /*@ loop_invariant i <= n; decreases n - i; */ { if (i == 3) return; i++; }` -/
def annotated : RawStmt :=
  .whileLoop { inv := [.binop .le (.name "i") (.name "n")],
               dec := some (.binop .sub (.name "n") (.name "i")) }
    (.binop .lt (.name "i") (.name "n"))
    [.ite (.binop .eqB (.name "i") (.num 3)) [.ret none] [], .incDec .postInc (.name "i")]

/-- The body `{ uint i = 0; { <annotated> } while (false) i++; }`. -/
def body : List RawStmt :=
  [.decl (.named "uint256") "i" (some (.num 0)), .block [annotated],
   .whileLoop {} (.bool false) [.incDec .postInc (.name "i")]]

#guard hasLoopReturn annotated
#guard (unrollStmt annotated) matches .whileLoop {} _ _
#guard !((annotated) matches .whileLoop {} _ _)
#guard hasLoopReturn (unrollStmt annotated)
#guard (unrollStmt annotated).hasReturn && annotated.hasReturn
#guard body.any hasLoopReturn && (unrollLoops body).any hasLoopReturn
#guard !hasLoopReturn (.whileLoop {} (.bool false) [.incDec .postInc (.name "i")])
-- A `return` outside every loop is no loop `return`.
#guard !hasLoopReturn (.ite (.bool true) [.ret none] [])
#guard (RawStmt.ite (.bool true) [.ret none] []).hasReturn

/-- The samples: the statements of `body`, their blocks, and the unrolled ones. -/
def samples : List RawStmt :=
  annotated :: unrollStmt annotated :: .ite (.bool true) [.ret none] [] :: body ++ unrollLoops body

-- `HasLoopReturnEq` and `HasReturnEq` hold on the samples.
#guard samples.all fun s => hasLoopReturn s ==
  (((s matches .whileLoop .. | .forLoop .. | .doWhile .. | .loop ..) && s.hasReturn) ||
    s.blocks.any (·.any hasLoopReturn))
#guard samples.all fun s => s.hasReturn ==
  ((s matches .ret _) || s.blocks.any (·.any RawStmt.hasReturn))

/-- The theorem on the sample: the rename branch of `lowerBodyLoops` agrees. -/
example (hEq : HasLoopReturnEq) (hR : HasReturnEq) :
    (unrollLoops body).any hasLoopReturn = body.any hasLoopReturn :=
  any_hasLoopReturn_unrollLoops_of_eq hEq hR body

example (hEq : HasLoopReturnEq) (hR : HasReturnEq) :
    hasLoopReturn (unrollStmt annotated) = hasLoopReturn annotated :=
  hasLoopReturn_unrollStmt_of_eq hEq hR annotated

example (hR : HasReturnEq) : (unrollStmt annotated).hasReturn = annotated.hasReturn :=
  hasReturn_unrollStmt_of_eq hR annotated

/-- `lowerBodyLoops` renames the body and its `unrollLoops` alike. -/
example (hEq : HasLoopReturnEq) (hR : HasReturnEq) (h : body.any hasLoopReturn = true) :
    (unrollLoops body).any hasLoopReturn = true :=
  (lowerBodyLoops_cond_unrollLoops_of_eq hEq hR body).2 h

/-! ## Axioms

Within `propext`, `Classical.choice`, `Quot.sound`. -/

/--
info: 'Solidity.Site.Playground.LoopReturnProof.hasReturn_unrollStmt_of_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hasReturn_unrollStmt_of_eq

/--
info: 'Solidity.Site.Playground.LoopReturnProof.hasLoopReturn_unrollStmt_of_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms hasLoopReturn_unrollStmt_of_eq

/--
info: 'Solidity.Site.Playground.LoopReturnProof.any_hasLoopReturn_unrollLoops_of_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms any_hasLoopReturn_unrollLoops_of_eq

/--
info: 'Solidity.Site.Playground.LoopReturnProof.lowerBodyLoops_cond_unrollLoops_of_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms lowerBodyLoops_cond_unrollLoops_of_eq

end Solidity.Examples.Site.Playground.LoopReturn
