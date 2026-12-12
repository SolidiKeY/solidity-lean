import Solidity.Site.Playground.LowerUnroll

/-! # Checks for `lowerLoops` on a body and on its `unrollLoops`

Controls for `Solidity.Site.Playground.LowerUnroll`: both sides run on an
annotated `for` with a nested `return`, and on an annotated `while` with `i++`
in its condition, the separating example: there the two sides differ after the
erasure, and the unrolled side is the lowering of the rewritten loop. -/

namespace Solidity.Examples.Site.Playground.LowerUnroll

open Solidity Solidity.Tools.DirectRuntime Solidity.Site.Playground.LowerUnrollProof

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

def spec : RawLoopSpec := { inv := [.name "ok"], dec := some (.name "n") }
/-- `i++ < n`. -/
def cond : RawExpr := .binop .lt (.incDec .postInc (.name "i")) (.name "n")
def body : List RawStmt := [.ite (.name "b") [.ret (some (.name "i"))] [.cont]]

/-- An annotated `for` with a nested `return` and a `continue`. -/
def forBody : List RawStmt :=
  [.forLoop spec [.decl (.named "uint") "i" (some (.num 0))] (some (.binop .lt (.name "i") (.name "n")))
     [.incDec .postInc (.name "i")] body, .ret (some (.num 0))]
/-- An annotated `while` with `i++` in its condition, and `lowerLoop`'s rewrite of it. -/
def whileBody : List RawStmt := [.whileLoop spec cond body]
def rewritten : List RawStmt := [.whileLoop spec (.bool true) [.ite (.unop .not cond) [.brk] [], .block body]]

/-- `lowerLoops` run, its output erased and printed; `none` for an error. -/
def run (ss : List RawStmt) : Option String :=
  ((lowerLoops (some ["r"]) ss).runFrom' { funs := [] } ([], 0)).toOption.map fun out => reprStr (eraseSpecs out)

/-! The precondition: the `for` has it; the annotated effectful `while` does
not, and unrolled (unannotated) it has. `decide` where no `while` is met:
`RawExpr.hasIncDec` is by well-founded recursion, which `decide` does not unfold. -/
example : unrollCommutes forBody = true := by decide
example : unrollCommutes whileBody = false := by
  simp [unrollCommutes, unrollCommutesStmt, whileBody, cond, spec, loopAnnotated, RawExpr.hasIncDec, RawExpr.any]
example : unrollCommutes (unrollLoops whileBody) = true := by
  simp [unrollCommutes, unrollCommutesStmt, whileBody, body, unrollLoops, unrollStmt, loopAnnotated]

/-! Both sides run. On the `for` they agree (`lowerLoops_unrollLoops`). -/
#guard (run forBody).isSome && run (unrollLoops forBody) == run forBody

/-! The separating example: on the annotated effectful `while` they differ, and
the unrolled side is the rewritten loop's (`lowerStmt_unroll_effectful`). -/
#guard (run whileBody).isSome && run (unrollLoops whileBody) != run whileBody
#guard run (unrollLoops whileBody) == run rewritten

/-! A `try` in a loop: the `hasJump` conjunct of `unrollCommutes` is true when
run; the kernel cannot evaluate it (`RawStmt.anyDeep` is a `partial def`). -/
#guard unrollCommutes [.whileLoop spec (.bool true) [.tryCall (.name "o") "f" [] [] forBody [] none [] []]]

/-! The unrolled body's names are among the body's: the annotation's go. -/
#guard RawStmt.namesList (unrollLoops whileBody) == ["i", "n", "b", "i"] &&
  RawStmt.namesList whileBody == ["ok", "n", "i", "n", "b", "i"]

/-! ## Axioms -/

/-- info: 'Solidity.Site.Playground.LowerUnrollProof.lowerLoops_unrollLoops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowerLoops_unrollLoops
/-- info: 'Solidity.Site.Playground.LowerUnrollProof.lowerStmt_unroll_effectful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowerStmt_unroll_effectful
/-- info: 'Solidity.Site.Playground.LowerUnrollProof.namesList_unrollLoops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms namesList_unrollLoops

end Solidity.Examples.Site.Playground.LowerUnroll
