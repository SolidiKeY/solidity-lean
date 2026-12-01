import Solidity.Syntax.Elab.KnotV2

/-! Evaluation checks, not an agreement theorem for opaque partial definitions.
The concrete source corpus of Stmts, Guard and MeasureV2 is repeated here:
Stmts' empty/two-statement blocks; Guard's assignment and revert expression;
MeasureV2's for-loop and lowered block. The adversarial callback records in
Guard are not the public knot: their ascents do not assert actual recursion
of the public elaborator. Extra cases exercise captures and error strings. -/
namespace Solidity.Examples.ElabTotal.KnotV2

open Solidity Semantics

private def C : Contract := { vars := [] }
private def decl : RawStmt := .decl (.named "uint") "x" (some (.num 1))
private def assign : RawStmt := .assign (.name "x") (.num 0)
private def rev : RawStmt := .revertErr "E" [.assign (.name "x") (.num 0)]
private def forT : RawStmt := .forLoop {} [.eval []] none [] []
private def blk : RawStmt := .block [.eval [], .loop {} (.bool true) []]

/-- Replay the two documented ascent edges at the cut boundary. The marker
callback succeeds without a cut; the cut must reject both edges. These are
adversarial callback edges, not claimed executions of the public knot. -/
private def ascentCut (parent child : RawStmt) : Except String Unit :=
  let sc : ElabScope := { funs := [], top := false }
  let marker : ElabV2.Knot ElabV2.Call (fun _ => Unit) := fun _ => pure ()
  (ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.stmt parent) sc)
    marker (.stmt child)).runFrom' sc ([], 0)

#guard match ascentCut blk forT with
  | .error e => e == ""
  | .ok _ => false
#guard match ascentCut assign rev with
  | .error e => e == ""
  | .ok _ => false
-- The reverse edges strictly decrease and therefore reach the marker.
#guard match ascentCut forT blk with
  | .ok () => true
  | .error _ => false
#guard match ascentCut rev assign with
  | .ok () => true
  | .error _ => false

/-- Named inputs make every changed result attributable to its source. -/
def corpus : List (String × List RawStmt) := [
  ("Stmts.empty", []),
  ("Stmts.two", [decl, .assign (.name "x") (.num 2)]),
  ("Guard.aS", [assign]),
  ("Guard.sS", [rev]),
  ("Guard.aS.bound", [decl, assign]),
  ("Guard.sS.bound", [decl, rev]),
  ("MeasureV2.forT", [forT]),
  ("MeasureV2.blk", [blk]),
  ("capture", [decl, .assign (.name "x") (.binop .add (.incDec .postInc (.name "x")) (.num 2))]),
  ("missing", [.assign (.name "missing") (.num 1)])]

/-- Compare the printed program, all final local names/types and fresh counter;
errors retain their full string, including the cut's empty string. -/
def printed [FreshNames] (top : Bool) (seed : Nat) (v2 : Bool) (ss : List RawStmt) :
    Except String (List String × List (String × String) × Nat) := do
  let (p, (ctx, n)) ←
    (if v2 then elabStmtsPV2 (ElabV2.rank C) C ss else elabStmtsP C ss).runFrom { funs := [], top := top } ([], seed)
  pure (p.map (fun s => s.s.toStr s.Γ.names), ctx.map (fun (x, t) => (toString x, reprStr t)), n)

/-- All inputs are checked under the default and an alternate fresh-name table. -/
def differences [FreshNames] (top : Bool) (seed : Nat) : List String :=
  corpus.filterMap fun (name, ss) => if reprStr (printed top seed false ss) == reprStr (printed top seed true ss) then none else some name

#guard differences true 1 == []
#guard differences false 0 == []
#guard differences false 1 == []

section Alternate
local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
#guard differences true 1 == []
#guard differences false 0 == []
#guard differences false 1 == []
end Alternate

/-- Time each evaluated result, forcing the full printed comparison payload. -/
def timings [FreshNames] (names : String) : IO Unit := do
  for (top, seed) in [(true, 1), (false, 0), (false, 1)] do
   for (name, ss) in corpus do
    for v2 in [false, true] do
      let start ← IO.monoNanosNow
      let result := printed top seed v2 ss
      let text := reprStr result
      let forced ← IO.mkRef text
      let stop ← IO.monoNanosNow
      IO.println s!"{names} {name} top={top} seed={seed} v2={v2}: {← forced.get}"
      IO.println s!"elapsed_ns={stop - start}"

#eval timings "default"

section AlternateTimings
local instance : FreshNames := .ofPrefixes "tmp" "ref" "idx" "mref"
#eval timings "alternate"
end AlternateTimings

end Solidity.Examples.ElabTotal.KnotV2
