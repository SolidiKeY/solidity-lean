import Solidity.Correctness.Elab.KnotStable.RankPotential

/-! `RankPotential.potential` evaluated on four small programs: a checked power,
a named struct construction, a nested call and a rewritten `unchecked` block.
Each decrease is by `decide` in the kernel, at one contract and scope; the bounds for every
program are `potential_scopeBounds`, `potential_memberBounds` and
`potential_callTailBounds`. No program is elaborated here. -/
namespace Solidity.Examples.ElabTotal.RankPotential
open Semantics ElabV2 ElabAgree ElabCaptureProof ElabKnotLaws.RankPotential

private def C : Contract where
  vars := []
  funs := [("f", { params := [], body := [] }), ("g", { params := [], body := [] })]

private def sc : ElabScope := { funs := C.funs }
private def x : RawExpr := .name "x"
private def y : RawExpr := .name "y"
private def pow : RawExpr := .binop .pow x y
private def named : RawExpr := .named "Person" ["age", "account"] [x, y]
private def positional : RawExpr := .call "Person" [y, x]
private def nested : RawExpr := .call "f" [.call "g" [x]]

/-- Open the traversal of a statement's blocks, which does not reduce; the rest is by `decide`. -/
local macro "evaluate" : tactic => `(tactic| (
  simp only [potential, stmtCharge, RawStmt.flatMapDeep, HoistCallTailDecreases.powerBlock,
    List.forall_mem_cons, List.flatMap_cons, List.flatMap_nil]
  decide +kernel))

/-- The values: `x ** y`, `Person({age: x, account: y})`, `Person(y, x)`,
`f(g(x))` and `return f(g(x));`. -/
example : [potential C true (.hoist pow) sc, potential C true (.hoist named) sc,
    potential C true (.hoist positional) sc, potential C true (.hoist nested) sc,
    potential C true (.stmt (.ret (some nested))) sc] =
    [65, 23, 21, 41, 24] := by evaluate

/-- The checked power is above each statement of the loop it writes. -/
example : ∀ s ∈ HoistCallTailDecreases.powerBlock (.named "uint256") "r" "i" x y,
    potential C true (.stmt s) sc < potential C true (.hoist pow) sc := by evaluate

/-- The named construction is above the reordered call, which is above its
allocation, its captures and its writes. -/
example : potential C true (.hoist positional) sc < potential C true (.hoist named) sc ∧
    ∀ s ∈ ElabV3.StructLiterals.writes C "Person" [y, x] "m" ++
        [.decl (.named "uint256") "a" (some x), .declMemory (.named "Account") "b" (some y)],
      potential C true (.stmt s) sc < potential C true (.hoist positional) sc := by
  simp only [potential, stmtCharge, RawStmt.flatMapDeep_eq]
  decide +kernel

/-- `return f(g(x));` is above `g(x)`, `f(g(x))` above its `.callRet`, and that above
hoisting `g(x)`. The statement does not descend to `f(g(x))` itself. -/
example : potential C true (.hoist (.call "g" [x])) sc <
      potential C true (.stmt (.ret (some nested))) sc ∧
    potential C true (.callRet "f" [.call "g" [x]] none 256 false false false false) sc <
      potential C true (.hoist nested) sc ∧
    potential C true (.hoist (.call "g" [x])) sc <
      potential C true (.callRet "f" [.call "g" [x]] none 256 false false false false) sc ∧
    ¬ potential C true (.hoist nested) sc < potential C true (.stmt (.ret (some nested))) sc := by
  evaluate

/-- `require(f());` passes the preprocessing unchanged, so `own` fails at this contract. -/
theorem no_stmtBounds [FreshNames] : ¬ StmtDecreases.StmtBounds C (potential C true) := by
  refine own_fails (sc := sc) (Γ := []) (f := "f") rfl ⟨.require (.call "f" []),
    .require (.call "f" []), .require (.call "f" []), rfl, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, fnPure, bind, pure]
    rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, bytesPure, bind, pure]
    rfl
  · simp [RawStmt.mapExprsM, narrowPure, pure, bind, Except.pure, Except.bind]

/-- `unchecked { r = x + y; }` is above `r = x +% y;`. -/
example : potential C true (.stmt (.assign (.name "r") (.binop .addW x y))) sc <
    potential C true (.stmt (.unchecked [.assign (.name "r") (.binop .add x y)])) sc := by evaluate

/-- At the knot obligation, the hoisted input of a hash may be declared. -/
example [FreshNames] (k : DecodeKnot C) (h : OutputsNeverHeavier (C := C) k) (a : RawExpr)
    (sc : ElabScope) (v) (run : Out sc ((callBodyRec C k).hoist a) v) :
    potential C true (.stmt (.declMemory (.named "bytes") "m" (some v.2))) sc <
      potential C true (.hoist (.call "keccak256" [a])) sc :=
  (potential_memberBounds C true).statement sc _ _ (.hashBytes .keccak "m" (h a sc v run))

/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_scopeBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potential_scopeBounds
/-- info: 'Solidity.Examples.ElabTotal.RankPotential.no_stmtBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_stmtBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_memberBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potential_memberBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.potential_callTailBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms potential_callTailBounds
/-- info: 'Solidity.ElabKnotLaws.RankPotential.every_output_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every_output_consistent
/-- info: 'Solidity.ElabKnotLaws.RankPotential.initializer_descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initializer_descent
/-- info: 'Solidity.ElabKnotLaws.RankPotential.named_redirect_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named_redirect_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.dispatch_literal_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms dispatch_literal_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.prepared_length_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms prepared_length_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.every_output_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms every_output_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.outputsWithin_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outputsWithin_iff
/-- info: 'Solidity.ElabKnotLaws.RankPotential.memberCount_named' depends on axioms: [propext] -/
#guard_msgs in #print axioms memberCount_named

end Solidity.Examples.ElabTotal.RankPotential
