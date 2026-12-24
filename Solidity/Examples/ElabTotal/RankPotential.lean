import Solidity.Correctness.Elab.KnotStable.RankPotential.Conflicts
import Solidity.Correctness.Elab.KnotStable.RankPotential.Weight

/-! `RankPotential.weight` evaluated at one contract, by `decide` in the kernel, and the
axioms of the conflicts between landed bounds. No program is elaborated here, and no
decrease bound is proved. -/
namespace Solidity.Examples.ElabTotal.RankPotential
open Semantics ElabKnotLaws.RankPotential

private def C : Contract where
  vars := []
  funs := [("f", { params := [], body := [] }), ("g", { params := [], body := [] })]

private def x : RawExpr := .name "x"
private def y : RawExpr := .name "y"

/-- The weights of `x ** y`, `Person({age: x, account: y})`, `Person(y, x)` and `f(g(x))`:
a named construction is above its positional call. -/
example : [weight C (.binop .pow x y), weight C (.named "Person" ["age", "account"] [x, y]),
    weight C (.call "Person" [y, x]), weight C (.call "f" [.call "g" [x]])] =
    [65, 23, 21, 41] := by decide +kernel

/-- info: 'Solidity.ElabKnotLaws.RankPotential.named_redirect_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named_redirect_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.dispatch_literal_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms dispatch_literal_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.prepared_length_conflict' depends on axioms: [propext] -/
#guard_msgs in #print axioms prepared_length_conflict
/-- info: 'Solidity.ElabKnotLaws.RankPotential.memberCount_named' depends on axioms: [propext] -/
#guard_msgs in #print axioms memberCount_named
/-- info: 'Solidity.ElabKnotLaws.RankPotential.uncheck_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uncheck_weight

end Solidity.Examples.ElabTotal.RankPotential
