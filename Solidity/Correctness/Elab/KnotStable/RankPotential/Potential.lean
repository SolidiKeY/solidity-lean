import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Builtin

/-! One concrete potential for the second component of `ElabV3.weightedRank`:
`potential C : Call → ElabScope → Nat`, with the output relation `Within C`
(an output weighs no more than its input).

Proved for `potential C`:

* `potential_memberBounds`: `MemberBounds C (Within C) (potential C)`, in full.
* `potential_structuralBounds`: the structural traversal, in full.
* `MemberBounds.version2`: version 2 of the built-in bounds, for every potential within
  `MemberBounds`.

Open here: the bounds of statements (`StmtBounds`), of the call tail (`CallTailBounds`) and
of `callRet` (`CallBounds`); requests of loops and of `try`, which have no landed bound;
that the outputs of the production knot are `Within`. The encoder is outside every
potential in `Nat`: `HoistBuiltinDecreases.encoding_unbounded` refutes its descent from
loops to bodies, so that route needs a second component.

These are bounds on requests. They do not prove `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree

/-- The structural traversal requests only what costs less. -/
theorem potential_structuralBounds (C : Contract) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C (Within C) (potential C) sc :=
  (potential_memberBounds C).structural sc

end Solidity.ElabKnotLaws.RankPotential
