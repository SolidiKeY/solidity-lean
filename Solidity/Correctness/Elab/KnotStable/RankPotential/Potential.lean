import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Statement

/-! One concrete potential for the second component of `ElabV3.weightedRank`:
`potential C : Call → ElabScope → Nat`, with the output relation `Within C`
(an output weighs no more than its input).

Proved for `potential C`:

* `potential_memberBounds`: `MemberBounds C (Within C) (potential C)`, in full.
* `potential_structuralBounds`: the structural traversal, in full.
* `MemberBounds.version2`: version 2 of the built-in bounds, for every potential within
  `MemberBounds`.
* `potential_scopeBounds`: the four fields of `StmtBounds` on nested scopes, in full.

In restricted form:

* `own` of `StmtBounds` (`potential_ownBounds`), where the preprocessing raises no potential.
  The Stmt arm needs more: `potential` fails its decrease at an index into a `bytesN`, and
  no potential has `own` beside `MemberBounds` at `Within` (`own_conflict`).

Open here: the bounds of the call tail (`CallTailBounds`) and of `callRet` (`CallBounds`),
and that the outputs of the production knot are `Within`.
No landed bound covers loops, `try`, initialized declarations, assignments, call statements,
encoding, decoding, slices, `erc7201`, `#bytesIndex` or `#bytesPrefix…`.
A potential in `Nat` that also descends from every loop to its body puts the encoder's
statements below no cutoff common to all `AbiTy` (`HoistBuiltinDecreases.encoding_unbounded`,
which does not say which types production reaches), so the encoder may need a second component.

These are bounds on requests. They do not prove `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree

/-- The structural traversal requests only what costs less. -/
theorem potential_structuralBounds (C : Contract) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C (Within C) (potential C) sc :=
  (potential_memberBounds C).structural sc

end Solidity.ElabKnotLaws.RankPotential
