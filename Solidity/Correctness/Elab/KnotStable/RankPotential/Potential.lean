import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Statement
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.CallTail
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Conflicts
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Passes
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Loop

/-! One concrete potential for the second component of `ElabV3.weightedRank`:
`potential C : Call → ElabScope → Nat`, with the output relation `Within C`
(an output weighs no more than its input).

Proved for `potential C`:

* `potential_memberBounds`: `MemberBounds C (Within C) (potential C)`, in full.
* `potential_structuralBounds`: the structural traversal, in full.
* `MemberBounds.version2`: version 2 of the built-in bounds, for every potential within
  `MemberBounds`.
* `potential_scopeBounds`: the fields `block`, `branch`, `unchecked` and `checked` of
  `StmtBounds`, in full; `potential_message`: its field `message`.
* `potential_callStatement`: a statement that calls a declared function costs more than the call.

In restricted form:

* `own` of `StmtBounds` (`potential_ownBounds`), where the preprocessing raises no potential.
  The Stmt arm needs more: `potential` fails its decrease at an index into a `bytesN`, and
  no potential in `Nat` has `own` beside `MemberBounds` at `Within` (`own_conflict`).
  Another relation does not help while it is transitive and admits what `narrowPure` makes of an
  expression: a potential in `Nat` still cannot have both (`narrow_conflict`).
* `clause` of `StmtBounds` (`potential_clauseBounds`), under the same restriction as `own`. In full it
  is false (`RankClosed.Loops.clause_fails`).
* `callRet` and `dispatchTree` of `CallTailBounds`, the other seven fields in full
  (`potential_tailBounds`). The Hoist arm must consume them after it has answered `address(…)`
  and byte literals, and with the arguments its `#callValue` branch was given.

The outputs of the measured knot are `Within` (`outputsWithin_knotWith`).

Without restrictions `potential C` fails the fields `clause` and `loop` of `StmtBounds`
(`RankClosed.Loops.clause_fails`, `loop_fails`), and `callRet` and `dispatchTree` of `CallTailBounds`, so
that `CallTailBounds` is false (`RankClosed.TailClauses.no_callTailBounds`). The field `body` holds
(`RankClosed.Loops.potential_body`). What else is settled at `potential C`, and under which conditions,
is in the headers of the modules under `RankClosed/`, not here.

`potential` also fails the field `reason` of `StmtBounds`: the revert of `require(c, "m");` with a
literal reason can cost as much as the statement (`Examples/ElabTotal/RankPotential.lean`). Of a call
statement only the call itself is bounded (`potential_callStatement`), not its preprocessed arguments.

`Potential/Layered/` has measures of an expression for a potential in a lexicographic order, which
`narrow_conflict` does not exclude. No such potential is defined there yet, and no request is bounded.

The modules under `Potential/Layered/` are to give a potential in a lexicographic order, which
`narrow_conflict` does not exclude. They do not bound every request yet.

These are bounds on requests. They do not prove `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree

/-- The structural traversal requests only what costs less. -/
theorem potential_structuralBounds (C : Contract) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C (Within C) (potential C) sc :=
  (potential_memberBounds C).structural sc

end Solidity.ElabKnotLaws.RankPotential
