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
  `StmtBounds`, in full; `potential_loopBody` and `potential_message`: its fields `body` and
  `message`.
* `potential_callStatement`: a statement that calls a declared function costs more than the call.

In restricted form:

* `own` of `StmtBounds` (`potential_ownBounds`), where the preprocessing raises no potential.
  The Stmt arm needs more: `potential` fails its decrease at an index into a `bytesN`, and
  no potential has `own` beside `MemberBounds` at `Within` (`own_conflict`).
  Another relation does not help while it is transitive and admits what `narrowPure` makes of an
  expression: a potential in `Nat` still cannot have both (`narrow_conflict`).
* `clause` of `StmtBounds` (`potential_clauseBounds`), under the same restriction as `own`.
* `callRet` and `dispatchTree` of `CallTailBounds`, the other seven fields in full
  (`potential_tailBounds`). The Hoist arm must consume them after it has answered `address(…)`
  and byte literals, and with the arguments its `#callValue` branch was given.

The outputs of the measured knot are `Within` (`outputsWithin_knotWith`).

`RankClosed/Dispatch.lean` has the bounds of `callRet` (`CallBounds`) at a parent `#callValue`, for
fresh names that never spell it; at other parents that may dispatch, the clause `named` fails.

Open for `potential`: the early built-ins (`EarlyGenerated`), `TryBounds`, and the fields `loop` and `reason`
of `StmtBounds`. `potential` fails both. Production lowers `while (c) b` to a loop that costs as
much, and it nests what follows a `break` or `continue` one level deeper each time, which a height
does not pay for. The revert of `require(c, "m");` with a literal reason can cost as much as the
statement. No landed bound covers initialized declarations, plain assignments, call statements,
computed reasons, encoding, decoding or slices.
A potential in `Nat` that also descends from every loop to its body puts the encoder's
statements below no cutoff common to all `AbiTy` (`HoistBuiltinDecreases.encoding_unbounded`,
which does not say which types production reaches), so the encoder may need a second component.

**The lexicographic potential** `layered C : Call → ElabScope → Rank`, under `Potential/Layered/`, with
the output relation `Kept C`. `narrow_conflict` does not exclude it, as `Rank` is no `Nat`. The field that
forces this is `own` of `StmtBounds`, beside `MemberBounds`.

* In full: the structural traversal (`layered_structuralBounds`), the built-in calls
  (`layered_memberBounds`), and every field of `StmtBounds`: `layered_own`, `layered_nested` (`block`,
  `branch`, `body`, `checked`), `layered_unchecked`, `layered_loop`, `layered_clause`,
  `layered_message`, `layered_reason`.
* Under a condition on the fresh names: `CallBoundsV2` at a parent `#callValue`
  (`layered_callBounds_callValue`), for the Call arm.
* Restricted: `CallBoundsV2` at other undeclared parents, without `named` and `captured`
  (`layered_callBounds`; `named` fails at `h(h)`), and the call tail with conditions on the
  callee's name (`layered_tailBounds`), for the Hoist arm. `layered` does not meet `CallTailBoundsV2`:
  it fails at some functions declared by the name of a conversion or a counted call.
* Open: that the production knot's outputs are `Kept`, the early built-ins (`EarlyGenerated`),
  `TryBounds`, and what encoders and decoders generate. For these, the count that comes first drops
  where the generated statement holds no codec call (`codec_drops`).

These are bounds on requests. They do not prove `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree

/-- The structural traversal requests only what costs less. -/
theorem potential_structuralBounds (C : Contract) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C (Within C) (potential C) sc :=
  (potential_memberBounds C).structural sc

end Solidity.ElabKnotLaws.RankPotential
