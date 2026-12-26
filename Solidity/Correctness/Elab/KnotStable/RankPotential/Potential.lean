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
  no potential has `own` beside `MemberBounds` at `Within` (`own_conflict`).
  Another relation does not help while it is transitive and admits what `narrowPure` makes of an
  expression: a potential in `Nat` still cannot have both (`narrow_conflict`).
* `clause` of `StmtBounds` (`potential_clauseBounds`), under the same restriction as `own`. In full it
  is false (`RankClosed.Loops.clause_fails`).
* `callRet` and `dispatchTree` of `CallTailBounds`, the other seven fields in full
  (`potential_tailBounds`). The Hoist arm must consume them after it has answered `address(…)`
  and byte literals, and with the arguments its `#callValue` branch was given.

The outputs of the measured knot are `Within` (`outputsWithin_knotWith`).

Modules that build on this one, under `RankClosed/`, settle other bounds at `potential`:

* `Loops`: the field `body` of `StmtBounds` holds (`potential_body`), and `clause` and `loop` fail
  (`clause_fails`, `loop_fails`).
* `Early`: `erc7201` and `#bytesPrefix<n>`, in full (`potential_early`).
* `Try`: the fields `own`, `clause` and `binder` of `TryBounds` hold, and `attempt`, `check` and
  `operand` fail at some entries (`attempt_fails`, `check_fails`, `operand_fails`).
* `Dispatch`: `CallBounds` holds at a parent `#callValue` that is not declared, for fresh names that
  never spell it (`callBounds_callValue`), and its clause `named` fails at other parents (`named_fails`).
  `DeclaredCallValue` has the bounds where `#callValue` is declared.
* `TailClauses`: the exact inequalities of `callRet` and `dispatchTree`, both false as landed.
* `ReceiverPush`: when `f(args).push(a);` decreases, and where it does not.
* `SliceDecodeCosts`: most of what slices and `abi.decode` generate, and where the decoder fails
  (`int256_fails`).
* `EncoderCosts`: at the landed `C` no cutoff bounds the encoder's statements for every `AbiTy`
  (`potential_encoding_unbounded`), and a potential in `Nat × Nat` that has the encoder's bounds.

`potential` also fails the field `reason` of `StmtBounds`: the revert of `require(c, "m");` with a
literal reason can cost as much as the statement (`Examples/ElabTotal/RankPotential.lean`). Of a call
statement only the call itself is bounded (`potential_callStatement`), not its preprocessed arguments.

**The lexicographic potential** `layered C : Call → ElabScope → Rank`, under `Potential/Layered/`, with
the output relation `Kept C`. `narrow_conflict` does not exclude it, as `Rank` is no `Nat`. The field that
forces this is `own` of `StmtBounds`, beside `MemberBounds`.

* In full: the structural traversal (`layered_structuralBounds`), the built-in calls
  (`layered_memberBounds`), and `StmtBoundsV2` (`layered_stmtBounds`).
* Under a condition on the fresh names: `CallBoundsV2` at a parent `#callValue`
  (`layered_callBounds_callValue`), for the Call arm.
* Restricted: `CallBoundsV2` at other undeclared parents, without `named` and `captured`
  (`layered_callBounds`; `named` fails at `h(h)`), and the call tail with conditions on the
  callee's name (`layered_tailBounds`), for the Hoist arm. `layered` does not meet `CallTailBoundsV2`:
  it fails at some functions declared by the name of a conversion or a counted call.
* Open: that the production knot's outputs are `Kept`, the early built-ins (`EarlyGenerated`),
  `TryBounds`, `f(args).push(a);`, and what encoders and decoders generate. The count that comes first
  drops where a statement they generate holds no codec call (`codec_drops`). `RankClosed.EncoderCosts`
  and `RankClosed.OutputCodings` count codec calls too, by other definitions.

These are bounds on requests. They do not prove `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabAgree

/-- The structural traversal requests only what costs less. -/
theorem potential_structuralBounds (C : Contract) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C (Within C) (potential C) sc :=
  (potential_memberBounds C).structural sc

end Solidity.ElabKnotLaws.RankPotential
