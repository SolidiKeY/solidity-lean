/-!
# Unchecked quotient/remainder producer v2: proposed contract

DRAFT FOR H8184 REVIEW. This module publishes a design, not an implemented
producer, a receipt theorem, or a new frozen semantic interface. This is a
preliminary publication; the exact-contract checkpoint remains incomplete. No consumer
may infer production from it. Required reviewers are the existing
ls3u-unchecked-quotrem-producer-binding consumer and
ls3v-additive-diagram-association-rest owner. Successor adoption is separate.

## Proposed declaration identities and inputs

All producer declarations are proposed in `Solidity.UncheckedQuotRemProducerV2`:

* `elabStmtP (C : Contract) [FreshNames] (s : RawStmt) : ElabM (SProg C)`:
  the additive statement entry. Reuse `elabStmtPClosedWith`,
  `elabStmt1ClosedWith`, `elabRecWithCallbacks`, `hoistWithCallbacks`, and
  `panicProducerWithCallbacks`. Retain the existing preprocessing, name
  resolution, width checks, capture order, and assignment arm.
* `elabStmtsP (C : Contract) [FreshNames] (ss : List RawStmt) :
  ElabM (SProg C)`: select `UncheckedEntryV2.prepareEntry` from the actual
  reader mode, then sequence the additive statement entry using
  `elabStmtsPWith`. Explicit regions must dispatch through their own mode,
  including unchecked regions nested inside an outer checked entry.
* `elabStmtsP_checked`: proposed checked-only preservation law, with its
  precise domain still to be reviewed. It cannot assert equality on every
  input merely from `sc.unchecked = false`: such an input can contain an
  explicit unchecked region needing repair. Checked arithmetic must retain
  its semantics; blanket delegation would miss that region.
* `elabStmtsP_cons`: head-then-tail sequencing, preserving the intermediate
  locals, counter, and both `CallMemo.starts` and `CallMemo.bodies`.
* `elabStmtsP_errors`: for every raw list, scope, initial ECtx/counter,
  CallMemo and error string, the full new entry run returns `.error err`
  iff the full `UncheckedEntryV2.elabStmtsP` run returns `.error err`.
  This is an elaboration-error contract, not equality of deliberately
  repaired runtime panic payloads. Its proof must establish linkage,
  not take agreement as an assumption.
* `elabStmtsP_quotrem_uint` and `elabStmtsP_quotrem_int`: production laws
  for the actual local assignment input `dest = a / b` or `dest = a % b`,
  at every supported width (multiples of 8 from 8 through 256). Inputs
  include the actual named context and successful typed lookups of operands
  and destination. They do not include an assumed emitted program.
  Destination/operand identity is permitted; no distinctness premise.

These are proposed identities, not declarations available for import.
Exact quantified production-law signatures and emitted-code formulas are
still pending; this is not yet the requested exact interface checkpoint.
The callback wiring and its linkage proof are a review blocker below; this
publication does not pretend that naming the closed arms resolves it.

## Complete receipt, at the producer boundary

`Receipt` is proposed with explicit arguments
`C`, `names : List Var`, `initial : Ctx`, `raw : List RawStmt`,
`scope : ElabScope`, `before after : ECtx × Nat`,
`memoBefore memoAfter : CallMemo`, `emitted : SProg C`, and
`program : (final : Ctx) × Prog C initial final`, under `[FreshNames]`.
Its exact logical content is the conjunction

```
(((elabStmtsP C raw).run scope).run before).run memoBefore =
  .ok ((emitted, after), memoAfter)
  ∧ SProg.chain names initial emitted = .ok program
```

This copies the *shape*, not an alternative interpretation, of the published
`Goals.Shrink.Lowering.UncheckedEntryV2.ElaborationReceipt`. It avoids a core
elaborator import of Goals/Checker. `receipt_quotrem_uint` and
`receipt_quotrem_int` must derive both conjuncts from the actual entry run
and placement. They may require existing source typing/lookup/placement
facts; they may not require the desired emitted guards/assignment, a
successful Source run, a nonzero divisor, or an assumed producer agreement.
The consumer adapter to `Checker.Output` is outside this two-file lease.

## Arithmetic and panic behavior

Reuse `Checked.divPG` and `panicStmt`, whose 0x12 guard has the exact panic
payload. Retain the successful assignment and any existing captures. Do
not apply `Prog.withPanics` wholesale: it also inserts overflow guards.
Zero-divisor checks must occur after the required operand evaluation and
before the arithmetic failure; a guard may not reorder or duplicate effects.

Signed quotient handling must reuse `narrowWrapNode` and the existing casts:
`intN` minimum divided by -1 wraps at N, including N = 256. Signed remainder
and unsigned quotient/remainder retain their existing successful arithmetic.
No range, nonzero, alias separation, or checkedness premise may be added to
an existing simulation contract. The emitted code may differ syntactically
from the V07 simulation helper, so prove a semantic bridge if necessary;
do not assume the helper was emitted.

`quotrem_zero`, `quotrem_success`, and `quotrem_min_neg_one` are proposed
run laws derived from the production receipts. They preserve entire target
results and states, with exact `THalt.ofData (Source.panicData .divZero)` on
zero. Source conversion, both directions of simulation, and the Source
execution state remains as published in UncheckedV2/Arithmetic. Elaborator
CallMemo preservation is a separate producer obligation.

## Public linkage requiring substantive review

The old `UncheckedEntryV2.elabStmtsP` calls the partial v1 `elabStmtP`.
There is no usable defining equation for that partial declaration. Its
public list equations do not expose the statement output. The closed arms
have proved equations, but replacing callbacks is not itself proof of
agreement with the old public entry. `KnotV2` explicitly does not assert
stability/agreement; silently choosing a measure cut can change acceptance.

The proposed new entry must have a proved connection to the reused closed
machinery and preserve acceptance and complete error results. A separate
materialized emitter is not acceptable. The unresolved choice is whether
this can be established entirely through an additive public entry within
the two-file lease, or requires a separately authorized prerequisite exposing
public v1 linkage outside the lease. Neither agreement nor stability will
be introduced as a premise to disguise this obligation. No frozen-body
edit is proposed here. Owner review must resolve this linkage before the
entry or receipts are frozen or consumed.

## Controls and acceptance obligations

The planned controls will be added in the leased Examples/ElabTotal module
UncheckedQuotRemProducerV2 (not yet implemented), namespace
`Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2`. Proposed identities:
`public_uint_div_success`, `public_uint_mod_success`,
`public_uint_div_zero`, `public_uint_mod_zero`,
`public_int_div_zero`, `public_int_mod_zero`,
`public_int_min_div_neg_one`, `public_int_min_mod_neg_one`, and
`public_destination_alias`. Each must use the actual additive public route
and retain complete elaboration and execution results, not just projections.
Widths 8 and 256 are controls; the general laws quantify all supported widths.

Preserve the diagnostic at 8aa48110c80e292dbbc6ef8fcf50f65af6dc3775:
externally materialized uint256 quotient/remainder at 17 and 0 yields an
empty target revert while converted Source yields panicData divZero. Its
quoted execution is kernel checked; it is neither an unconditional public
producer receipt nor a refutation of loweringBySimulationV3.

Remaining obligations: owner/consumer review; executable linked producer;
full receipt and placement proofs; all-width arithmetic and failure laws;
public-route controls; per-file lean-verify; fresh standard-budget serial
checks; generated registration outputs; unchanged touched/checkpoint/full
gates; independent finder/skeptic review; validated H71 handoff. No universal
goal completion follows from this prerequisite or from sample executions.
-/
