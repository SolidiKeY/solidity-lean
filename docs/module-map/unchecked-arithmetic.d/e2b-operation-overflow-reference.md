# Operation overflow reference: proposed contract

This is the first-checkpoint review specification for H8208/H8221, advancing
`Solidity.Goals.lowerLoopsCorrect`. It is **not a frozen interface or delivered
implementation**. Names below are proposed exports of
`Solidity.Correctness.Lowering.Total.OperationOverflowReference`; they are not
yet available for decoder imports. No execution law below is claimed proved.

## Boundary and original Source

The reference adds an operation boundary after operand evaluation and before
arithmetic/writeback. It must not encode an operation guard as a Source Boolean
expression that evaluates the original operands again. It reuses Source's value
operations and execution inputs, and the refusal-aware composition pattern in
`LoopExhaustionReference` / `Source.AssumptionV2`. The latter's Boolean refusal
receipt is not an operation receipt and will not be fabricated.

The preserved decoder `Decode/FullDomain/Overflow.lean` at
`b12de8f90beded517e86787ed55be252ae98952e` is unchanged at the assigned base
`36c6a8a8e133bbf33b3f9ac73e48fc3f630c4c79`. Its `Scopes.Context` separates
`unchecked`, `active`, `installed`, `viaUnchecked` and `panicGuard`. The proposed
reference receives lexical checkedness and an explicitly installed policy;
ambient mode alone installs no ordinary operation guard (narrow policy is separate below). Association of these inputs with a raw
region remains a decoder proof, never a successful-producer premise.

## Unresolved staged-state contract

The single-stage design below is **not sufficient for adoption**. Review of
`Solidity/Syntax/Elab/Values.lean` identifies separate ordinary-operation and
narrow-result checks: `narrowCheck` reads ambient overflow independently of ordinary
guard installation; `narrowPost` checks after writeback; `narrowCapture` checks a
widened temporary before the enclosing statement. `checkedNarrow?` includes narrow
power although the ordinary 256-bit guard excludes power. Default narrow failure
can be empty-data require failure, not arithmetic-panic bytes.

An original Source `uint8` state cannot contain transient `256`. The reference
must not fabricate a narrow value or discard the pending write while claiming an
exact complete post-state. Two designs remain for live-consumer review:

- A typed pending capture/write overlay, retaining the entire original Source
  state, resolved destination, original result type, wide value and ordered stage
  effects. The overlay is explicitly not an ordinary Source state. Its relation
  to actual widened writeback and the absence of intervening observations must be
  proved from source-associated structure, never added as a parent premise.
- A widened intrinsic reference environment/context, with actual widened writes
  and a projection to original Source only at stable in-range states. This needs
  substantially more environment/location/heap correspondence machinery.

Either design needs separate ordinary installed policy and narrow ambient policy,
wide arithmetic failure before narrow checking, exact capture/writeback placement,
and explicit rollback and failure observations. Neither is adopted. The remaining
single-stage specification records the candidate operation kernel and its known
limits, rather than a complete full-domain reference contract.

## Proposed data and pure operation rule

Use the existing intrinsic types throughout. The following signatures are a
specification to elaborate after substantive semantic and live-consumer review.

```lean
inductive Operation (D : Source.Layout) : Source.STy → Type where
  | binary {t} : Source.BinOp → Source.Val D t → Source.Val D t → Operation D t
  | unary {t} : Source.PrefixOp → Source.Val D t → Operation D t
  | bump {t} : Bool → Source.Val D t → Operation D t
  | shift {t} : Source.BinOp → Nat → Source.Val D t → Operation D t

Operation.source (checked : Bool) (op : Operation D t) : Source.R (Source.Val D t)
Operation.range (op : Operation D t) : Option Bool

inductive Installed where
  | checking (panicGuard : Bool)
  | ignoring
```

`source` delegates respectively to `Source.binVal`, `unaryVal`, `incDecVal`,
`shiftVal`. It receives evaluated values, not expressions, callbacks, target
results or proof-search oracles. `range` is a closed arithmetic calculation:
integer add/sub/mul test the mathematical result against the integer type's
bounds; signed integer division tests `not (x = MIN and y = -1)`; signed negation
tests `x != MIN`; bump tests the corresponding add/sub by one. Other operations
return `none`, including power, shifts, unsigned division and fixed-point
operations. A zero divisor is not overflow and reaches the ordinary Source
operation (retaining Panic 0x12). Narrow integer guard correspondence is an
explicit consumer obligation; this proposal does not equate every narrow
Source bound with the target's 256-bit guard or its separate narrow check.

The effective check is absent when lexical `checked = false`, when installation
is `none`, or when `range = none`. Otherwise use the computed Boolean. A true
check continues with `source checked op`. A false check has three distinct
results: ignoring refuses; checking with `panicGuard = true` returns the exact
Source arithmetic-panic revert bytes; checking with `panicGuard = false` produces
a new assertion-failure tag. The last case must not be conflated with Source's
assert builtin (Panic 0x01), ordinary arithmetic panic (0x11), stuck or timeout.
This distinction is proposed to represent `OFMode.guardStmt` without importing
or observing target execution. Its downstream observation needs review.

```lean
structure Point (E : Source.Env) (ctx : Source.RCtx) where
  origin : LoopExhaustionReference.Origin
  glob : Source.Glob E
  frame : Source.Fr
  plan : Source.FailureExecution.RuntimePlan
  calldataKnown : Bool

structure Receipt (E : Source.Env) where
  ctx : Source.RCtx
  ty : Source.STy
  point : Point E ctx
  operation : Operation E.layout ty
  installed : Installed
  state : Source.EMState E ctx
  failed : operation.range = some false
  checked : point.frame.checked = true

inductive Halt (E : Source.Env) where
  | source : Source.Halt → Halt E
  | refused : Receipt E → Halt E
  | assertion : Receipt E → Halt E

abbrev Result (E : Source.Env) (ctx : Source.RCtx) (a : Type) :=
  Except (Halt E) a × Source.EMState E ctx
abbrev OM (E : Source.Env) (ctx : Source.RCtx) :=
  ExceptT (Halt E) (StateM (Source.EMState E ctx))

apply (point : Point E ctx) (installed : Option Installed)
  (op : Operation E.layout t) : OM E ctx (Source.Val E.layout t)
```

`apply` consumes no evaluator fuel and changes no state. Its receipt state is
the entire state *after* operands and conversions, including locals, storage,
heap, events and resource cursor. The enclosing evaluator retains its initial
state separately. No proof in `Receipt` claims that a program reached this site.
`inject`, `lift`, `forget`, `sub`, `attempt` follow the existing reference pattern,
with `forget = none` for the two new tags. `attempt` catches only Source errors;
refusal and assertion are propagated. Ordinary errors retain their exact payload
and complete failed state. No new axiom or assumed execution law is permitted.

## Syntax, erasure and exact execution obligations

The proposed wrapper is explicitly **one exposed operation site**, with original
Source operands, locations and callees. It is not a recursive decorated evaluator.
A call reached while evaluating an operand remains ordinary Source execution.
Whether this boundary supplies the live decoder prerequisite is a review gate;
no full-domain integration is inferred from this local API.

```lean
structure Site where
  origin : LoopExhaustionReference.Origin
  installed : Option Installed

inductive Expr (E : Source.Env) (ctx : Source.RCtx) : Source.STy → Type where
  | legacy {t} : Source.RExpr E ctx t → Expr E ctx t
  | binary {t} : Site → Source.BinOp →
      Source.RExpr E ctx t → Source.RExpr E ctx t → Expr E ctx t
  | unary {t} : Site → Source.PrefixOp → Source.RExpr E ctx t → Expr E ctx t
  | bump {t} : Site → Bool → Bool → Source.RLVal E ctx t → Expr E ctx t
  | shift {t s} : Site → Source.BinOp → Source.RExpr E ctx t →
      Source.RExpr E ctx s → s.isAmount = true → Expr E ctx t
  | compound {t s} (site : Site) (op : Source.AssignOp)
      (loc : Source.RLVal E ctx t) (rhs : Source.RExpr E ctx s)
      (fits : op.fits E.isBase E.mapFree s t = true) : Expr E ctx t
```

Erasure drops `Site`; `binary`, `unary`, `bump`, `shift`, `compound` reconstruct
Source `.binary`, `.unary`, `.incDec`, `.shiftLike`, `.compound`, respectively,
preserving every operand, location, Boolean and typing witness.
Erasure reconstructs that *original* Source constructor, not temporaries,
re-evaluated guards or lowered target syntax. Bump/compound writeback uses the
same pure operation rule at the Source location boundary; it must retain the
resolved location and old value, with no second location evaluation/read.

Required signatures (universally quantified in all displayed free parameters):

```lean
Expr.erase (e : Expr E ctx t) : Source.RExpr E ctx t
Expr.erase_legacy (e : Source.RExpr E ctx t) : (Expr.legacy e).erase = e
execute (G : Source.Glob E) (F : Source.Fr) (n : Nat)
  (e : Expr E ctx t) (plan : Source.FailureExecution.RuntimePlan)
  (known : Bool) : OM E ctx (Source.RVal E.layout t)
legacy_exact :
  (execute G F n (.legacy e) plan known).run st =
    inject ((Source.evalE G F n e plan known).run st)
apply_uninstalled : (apply point none op).run st =
  inject (((Source.EM.lift (op.source point.frame.checked)) :
    Source.EM E ctx (Source.Val E.layout t)).run st)
apply_state : ((apply point installed op).run st).2 = st
```

The exposed-site execution equations must expand to the actual Source spine,
replacing only the arithmetic leaf with `apply`. In particular binary at
`n + 2` calls `Source.evalPair G F (n + 1) a b plan known`, then `getV` on each
returned operand, then `apply`; unary at `n + 1` evaluates its operand at `n`.
Binary `.and` / `.or` retain Source short-circuit evaluation; they cannot use
the eager pair spine. Preserve `withLibraryCalldata`, all existing preflight
checks at their original positions, and failure short-circuiting. The `.legacy`
pipeline evaluates right then left; `.viaIR` evaluates left then right.

Prove complete run equations for operand failure, conversion failure, successful
check, ignoring refusal, both checking failures, and ordinary arithmetic failure.
No operand is evaluated after an earlier error. In this single-stage candidate, no writeback happens after a
false guard or arithmetic failure; this does not describe the unresolved post-write narrow guard. `sub` retains outer locals and inner global
state even on failure. Rollback is **not** performed at the operation boundary:
ordinary Source calls retain their existing catch/rollback semantics. Any new
annotated call composition must prove its exact rollback field updates before
being exposed; do not silently substitute whole-state restoration.

Fuel correspondence is local and explicit: `apply` has zero cost; the Source
binary/pair spine has two levels, unary has one, and legacy embedding has the
same horizon. At horizon zero the exposed evaluator returns Source timeout
before evaluating operands or creating a receipt. Do not claim same-horizon
whole-program equivalence for inserted statement wrappers, nor a uniform offset
for recursive insertion. A structural cost relation or cofinal horizon theorem
would be required for such an integration, beyond these local equations.

## Additional exact leaf equations proposed for review

In the equations below, `p : Point E ctx`, `op : Operation E.layout t`, and
`st : Source.EMState E ctx`. Let `hc : p.frame.checked = true` and
`hf : op.range = some false`. The notation `receipt mode` means exactly
`⟨ctx, t, p, op, mode, st, hf, hc⟩`, with no input or execution premise beyond
these displayed field proofs. These are unproved proposed signatures:

```lean
apply_ignoring_false :
  (apply p (some .ignoring) op).run st =
    (.error (.refused (receipt .ignoring)), st)
apply_checking_false :
  (apply p (some (.checking false)) op).run st =
    (.error (.assertion (receipt (.checking false))), st)
apply_panic_false :
  (apply p (some (.checking true)) op).run st =
    (.error (.source (.revert (Source.panicData .arithmetic))), st)
```

`apply_unchecked`, `apply_unguarded`, `apply_true` each have the same complete
right-hand side as `apply_uninstalled`, under respectively
`p.frame.checked = false`, `op.range = none`, `op.range = some true`.
Reached refusal implies receipt installation `.ignoring`; reached assertion
implies `.checking false`. Both imply exactly the current context, point,
operation and state above, and the two displayed guard proofs. They are disjoint
from `.source .timeout` and from every other Source halt, including empty revert.

`lift action` maps any Source result by `inject` with identical post-state.
The proposed public `run_bind` equation is:

```lean
(action >>= next).run st = match action.run st with
  | (.ok value, after) => (next value).run after
  | (.error why, after) => (.error why, after)
```

This is the failure equation at every operand/conversion/write boundary. A false
guard skips the continuation, including writeback; any error preceding `apply`
skips `apply`. Execution must expose the complete spine equation for each of the
five constructors, not merely invoke `run_bind` as a substitute for proving the
spine matches Source. Bump/compound at `n+1` use Source `evalLoc`, `convRV` and
`writeLoc` at `n`; they do not add an extra horizon for the guard. Shift at `n+2`
uses pair at `n+1`, then amount conversion, then value conversion, then `apply`.
Binary/shift at horizon one invoke pair at zero and return its exact timeout
state, subject first to Source's calldata wrapper; a blocked calldata observation
can instead be stuck before the pair. Logical binary spines use the original
short-circuit evaluator because no operation guard applies. Horizon-zero Source
timeout precedes even the calldata wrapper.

A proposed observation is deliberately separate from Source `Outcome`: successful
values, Source revert bytes, assertion failure, and refusal are four different
terminal alternatives; timeout and stuck have no terminal observation, while the
raw result always retains their exact errors and states. Assertion and refusal
propagate through `attempt` and typed `sub` without rollback at this boundary.
There is no new annotated call-boundary operator in this proposal. Its absence
must not be read as a theorem about assertion handling by an enclosing catch.
If the consumer needs recursive instrumentation, its call/rollback/observation
contract must be specified and reviewed before this boundary can be delivered
as sufficient. No target execution is used to define these observations.

The narrow-width review counterexample is `uint8(255) + uint8(1)` in an explicit
ignoring region: the proposed Source-width guard refuses before writeback, while
a 256-bit target arithmetic guard succeeds and any later narrow check has its
own failure and writeback position. Neither correspondence nor admissibility of
this mismatch has been established. This is an unresolved contract question;
implementation/adoption is blocked on the live consumer's concrete placement
review, not repaired by excluding this request or adding a producer premise.

## Review and delivery obligations

Before adoption, review the new assertion outcome, operation coverage (including
narrow types), expression/location decomposition, recursion boundary, and exact
fuel laws with both an independent semantic reviewer and the live
`plan-e2b-versioned-full-domain-de-1206/e2b-versioned-full-domain-decoder` consumer.
A read-only helper is not a substitute for the live consumer. Any unresolved
coverage need is recorded, not converted into an input exclusion.

After review, implement and kernel-check the agreed exports in the two assigned
new Lean modules. Controls must include effectful operands in both pipelines,
operand/conversion errors with complete states, checked/unchecked and installed/
ambient distinctions, signed division overflow versus zero divisor, unguarded
power, checking payloads, refusal versus timeout, and no-writeback/rollback laws.
Run per-file diagnostics, serial Lean checks, generators and unchanged checkpoint,
touched and full gates; obtain independent finder and skeptic reviews. No theorem
signature in this document is a trusted premise or already-passing gate.

The decoder still owes full-domain assembly, independent original Source
provenance/annotation association, frame coherence, recorded-thunk correspondence,
both refinements and all parent obligations. Erasure is not that independent
association. Neither target output nor producer success selects this reference.
The parent `lowerLoopsCorrect` remains open; this prerequisite never closes it.
