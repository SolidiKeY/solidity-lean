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
ambient mode alone installs nothing. Association of these inputs with a raw
region remains a decoder proof, never a successful-producer premise.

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

A new expression annotation wrapper will have an unrestricted `legacy` case
for every `Source.RExpr E ctx t` and exposed `binary` / `unary` / `shift` operation
sites. Each exposed site retains the original typed operands and installation.
Its erasure reconstructs that *original* Source constructor, not temporaries,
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
No operand is evaluated after an earlier error. No writeback happens after a
false guard or arithmetic failure. `sub` retains outer locals and inner global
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
