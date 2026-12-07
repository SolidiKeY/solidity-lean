/-!
# Operation overflow reference: contract under review

H8208/H8221 prerequisite for `Solidity.Goals.lowerLoopsCorrect`: **unimplemented,
unproved and unfrozen**. Proposed names belong to
`Solidity.Correctness.Lowering.Total.OperationOverflowReference`; none is an
approved decoder export. The earlier single-site/native-Source-width candidate
is insufficient and must not be adopted. Recursive coverage is required.

## Fixed semantics and separate annotation inputs

Reuse read-only `LoopExhaustionReference` and Source execution/assumption interfaces.
Decoder `Decode/FullDomain/Overflow.lean` at
`b12de8f90beded517e86787ed55be252ae98952e` agrees with base
`36c6a8a8e133bbf33b3f9ac73e48fc3f630c4c79`; its `UncheckedControl` at
`3cdffda9291a3d2dbd734e223fd625251f7b6942` distinguishes actual unchecked
rewriting from an ambient reader flag. Preserve `Scopes.Context`'s lexical
uncheckedness, incoming mode, installed ordinary policy, raw path and panic-data policy.

Evaluate original operands once, preserving effects/order. No equivalent Boolean
expression may reread them; no target execution, producer success or agreement callback.

There are two different check stages, fixed by production definitions:

| Stage | Domain and inputs | Continuation position |
| --- | --- | --- |
| Ordinary operation | Native 256-bit signed/unsigned operands, operator spelling, lexical rewriting and explicitly installed ordinary policy; `Checked.rangeU/rangeI/negRange/bumpRange` determine guard coverage. | Guarded operation boundary; no narrow writeback claim follows from a state-preserving value leaf. |
| Narrow result | Successful native-width result, original declared width, independently selected ambient narrow mode, `selfFrame || retainFailureData`, and actual capture/write placement. | `narrowCapture` declares a wide temporary then checks it before the enclosing statement; `narrowPost` and compound/increment paths check after writeback. |

`Syntax/Checked.lean` guards native add/sub/mul, signed div/neg and bump; ordinary
power has no such guard. `Syntax/Elab/Values.lean`'s `checkedNarrow?` includes
narrow power as well as add/sub/mul and signed div/neg. Zero division remains its
own arithmetic failure. Signed narrow MIN / (-1) and native MIN / (-1) are different
width/stage cases. A Source-type-width range test is not the ordinary guard.
`narrowCheck` reads ambient overflow independently of ordinary guard installation.
Do not suppress every narrow check from `F.checked`; actual raw rewriting and
`checkedNarrow?` determine which remain. These facts are not project choices.

| False check | Fixed production outcome |
| --- | --- |
| Narrow default, panic-data flag false | require / intrinsic revert; empty-data behavior at its call boundary |
| Narrow default, panic-data flag true | explicit arithmetic Panic(0x11) revert payload |
| Checking, panic-data flag false | assert / intrinsic panic |
| Checking, panic-data flag true | explicit arithmetic Panic(0x11) revert payload |
| Ignoring, either flag | assumeFalse / intrinsic exhausted |

Reference correspondence must retain those distinctions, ordinary Source arithmetic
panic bytes, Source assert Panic(0x01), empty revert, refusal, stuck and timeout.
Equal-looking labels do not prove byte correspondence. Finite timeout is not
annotation exhaustion and does not by itself establish external divergence.

## Evaluated-value boundary: proposed type shapes

These are review signatures, not Lean declarations or assumed laws. The arithmetic
leaf receives values, never syntax evaluators or target/producer results:

```lean
inductive Operation (D : Source.Layout) : Source.STy → Type where
  | binary {t} : Source.BinOp → Source.Val D t → Source.Val D t → Operation D t
  | unary {t} : Source.PrefixOp → Source.Val D t → Operation D t
  | bump {t} : Bool → Source.Val D t → Operation D t
  | shift {t} : Source.BinOp → Nat → Source.Val D t → Operation D t

Operation.source (checked : Bool) (op : Operation D t) : Source.R (Source.Val D t)
def nativeTy (t : Source.IntTy) : Source.IntTy := ⟨t.signed, 256, by decide⟩

structure OrdinaryInput (D : Source.Layout) (declared : Source.IntTy) where
  operands : Operation D (.int declared)
  lexicalChecked : Bool
  installed : Option OFMode
  panicData : Bool

inductive Placement where
  | afterCapture
  | afterWrite

structure NarrowInput (D : Source.Layout) (declared : Source.IntTy)
    (placement : Placement) where
  value : Source.Val D (.int (nativeTy declared))
  ambient : Option OFMode
  panicData : Bool
```

`Operation.source` uses unchanged `binVal`, `unaryVal`, `incDecVal`, `shiftVal`,
not staged narrow evaluation. Widen evaluated integer operands deterministically
to `nativeTy`, with a value-preservation proof, never a supplied result/agreement
premise. Ordinary ranges/arithmetic use native bounds; narrow validation uses the
declared width after native success. The transition must produce the actual
`NarrowInput.value` and placement: records do not prove reachability, nor does
`lexicalChecked` prove operator/installation provenance. Native errors skip
capture/write and narrow validation; operand/conversion errors skip all later stages.

Preserve every original construct and the full Request domain, including unchecked
operations. Independently associate selection, spelling, widths and policies with
original syntax; erasure alone does not establish association.

## Selected state representation: typed overlay (H8465)

H8459 selects revision using the consumer's identified additional semantics before
implementation; R11 and every existing premise remain intact. H8465 selects the
typed pending-capture/write overlay alongside original `Source.EMState`. It requires
a proved universal observation/staging relation to actual production, without added
parent premises. The widened-environment alternative is not the selected design.
Selection is not proof of sufficiency, acceptance of these detailed signatures,
or approval of new assertion/catch observations. This revision remains under review.

An original Source `uint8` cannot contain transient `256`. The schematic
`uint8(255) + uint8(1)` pattern illustrates native success followed by narrow
failure, but concrete Request admissibility and capture/write placement still need
proof. Keep the wide value in the overlay; never fabricate a narrow Source value.

### Typed entries, ownership and snapshots

A prepared numeric value must exist independently of a resolved destination: an
assignment can finish its wide RHS before evaluating a failing/effectful location.
The original Source type, native stored representation and narrow-check width are
separate indices/data; do not identify a destination's width with the RHS guard's
width or invent an arithmetic operation for a narrow-only check.

```lean
structure PreparedValue (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  origin : LoopExhaustionReference.Origin
  invocation : Nat
  frame : Source.Fr
  original : Source.RExpr E Γ τ
  nativeKind : Source.IntTy
  wide : Source.Val E.layout (.int (nativeTy nativeKind))
  arithmetic : Option (Σ t : Source.IntTy, OrdinaryInput E.layout t)

inductive PendingSite (E : Source.Env) (Γ : Source.RCtx)
    (τ : Source.STy) (nativeKind : Source.IntTy) where
  | write (destination : Source.Loc E.layout Γ τ)
      (operandOld : Option (Source.Val E.layout τ))
  | capture (syntheticCtx : Source.RCtx)
      (slot : Source.Idx syntheticCtx (.int (nativeTy nativeKind)))

def PendingSite.placement : PendingSite E Γ τ nativeKind → Placement
  | .write _ _ => .afterWrite
  | .capture _ _ => .afterCapture

structure PendingSeed (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  prepared : PreparedValue E Γ τ
  site : PendingSite E Γ τ prepared.nativeKind
  checkType : Source.IntTy
  narrow : NarrowInput E.layout checkType site.placement
```

These remain review shapes, not checked declarations. The prepared wide result and
later observed narrow-check input are distinct reached-stage values, not mutually
independent interpreter inputs or an assumed agreement. The actual conversion,
write/capture and overlay lookup determine their relationship. Original destination
and operand types, native representation, check type and placement must each come
from the associated construction. Prove necessary type/range/conversion facts;
never add equal-width or equal-signedness admission premises. `arithmetic = none`
permits narrow-only validation (including `narrowPost`'s non-arithmetic branch),
not an identity/fake arithmetic operation. `some` retains the actual arithmetic
operation, whether or not an ordinary guard was installed.

Transition construction must derive provenance from recursive evaluation; a seed
alone proves no reachability and `original` is never reevaluated to produce its
receipt. Invocation IDs and synthetic-slot allocation are computed by execution,
not labels supplied as evidence. Captures use a separate intrinsically indexed
synthetic context, never an invented original Source local. Their entries retain
owner invocation and actual context-extension step; a typed index alone does not
establish freshness. Original operator spelling and policy/lexical association
remain explicit provenance obligations, not properties supplied by `BinOp` alone.

An overlay state consists of the complete original `EMState`, active/suspended
intrinsic frame contexts, synthetic capture environments, and an ordered concrete
effect history. Snapshot references retain the complete original state **and** the
preceding overlay version, not just `EMState`; nested stages must not forget earlier
effects. Retain pre-operand, per-operand, post-conversion, resolved-location,
pre-write/capture, staged and checked snapshots. All snapshots are produced by the
recursive evaluator; the caller cannot supply an arbitrary execution receipt.

**No unconditional old-value read.** Plain assignment evaluates its RHS, resolves
its destination and writes; it does not call `readLoc`. Its `operandOld` is `none`.
Bump/compound retain the old operand from the read they actually performed. A missing
storage cell may be writable although reading it would fail. Preserve the complete
pre-write state and undo data without adding a read, a value-existence premise,
or a restriction to writable locations. Calldata destinations and malformed writes
remain in the domain and must produce their original failures in order.

### Concrete effects and alias interpretation

Effects are closed data constructors, never `EM` actions or write/equivalence
callbacks. Local effects retain invocation identity and typed local index. Storage
effects retain `frame.this`, persistent/transient selection from `E.transientRoot`,
the exact `SPath`, declared type, wide value and undo information for the previous
account/transient view. Preserve raw `Storage.cell p : Option (Val _ _)`, not just
`Storage.read p`: the latter supplies `Val.default` for an absent cell, including
zero for integers. Absence and explicitly stored zero have different raw states.
`ExecState.apply` journals the complete prior account for a persistent write and
the complete prior address-specific storage for a transient write. Disjoint cell
read effects do not imply independent journal histories. Reuse `Storage.set_restore`
and `ExecState.undo_apply` for exact restoration; an observed old operand is not
undo data. The conditional read-failure control assumes `Storage.read p = none`,
not merely `Storage.cell p = none`, and is not a numeric missing-cell counterexample.
Memory effects retain heap address, field/element index,
actual aggregate shape and the changed aggregate view. Capture effects retain the
separate typed synthetic slot and owner frame. Source checkpoints and overlay undo
positions must be linked by a proved journal correspondence; merely saving a wide
value is not a representation of a post-write state.

Lookup is latest-write-wins at aliased destinations; distinct destinations preserve
their prior contents. Storage path alone is insufficient without address and store
kind; local index alone is insufficient across recursive invocations. Aggregate
reads/copies must observe affected descendants, not bypass the overlay through an
unmodified parent aggregate. Heap restoration/address reuse and frame exit must not
leave stale entries. Memory keys also retain an execution-derived heap-space identity:
`callInternal` enters using the existing heap space, including aliases into caller memory;
`callLibrary` installs `Heap.empty` and later restores the saved heap. A temporary
heap address must not alias the same address in the suspended heap. Fresh-space
installation (not ordinary allocation or writes) changes this identity, while restoration reinstates the saved identity
and its pending entries. Invocation identity alone cannot express both behaviors.
Successful `evalLoc` is not proof of a valid memory object: fixed-array `lengthOf`
can return its declared length without `heapObj`. Preserve the later read/write
failures; do not validate or cache aggregate shape prematurely at location resolution.
Any Source helper used while entries are live needs an exact
observation law; no arbitrary fallback may silently read the underlying state.

The state relation must preserve `ex.world`, `ex.transient`, the effective journal,
heap, events, logs, `fnLocals`, resource cursor, active locals, suspended frames and
synthetic slots. Only explicitly changed cells/frames differ at a transition.
An original Source projection is available at proved stable boundaries; failed or
intermediate wide states keep the complete overlay instead of being projected away.
Checked synthetic captures may remain until their actual scope ends even when the
original Source state is stable.

### Closed stage protocol and required equations

| Transition | Required behavior |
| --- | --- |
| Prepare value | Retain reached operand/conversion results and full states in the constructor-specific order below. Do not resolve a destination early to construct a seed. |
| Ordinary check/arithmetic | Apply only the installed native policy at its actual boundary. Native arithmetic failure skips write/capture and narrow checking. |
| Stage write | Retain the actual location-specific failure order and concrete ordered effects with the complete staged state; prove the single-update equation for each applicable numeric scalar construction. |
| Stage capture | Extend only the synthetic typed context with the actual wide result before narrow checking; retain its owner and lifetime. |
| Narrow false | Produce the policy/payload alternative in the table above with the complete staged state. Refusal does not undo operand or write effects. |
| Narrow true, write | Use the actual guard and conversion facts to construct the original typed value, then normalize without repeating location evaluation, a write or a journal entry. Relate to one original `writeLoc` run from the saved pre-write boundary. |
| Narrow true, capture | Retain the checked synthetic slot/value until its scope ends; derive the corresponding original expression value through its actual conversions. There is no original Source capture write to simulate. |
| Cleanup | Apply actual journal/log rollback, heap restoration and frame/capture unwinding separately, preserving unaffected fields and cleanup failures. |

There is no universal location-before-arithmetic spine. Plain `assign` evaluates
its complete RHS, then `evalLoc`, then `getV`, then `writeLoc`, then returns its
value. Preserve that order even if destination evaluation fails or enters a call;
keep any prepared wide RHS across that evaluation. Compound assignment evaluates
RHS, resolves the location, reads the old value, then performs shift-amount extraction
or conversion/getV and arithmetic, writes, and returns. Increment/decrement resolves
and reads before its arithmetic/write and selects old/new return value according to
post/pre spelling. Nested arithmetic/capture annotations occur at their reached RHS
sites; a later assignment-level narrow check stays at its actual post-write site.
These are separate constructor equations, not permutations of one generic protocol.

For storage, `writeAt` checks the cell type before `applyOp`'s static-frame empty
revert. Memory preserves dangling-reference, object-kind, bounds, element/field-type
and `heapPut` type failures in their existing order. Calldata write failure retains
`stuck "calldata is read only"`. Guard success does not make these failures impossible.
The arbitrary original type in `PendingSite.write` does not itself establish a
single scalar update. Derive applicability from the actual associated construction;
retain multi-effect/reference-copy behavior where present, without a new scalar-write
admission premise. A pre-write failure must not create a successful write effect; a failed post-write
narrow check must not be changed into a pre-write failure.

Define deterministic `stageWrite`, `stageCapture`, overlay lookup, narrow validation
and normalization, with a closed `StageStep` relation exposing those operations.
Required full-state equations include `stageWrite_failure_exact`, local/storage/
memory cases, `read_latest_pending`, `read_disjoint_pending`, aggregate lookup,
`narrow_false_retains_staged_state`, write-only `narrow_true_commit_exact`,
`capture_checked_retention_exact`, frame ownership under
`sub`, and `rollback_pending_exact`. The complete definitions and proofs are still
owed; these names are not available exports or opaque theorem premises.

`RepresentsStage` must have explicit stable, prepared, staged-local, staged-storage,
staged-memory and synthetic-capture clauses, with the field/alias/journal conditions
above. Prove reachability from the recursively decorated original Source execution.
Separately prove the universal staging/observation relation to each actual applicable
production construction: relating two versions of the new reference alone is not
enough. Target state/output is used only in the correspondence theorem, never as an
interpreter input, branch selector, annotation oracle or producer-success premise.
Initial correspondence must be derived using the unchanged existing parent
association/frame obligations, not a new caller-supplied staging certificate.

No arbitrary `RepresentsStage` proof, no-intervening-observation assumption,
convenient producer-origin premise or opaque callback may become an admission
condition. Cover narrow destinations/aliases, temporaries, compound and pre/post
increments, nested operations, loops and calls. Source identity, frame coherence
and recorded-thunk correspondence remain the decoder's existing obligations.

## Recursive syntax, erasure and execution laws still required

Opaque original operands/callees cannot deliver this prerequisite. Expose expressions,
locations, arguments, statements/items, loops (including next-condition guards),
entered calls, try/catch/self and lazy recursive bodies. Retain actual declaration/
constructor lookup and arbitrary modifier/placeholder continuations. Reuse
`Source.AssumptionV2` bodies indexed by originals and programs indexed by actual
lookup; do not import the decoder or duplicate its equations. Exact operation/narrow
constructors and staged states remain unspecified, so the interface is not adoptable.

Required signatures below do not assert that `Decoration`, `StageState` or execution
exists. `inject` embeds complete original results/stable states; it cannot turn a
failed pending state into a fictitious Source state.

```lean
Expr.erase (e : Expr E Γ τ) : Source.RExpr E Γ τ
Expr.erase_legacy (e : Source.RExpr E Γ τ) : (Expr.legacy e).erase = e
legacy_exact :
  (execute G F n (.legacy e) plan known).run (stable st) =
    inject ((Source.evalE G F n e plan known).run st)
program_legacy_exact :
  executeProgram (Decoration.legacy s execution) n = inject (execution.result n)
```

Erasure must reconstruct the exact original constructors, operands, locations,
Boolean fields, type witnesses, bodies and continuation metadata. Legacy embedding
is unrestricted, at the same horizon, for every plan, calldata flag, frame and
initial state. It is not an enabled-annotation semantics-preservation theorem.
Reached-site provenance must derive the actual typed origin, evaluated operands,
policy and all snapshots from a recursive run; a constructed receipt proves no
reachability. Prove refusal only at the ignoring stage and assertion only at the
appropriate checking stage, with their actual policies and guard results.

Every constructor needs a complete run equation, including both successful and
failed states. These must expose operand order, value extraction/conversion,
location resolution/read, ordinary guard, native arithmetic, capture/write,
narrow guard and continuation in the applicable order. A value-leaf state law
can hold locally; it cannot be lifted to a post-write narrow pipeline unchanged.
Use the existing full-state bind equation:

```lean
(action >>= next).run st = match action.run st with
  | (.ok value, after) => (next value).run after
  | (.error why, after) => (.error why, after)
```

It preserves the exact failed state/payload and skips later stages, but does not
substitute for the constructor or whole-call equations. No arbitrary Source
fallback, guard-free coverage trick or producer-success premise is permitted.

## Calls, observations and fuel

A new assertion observation remains a model-review question. A distinct local
tag would avoid confusing intrinsic panic with Source panic bytes, but a rule
that always propagates that tag through `attempt` does not prove call correctness:
`Semantics/Run.lean`'s self-call `tryCall` catches intrinsic panic, and `catchBytes`
encodes its selected code. Either derive the relevant panic-data/self-frame
invariant from existing inputs or model the actual catch interpretation. Do not
add that invariant as a parent assumption. Refusal propagation also needs exact
recursive rules, not automatic reuse of Boolean AssumptionV2 refusal semantics.

`Source.EM.sub` restores outer locals and retains the inner global state on both
success and failure. For checkpoint `m`, `rollbackTo m` changes exactly
`ex := ex.undoN (ex.journal.length - m.1)` and
`logs := logs.drop (logs.length - m.2.1)`; it does not restore the entire state.
Library/instance boundaries restore the saved heap separately. Preserve actual
dispatch, calldata, depth, events, resource cursor and plan preflights, including
failures during cleanup. New tag cleanup/catch equations remain unproved.

Source's zero horizon times out before its calldata wrapper. Unary/bump/compound
at `n+1` use predecessor `n` for their recursive evaluator/location/conversion/write
calls. Binary/shift at `n+2` call pair at `n+1`, which evaluates operands at `n`:
right then left in legacy, left then right in viaIR. Logical and/or short-circuit.
Shift extracts amount before base value. At binary/shift horizon one, the calldata
wrapper can reject before the pair's zero-fuel timeout. Preserve these complete
low-fuel states and failures for every plan and known flag.

A zero-cost pure value leaf is only a local convention. Recursive staging requires
an actual structural/cofinal horizon correspondence sufficient for both frozen
refinements; no uniform offset or same-horizon equality may be assumed. Preserve
same-horizon legacy embedding and distinguish current timeout from reached refusal.

## Reuse and delivery controls

Source-owned `AssumptionV2.ArgumentStep.pair_legacy`,
`AssumptionV2.ExpressionStep.run_legacy`, `AM.lift_bind/sub/attempt` and
`Source.Hoare.run_bind` already retain the relevant full-result equations. Their
Boolean-refusal contract cannot silently supply new operation/narrow semantics.
Decoder-side `AnnotatedExpr` and `SuccessfulExpr/Assign` contain useful comparison
equations, not a reason to duplicate wrappers or invert the dependency direction.

Required kernel controls include both effectful operand orders and complete
states; first-operand/conversion failures; location aliases; pre/post increments;
wide-success/narrow-failure after assignment and capture; ambient-only ignoring;
narrow power; narrow/native signed division and negation; zero divisor; both
self/retain-data flags; failure before/after write; nested loops and entered
recursive callees; self-call panic catch and refusal propagation; zero/one/growing
horizons and runtime-plan interruption. Controls support universal laws, not replace
them. Keep the consumer's ordinary/explicit-ignoring/explicit-unchecked controls.

After substantive semantic and live-consumer review of this selected-overlay
contract and its assertion/catch interpretation, implement the two assigned Lean modules. Run per-file lean-verify,
serial bounded Lean checks, generators, unchanged checkpoint/touched/full gates,
standard-axiom audits and independent finder/skeptic delivery reviews. The full
Request.Succeeds domain, both refinements, independent original Source association,
frame coherence, recorded-thunk correspondence, all parent obligations, exclusions,
axioms and budgets remain unchanged. No completion or adoption follows from this
proposal, erasure alone, or a partial checkpoint.
-/
