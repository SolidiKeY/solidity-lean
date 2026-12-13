# Operation overflow reference: contract under review

Operation-overflow reference prerequisite for `Solidity.Goals.lowerLoopsCorrect`: **not delivered
and unfrozen**. The experimental companion modules have local carrier, projection, extraction,
scope, return, literal-conversion and explicit integer-value cast laws, evaluated-operation compatibility and generic write-receipt data; the staged operation evaluator and required universal correspondence remain
unimplemented and unproved. Proposed names belong to
`Solidity.Correctness.Lowering.Total.OperationOverflowReference`; none is an
approved decoder export. The earlier single-site/native-Source-width candidate
is insufficient and must not be adopted. Recursive coverage is required.

The specific OOR3 carrier/conversion/provenance corrections are accepted as
contract requirements only. This does not deliver the closed evaluator/state/cleanup,
universal frozen parent observation bridge, recursive association, frames/thunks,
both refinements or full `Request.Succeeds` obligations. Designing and substantively
reviewing an additive pending-failure matcher is authorized; neither route is
adopted, and frozen V2 and `ProposedContract` remain unchanged and still owed.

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

## Recursive staged values: revised carrier contract

The live consumer approved the precise generic-write, literal/value-dispatch,
saved-RHS and heterogeneous-copy corrections as contract requirements. That
approval neither freezes this interface nor certifies its implementation. This
section specifies carrier and integer cases; it does not claim the still-missing closed state,
conversion coverage, observation adapter or universal laws are implemented.

The checked experimental declarations `Candidate.native256`, `Candidate.SVal`,
`Candidate.SRVal` and `Candidate.SRVals` in the Values module supply these carriers and their
`get`/`amount` helpers. Remaining general-conversion review shapes are:

```lean
convert (F : Source.Fr) (n : Nat) (τ : Source.STy) :
  SRVal E.layout σ → SM E Γ (SRVal E.layout τ)
convertExplicit (F : Source.Fr) (n : Nat) (τ : Source.STy) :
  SRVal E.layout σ → SM E Γ (SRVal E.layout τ)
```

`SM E Γ α` is proposed to be `StageState E Γ →
(Except (StageHalt E) α × StageState E Γ)`: every branch returns its complete
state. Review shapes for `StageState`/`StageHalt` appear below; their transitions
and the recursive evaluator are not implemented. `SVals` and
`SLocals` have indexed nil/cons spines of `SVal`, mirroring `Vals`/`Locals`;
`SData`/`SDataList` carry staged values through aggregate contents. They live
in the overlay alongside original `EMState`, not in a changed Source environment.
References retain Source's address/path semantics; the effective read uses the
active heap space, including actual fresh-heap call boundaries, not an invented
per-value address-space rule. Mapping-key encoding remains a concrete missing
case: it must consume staged keys without first fabricating an original narrow key.

`get (.val v) = .ok v`; every other constructor gives the original
`stuck "not a plain value"`. `amount` on an original value reuses the unchanged
`RVal.amount`; on `.val (.wideInt _ (.int z _))` it is `.ok z.toNat`; literals
use `q.toInt.toNat`; other forms give `stuck "not an amount"`. Neither operation
narrows a pending integer. `mkRet`/`unRet` preserve empty, single and tuple returns
using staged spines, with the original error alternatives. Their exact equations
and the aggregate/key cases remain to be supplied before contract approval.

Embedding `RVal` recurses through its tuple spine and embeds each scalar as
`.original`; scalar projection sends `.original v` to `some v`, recursively
projects `.udvt`, and sends `.wideInt _ (.int z _)` to `some (.int z bounds)`
exactly when the declared bounds hold, otherwise `none`. Tuple projection is
componentwise. Prove `project (embed v) = some v` for every original value, and
full-result injection for every original halt/state, not just successful values.
Partial projection is a diagnostic/stable-boundary operation, never permission to
drop an unprojectable pending failure or add a normalization admission premise.

Same-type implicit conversion is identity, including pending values, because
`Source.convRV` tests type equality before inspecting its value. Original scalars
retain the exact original conversion dispatch: an original uint16 value 256
converted to uint8 by `convRV` still fails `mkInt`. Do not replace that case with
retagging. For a reached `.wideInt` integer conversion, the proposed same-native-
signedness case retains its mathematical value while changing the original index;
it must not prematurely narrow via `mkInt`. Cross-signedness transport still needs
a closed conversion rule and reachable-state proof: a static `Conv` witness alone
does not justify retaining the pending representation. No equal-width/signedness
parent premise is added, and this remaining case cannot be excluded. Explicit conversion dispatches on the original literal/value form before any
integer wrapping. For `.rational q`, `convertExplicit` uses the unchanged
`Source.constExplicit q τ`; for `.hexConst q _`, the fixed-bytes target uses
`mkBytes (natBytes k q.toInt.toNat)`, while every other target uses
`constExplicit q τ`. In particular, literal-to-integer conversion retains
`q.toIntExplicit?` and its `stuck "constant explicit integer"` failure; it is
not `intWrap`. Implicit conversion instead tests source/target type equality
first, then uses `constVal` for rational and non-fixed-bytes hex conversions.

For an already evaluated integer value, explicit conversion to `.int target`
uses `intWrap target z`, including a pending `.wideInt` value's actual native
integer `z`, and returns an original scalar at the cast boundary. The original
value case follows `convExplicitVal`, not the literal rule. Source's reference
branches still precede its scalar-value branch: memory/storage bytes extraction
uses effective overlay reads; same-location reference transport preserves the
reference; other branches follow their exact staged implicit conversions.
String literals and other non-value forms retain the original implicit fallback
dispatch, implemented with staged helpers rather than underlying execution.
The candidate `explicitInteger` helper implements only the integer-value-to-integer
explicit-cast case. Its original-value law preserves the complete Source returned state
at arbitrary helper horizon; its pending-value projectability law is an output property.
Neither proves reached pending execution, implicit transport or general conversion dispatch.
The remaining branches still require separate equations. Any conversion helper reading
memory/storage must use effective overlay reads while entries are live. Fixed,
enum, byte, literal allocation, reference and aggregate conversion cases still
need exact staged equations, including their effects and failures. None may use a
catch-all underlying-Source fallback to make the integer cases appear complete.

The recursive pair/argument/builtin/call routes return `SRVal`/`SRVals`/`SVals`.
In particular, `callInternal` consumes staged parameter values and returns
`SRVal E.layout (Source.STy.ret rs)`. Construct these routes from one closed mutual
evaluator indexed by original syntax/body lookup. The existing
`AssumptionV2.ExpressionCalls` record returns original values and cannot be reused
unchanged or exposed as a caller-supplied equivalence callback.

The proposed assignment equation must include the complete successor-horizon
wrapper: at `n+1`, apply `withLibraryCalldata known τ` to the interior below, using
predecessor `n` and unchanged `plan`/`known` at every recursive operand/location
call. At zero, return Source timeout with the unchanged complete state before
that wrapper. The staged wrapper returns the original unsupported-calldata stuck
error when `known = false` and `τ.containsCalldata`, and otherwise runs its body.

The required interior is
`eval rhs >>= fun v =>
rememberRhs rhsOrigin F rhs v rhsArithmetic >>= fun occurrence =>
evalLoc lhs >>= fun loc => liftSource (get occurrence.value) >>= fun scalar =>
prepareWrite occurrence scalar >>= fun prepared =>
stageWrite prepared loc writePolicy >>= fun receipt =>
checkWritten receipt >>= fun result => return (.val result)`.

Here `rhsOrigin` and `rhsArithmetic` stand for metadata derived by that actual
recursive RHS evaluation. The closed evaluator must expose and thread it together
with `v`; these names are not extra parent inputs or permission to choose metadata
from arbitrary history. That evaluator interface remains to be defined.
`rememberRhs` retains the just-completed recursive RHS occurrence, including its
original type, evaluated `SRVal`, invocation/path and reached history/snapshots,
before destination evaluation can enter a call or append other stage records.
It neither extracts a scalar nor evaluates the RHS again. `prepareWrite` pairs
that saved occurrence with the scalar extracted afterward; it cannot select a
later operation from the destination's history. Both bookkeeping operations are
total and preserve the complete current state. Closed draft definitions and exact
metadata equations appear below; their use at these actual evaluator cuts remains
a proof obligation. They are internal interpreter operations, not caller-supplied callbacks,
reachability certificates or assumed agreement. `writePolicy` is the value-free
selection from the independently associated annotation at this write site; it
contains no evaluated check value, target output or producer-success evidence.
The recursive execution must derive the correspondence among that selection,
occurrence, prepared value and returned receipt. No new parent premise supplies it.
`liftSource` lifts a pure `Source.R` result, preserving state and mapping its halt
to the ordinary Source-halt branch. `checkWritten` runs only the actually selected
post-write check; absent that annotation it adds no guard or narrowing. Its return
is the value at that actual boundary, including the applicable normalization.
Each bind preserves its exact failed state and skips later stages. The native RHS
survives effectful/failing destination resolution; no RHS reevaluation, early
location resolution or extra old-value read is introduced. Casts and explicit
capture checks retain their own reached positions inside this chain. Compound
and bump equations use their distinct order below, not this assignment equation.
These are required equations of an as-yet undefined evaluator, not proved exports.

## Evaluated-value boundary: proposed type shapes

The Operations and Writes companion modules under Candidate implement the following
evaluated-operation and policy carriers. They remain unfrozen. `Operation.source` is
only the original-value compatibility leaf; no `StageOperation` evaluator is implemented.
The arithmetic leaf receives values, never syntax evaluators or target/producer results:

```lean
inductive Operation (D : Source.Layout) : Source.STy → Type where
  | binary {t} : Source.BinOp → Source.Val D t → Source.Val D t → Operation D t
  | unary {t} : Source.PrefixOp → Source.Val D t → Operation D t
  | bump {t} : Bool → Source.Val D t → Operation D t
  | shift {t} : Source.BinOp → Nat → Source.Val D t → Operation D t

Operation.source (checked : Bool) (op : Operation D t) : Source.R (Source.Val D t)
def nativeTy (t : Source.IntTy) : Source.IntTy := ⟨t.signed, 256, by decide⟩

inductive StageOperation (D : Source.Layout) : Source.STy → Type where
  | binary {t} : Source.BinOp → SVal D t → SVal D t → StageOperation D t
  | unary {t} : Source.PrefixOp → SVal D t → StageOperation D t
  | bump {t} : Bool → SVal D t → StageOperation D t
  | shift {t} : Source.BinOp → Nat → SVal D t → StageOperation D t

structure OrdinaryInput (D : Source.Layout) (declared : Source.IntTy) where
  operands : StageOperation D (.int declared)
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

`Operation` is the original-value compatibility leaf; `StageOperation` consumes
effective staged reads and already evaluated staged operands. `Operation.source` uses unchanged `binVal`, `unaryVal`, `incDecVal`, `shiftVal`,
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

## Selected state representation: typed overlay

Revision using the consumer's identified additional semantics is selected before
implementation; R11 and every existing premise remain intact. The selected representation is the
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
  value : SVal E.layout τ
  arithmetic : Option (Σ t : Source.IntTy, OrdinaryInput E.layout t)

inductive PendingSite (E : Source.Env) (Γ : Source.RCtx)
    (τ : Source.STy) where
  | write (destination : Source.Loc E.layout Γ τ)
      (operandOld : Option (SVal E.layout τ))
  | capture (syntheticCtx : Source.RCtx) (stored : Source.STy)
      (slot : Source.Idx syntheticCtx stored)

def PendingSite.placement : PendingSite E Γ τ → Placement
  | .write _ _ => .afterWrite
  | .capture _ _ _ => .afterCapture

structure ReachedStage (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  prepared : PreparedValue E Γ τ
  site : PendingSite E Γ τ
  checkType : Source.IntTy
  narrow : NarrowInput E.layout checkType site.placement

inductive WriteResult (E : Source.Env) (Γ : Source.RCtx)
    (τ : Source.STy) where
  | ordinary (value : SVal E.layout τ)
  | numericSelected (value : SVal E.layout τ)
      (stage : ReachedStage E Γ τ)
  | referenceCopy (value : SVal E.layout τ)
      (isReference : τ.byRef = true)
```

The Writes companion module under Candidate implements these data declarations, without their still-missing
closed transitions or correspondence proofs. `WriteResult.storedValue` extracts the stored result;
`selectedStage` returns metadata only for `numericSelected`. Neither accessor runs `checkWritten`,
normalizes a pending value, or asserts agreement among the separate result/receipt fields.
`PreparedValue.value`
retains the actual typed result of the reached evaluation/extraction/conversion;
Boolean and reference values need no numeric fields. An original reference is
retained in `.original`, while reads/copies follow its effective overlay contents.
Only `WriteResult.numericSelected` carries a numeric-check receipt. Constructor
selection is computed by the closed interpreter from the actual helper branch and
associated check, never supplied by a caller or inferred from producer success.
Ordinary arithmetic without a selected narrow check may return `ordinary`; its
actual arithmetic provenance remains in the reached history.

`referenceCopy` covers an actual reference-copy helper path, with the type witness
derived by its dispatch. It may perform multiple ordered reads, writes, allocations
and journal updates. Reference local rebinding follows its actual local write
branch and need not produce `referenceCopy`. All effects belong to the complete
returned `StageState`, not an invented scalar-write summary. Every helper must
read the effective overlay; these constructors authorize no Source fallback.

A failed `stageWrite` returns its exact halt and reached state through `SM`, with
no successful `WriteResult` and no `checkWritten` call. Partial effects of a failed
reference copy remain exactly where its actual helper leaves them; failure alone
does not roll them back. `checkWritten` returns the retained value unchanged for
`ordinary` and `referenceCopy`, adding no guard or normalization. For
`numericSelected`, it runs only the actual selected check and normalization, using
the computed post-write value. Its failure retains the reached write effects and
actual payload until an actual cleanup boundary runs.

The capture site's stored type is independent of the original expression index.
Its typed slot, stored value and post-capture check input must be related by the
actual conversion/capture equations, including UDVT and differing widths. Generic
carriers do not supply those equations, close reference-copy dispatch, or prove
reachability.

`assignCopy` has its own heterogeneous protocol, not the same-type `assign`
spine above. Retain the original RHS type `σ`, its `RExpr E Γ σ` and evaluated
`SRVal E.layout σ`, separately from destination type `τ` and its actual
`σ.copiesTo τ = true` syntax witness. Evaluate that RHS, then resolve the
location; a non-storage destination fails with `stuck "copy target"`. At a
storage path `p`, the staged `copyInto F n τ p` dispatches on that retained RHS:
string literals copy bytes data, calldata references perform their actual
calldata-to-memory conversion before copying, and remaining `.val` forms use the
applicable staged `storeVal`. Other forms retain `stuck "copy source"`.
After successful copying, compute and return the destination `storRef τ p`,
including its own possible failure; do not return the copied RHS value or
fabricate a `PreparedValue τ` for its differently typed syntax. Keep each
partial effect and failed state in order. This requires a separate constructor
equation and provenance receipt; `WriteResult.referenceCopy` alone is not its
coverage proof. Same-path storage copies may have no effects, so neither the
result constructor nor the type witness claims that a write occurred.

The prepared numeric result (when present) and
later observed narrow-check input are distinct reached-stage values, not mutually
independent interpreter inputs or an assumed agreement. The actual conversion,
write/capture and overlay lookup determine their relationship. Original destination
and operand types, native representation, check type and placement must each come
from the associated construction. Prove necessary type/range/conversion facts;
never add equal-width or equal-signedness admission premises. `arithmetic = none`
permits narrow-only validation (including `narrowPost`'s non-arithmetic branch),
not an identity/fake arithmetic operation. `some` retains the actual arithmetic
operation, whether or not an ordinary guard was installed.

`ReachedStage` is an output receipt, not executable input to `stageWrite` or
`stageCapture`. Their inputs are the reached prepared value, resolved destination
(or fresh capture slot), and value-free narrow policy. They compute the effective
written/captured value and construct `narrow.value` themselves. No caller supplies
that value or an agreement certificate.

Transition construction must derive provenance from recursive evaluation; a record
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

### Closed overlay tables and transition contract

The proposed representation is original typed backing state plus finite typed
views, not a widened Source environment. The local/parameter spines have an experimental implementation in the Locals
companion module under `Candidate`. The complete heap/table machinery and transitions remain review shapes,
not implemented declarations.

```lean
mutual
inductive SData (D : Source.Layout) : Source.STy → Type where
  | original {τ} : Source.Data D τ → SData D τ
  | val {τ} : SVal D τ → SData D τ
  | bytes {l} : List UInt8 → SData D (.bytes l)
  | string {l} : List UInt8 → SData D (.string l)
  | array {l τ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
      (xs : Fin len → SData D τ) : SData D (.array l τ n)
  | struct {l d} : SDataList D (D.fields d) → SData D (.struct l d)
inductive SDataList (D : Source.Layout) : List Source.STy → Type where
  | nil : SDataList D []
  | cons {τ τs} : SData D τ → SDataList D τs → SDataList D (τ :: τs)
end

abbrev CellPatch (E : Source.Env) :=
  Σ p : Source.SPath, Option (SVal E.layout (E.cellTy p))
structure StoreView (E : Source.Env) where
  base : Source.Storage E.layout E.cellTy
  patches : List (CellPatch E)
structure AccountView (E : Source.Env) where
  balance : Source.Monetary.Balance
  nonce : Nat
  code : Option Nat
  storage : StoreView E
abbrev Accounts E := List (Solidity.Roadmap.Address × AccountView E)
abbrev Transients E := List (Solidity.Roadmap.Address × StoreView E)
structure HeapView (E : Source.Env) where
  base : Source.Heap E.layout
  objects : List (Nat × (Σ τ, SData E.layout τ))
  next : Nat
structure CaptureFrame (E : Source.Env) where
  types : Source.RCtx
  values : SLocals E.layout types
structure LocalFrame (E : Source.Env) (Γ : Source.RCtx) where
  invocation : Nat
  values : SLocals E.layout Γ
  captures : CaptureFrame E
inductive OverlayUndo (E : Source.Env) where
  | accounts : Solidity.Roadmap.Address → Accounts E → OverlayUndo E
  | transients : Solidity.Roadmap.Address → Transients E → OverlayUndo E
```

The experimental `LocalFrames` companion implements the proposed `CaptureFrame`
and `LocalFrame` carriers with pure `push`, `capture`, current-local `set`, and
context-changing `withValues`. Their exact laws retain invocation and reached
capture contents, expose new/shifted capture slots intrinsically, and preserve
pending values without projection. `frame_original` concerns current-local
projection only; it is not whole-frame Source association. A failed projection
of a pending capture neither rejects its insertion nor selects backing data.
`withValues` is a typed replacement operation, not a `sub` or call cleanup policy.
Capture lifetime, correct invocation ownership and complete frame transitions
remain obligations of the closed evaluator.

All tables are newest-first. The staged aggregate indices and length witnesses
match `Source.Data`. The candidate `Aggregates` companion implements these carriers,
scalar extraction (`SData.asVal`) and indexed field lookup/update
(`SDataList.nth`, `SDataList.setNth`). Their original-data laws are
`asVal_embedData`, `nth_embedDataList` and `setNth_embedDataList`.
These helpers neither project unrelated pending fields nor implement heap/storage
transitions or complete aggregate projection. Original mapping data is retained as data,
not replaced by an arbitrary evaluation function. Memory aggregate access still
rejects a mapping object where the original helper rejects it. Storage mappings
are accessed by encoded paths: staged integer keys use the native value's word
encoding; bytes/string keys read the effective referenced object. Complete key
and aggregate conversion equations remain required; no projected narrow key or
unsupported-key exclusion is an input to these operations.

### State, finite history and outcome carriers under review

A current staged context must not require original `Source.Locals` at that same
context. In `Source.execS`, `declInit` evaluates/converts/extracts under `sub`
and returns `.normal (.cons value locals)`; `declTuple` returns the extended
`pushVals` locals. A staged pending initializer may have no original narrow
value. This is a carrier requirement, not a proved successful-Request example.
Keep the actual original entry snapshot at its own context and current effective
locals in the staged spine. Do not invent a narrow default for a new local.

The following replaces the mandatory `base : Source.EMState E Γ` proposal.
It preserves the previously specified overlay-undo/inherited-journal model.
The experimental `StateCore` companion now implements the core record below
(using the explicit locals/state pair underlying `Source.EMState`), `ofSource`,
journal/heap-space adapters and journal/log rollback. Original initialization
embeds function locals at their own existential context and uses fresh ID zero
with next counters one. Exact roundtrip/commutation laws keep current effective
views separate from the immutable entry snapshot. `core_rollback_original`
compares the complete initialized rollback result while explicitly retaining the
entry snapshot, and a control checks the actual Source helper. Setters alone do
not prove reachability or coherence; no heap projection or backing fallback is
introduced. Execution and observation transitions remain
unimplemented, and none of these are approved consumer exports.

```lean
structure StateCore (E : Source.Env) (Γ : Source.RCtx) where
  originalSnapshot : Σ Δ, Source.EMState E Δ
  backing : Source.St E
  active : LocalFrame E Γ
  suspended : List (Σ Δ, LocalFrame E Δ)
  fnLocals : Σ Δ, SLocals E.layout Δ
  accounts : Accounts E
  transients : Transients E
  heaps : List (Nat × HeapView E)
  activeHeap : Nat
  nextHeap : Nat
  nextInvocation : Nat
  undo : List (OverlayUndo E)

inductive OriginalNode (E : Source.Env) where
  | expr {Γ τ} : Source.RExpr E Γ τ → OriginalNode E
  | location {Γ τ} : Source.RLVal E Γ τ → OriginalNode E
  | statement {R M k Γ Δ} : Source.RStmt E R M k Γ Δ → OriginalNode E
  | items {R M k Γ Δ} : Source.RItems E R M k Γ Δ → OriginalNode E
  | body : Source.RBody E → OriginalNode E

structure Visit (E : Source.Env) where
  origin : LoopExhaustionReference.Origin
  original : OriginalNode E
  invocation : Nat
  calls : List Source.Decl
  glob : Source.Glob E
  frame : Source.Fr
  parameterCount : Nat
  plan : Source.FailureExecution.RuntimePlan
  calldataKnown : Bool

inductive Cut where
  | beforeOperand | afterOperand (index : Nat) | afterConversion | afterLocation
  | beforeWrite | afterWrite | afterCapture | afterCheck
  | scopeEnter | scopeExit | callEnter | callExit | rollback

inductive CheckInput (E : Source.Env) where
  | ordinary {t} : OrdinaryInput E.layout t → CheckInput E
  | narrow {t placement} : NarrowInput E.layout t placement → CheckInput E

inductive HistoryData (E : Source.Env) where
  | cut : Cut → HistoryData E
  | prepared {Γ τ} : PreparedValue E Γ τ → HistoryData E
  | check : CheckInput E → HistoryData E
  | written {Γ τ} : WriteResult E Γ τ → HistoryData E

inductive History (E : Source.Env) : Nat → Type where
  | empty : History E 0
  | step {n Γ} : History E n → Visit E → HistoryData E →
      StateCore E Γ → List (Fin n) → History E (n + 1)

structure StageState (E : Source.Env) (Γ : Source.RCtx) where
  core : StateCore E Γ
  length : Nat
  history : History E length

abbrev SomeSnapshot (E : Source.Env) := Σ Γ, StageState E Γ

structure CheckFailure (E : Source.Env) where
  visit : Visit E
  input : CheckInput E
  before : SomeSnapshot E
  after : SomeSnapshot E

inductive StageHalt (E : Source.Env) where
  | source : Source.Halt → StageHalt E
  | refused : CheckFailure E → StageHalt E
  | assertion : CheckFailure E → StageHalt E

inductive StageOut (E : Source.Env) (Γ Δ : Source.RCtx) where
  | normal : SLocals E.layout Δ → StageOut E Γ Δ
  | ret : SLocals E.layout Γ → StageOut E Γ Δ
  | brk : SLocals E.layout Γ → StageOut E Γ Δ
  | cont : SLocals E.layout Γ → StageOut E Γ Δ

abbrev SM (E : Source.Env) (Γ : Source.RCtx) :=
  ExceptT (StageHalt E) (StateM (StageState E Γ))
```

The experimental `Outcomes` companion implements these `CheckFailure`,
`StageHalt`, `StageOut` and `SM` carriers. Constructor-disjointness laws keep
Source timeout distinct from refusal and assertion; no exhaustion outcome is
added. Pure/halt/lift/bind run laws retain the complete reached state and exact
Source error payload. `SM.liftSource` injects only an already computed pure
Source result, not an arbitrary Source state computation. Generic bind algebra
is not the closed evaluator: actual transitions must compute their inputs.
No `attempt`, catch behavior, assertion policy or cleanup is implemented here.

### RHS bookkeeping: candidate saved-value operations

The following draft records the current post-RHS state without appending history,
extracting a scalar or inspecting later destination records. `RememberedRhs` is
local continuation data, not a field of `StateCore` or `HistoryData`; otherwise
embedding its complete snapshot there would introduce a recursive state/history
cycle. Its snapshot retains the inclusive history prefix already reached.

```lean
structure RememberedRhs (E : Source.Env) (Γ : Source.RCtx) (τ : Source.STy) where
  origin : LoopExhaustionReference.Origin
  frame : Source.Fr
  original : Source.RExpr E Γ τ
  value : SRVal E.layout τ
  arithmetic : Option (Σ t : Source.IntTy, OrdinaryInput E.layout t)
  snapshot : StageState E Γ

def rememberRhs (origin : LoopExhaustionReference.Origin) (frame : Source.Fr)
    (original : Source.RExpr E Γ τ) (value : SRVal E.layout τ)
    (arithmetic : Option (Σ t : Source.IntTy, OrdinaryInput E.layout t)) :
    SM E Γ (RememberedRhs E Γ τ) :=
  ExceptT.mk fun st => (.ok ⟨origin, frame, original, value, arithmetic, st⟩, st)

def prepareWrite (saved : RememberedRhs E Γ τ) (scalar : SVal E.layout τ) :
    SM E Γ (PreparedValue E Γ τ) :=
  pure { origin := saved.origin
         invocation := saved.snapshot.core.active.invocation
         frame := saved.frame
         original := saved.original
         value := scalar
         arithmetic := saved.arithmetic }

theorem rememberRhs_run (origin frame original value arithmetic)
    (st : StageState E Γ) :
    (rememberRhs (E := E) (Γ := Γ) (τ := τ) origin frame original value arithmetic).run st =
      (.ok ⟨origin, frame, original, value, arithmetic, st⟩, st) := rfl

theorem prepareWrite_run (saved : RememberedRhs E Γ τ) (scalar : SVal E.layout τ)
    (st : StageState E Γ) :
    (prepareWrite saved scalar).run st =
      (.ok { origin := saved.origin
             invocation := saved.snapshot.core.active.invocation
             frame := saved.frame
             original := saved.original
             value := scalar
             arithmetic := saved.arithmetic }, st) := rfl
```

The experimental `RememberedRhs` companion implements this carrier and both
bookkeeping functions. Its additional `prepareSaved` helper extracts directly
from `saved.value` using `Candidate.get`, then calls `prepareWrite` with that
actual scalar, or propagates the exact Source extraction error. It returns the
later current state unchanged on both paths; it neither restores the saved
snapshot nor inspects current history. `prepareWrite` alone remains a metadata
constructor whose scalar argument has no established connection to the saved
raw value. Pending scalar extraction does not project or narrow it, and literal
extraction preserves the existing error instead of inventing a conversion.

These equations specify bookkeeping only; they do not prove the actual evaluator
calls these helpers at the required cut. The recursive assignment equation must
supply the origin/frame/syntax and arithmetic provenance of the just-completed
RHS, then preserve `saved` across destination evaluation. Its later scalar is the
result of `get saved.value`, not an independently supplied agreement premise.
The saved snapshot and current state may differ after destination evaluation;
`prepareWrite` uses the saved invocation and leaves the current state intact.
No external receipt, projectability test, target result or producer-success test
selects these arguments. If destination evaluation or extraction fails, no
`PreparedValue` is returned. A reachability proof must also establish that
successful destination evaluation restores the actual outer invocation/frame.
Heterogeneous copy retains `saved.value` at its original RHS type and uses its
separate copy protocol; this same-type `prepareWrite` is not its constructor.

`originalSnapshot` retains the exact original state supplied to `stable`, at its
own context. An enabled staged run initializes it from its actual entry and keeps
it immutable; it is not current state, a rollback target or permission to project.
Canonical legacy-result injection instead applies `stable` to the returned state,
so that wrapper's snapshot is the original result state, not the execution entry.
Do not infer initial-state association from it: that association still comes from
the actual original execution and its independently associated annotation.
Within `SM E Γ`, installed locals and function locals are exclusively
`active.values` and staged `fnLocals`. Statement execution additionally threads
explicit staged locals and returns their successor in `StageOut`; these are not
competing authoritative state fields. At an `SM E []` statement boundary,
`StageOut.normal` owns the resulting Δ locals while `active.values` retains the
restored outer empty-context environment. The closed statement and `sub`
transitions must establish this ownership without consulting backing locals.
Staged `sub` must return inner final locals on success and restore outer locals
on both success and failure, retaining the resulting global state as Source does.
Capture ownership and retention across this boundary remain a separate required
protocol: restoring an entire `LocalFrame` is not yet a justified cleanup law.
`backing.fnLocals` and `backing.heap` are
backing data while their staged representations are active; no helper may choose
between the two representations according to projectability. Events, logs and
resource cursor use the authoritative fields in `backing`, with no independently
mutable duplicates. The original execution journal remains in `backing.ex`;
world/transient backing is fixed while its overlay undo stack is active. Original
no-overlay helpers may not mutate it behind a pending effective view.

The experimental `StatePrimitives` companion provides closed `SM.locals`,
`setLocals`, `getLocal`, `setLocal` and explicit `rollback` operations. The local
operations use only installed `active.values`; setters retain invocation,
captures, function locals, suspended frames, global fields, original snapshot
and current history. `setLocal` accepts an already evaluated staged value and
resolved typed index without conversion, projection or re-evaluation. Its
write-then-read law retains pending values, and its write-then-halt law retains
the actual update for every halt constructor. Original-value compatibility
retains the entry snapshot while comparing the actual Source local branches.
`rollback` changes only the effective journal and logs through `StateCore.rollback`;
it is explicitly invoked, not automatically selected by any error tag. These
primitive operations do not record history cuts or define statement-successor
locals, scope/call cleanup, capture lifetime, guard policy or general location
dispatch. The closed evaluator must supply that sequencing and provenance.

The experimental `StoragePrimitives` companion reads the effective persistent or
transient store selected by `E.transientRoot` at `F.this`. `SM.readCell` applies
the existing default-value semantics; explicit raw clearing is not automatically
a failed read. `readAt` reads before testing the requested type. `writeAt` tests
the supplied value type before static-frame rejection and never reads the old
cell. Successful `setCell` invokes exactly one closed `StorageOp`, even for
clearing or an identical repeated value; readback retains pending values without
projection. Complete run laws preserve every field outside the journal update,
including snapshots, captures, heap, resource cursor and current history.
`applyStorage` exposes only the existing closed operation datatype, not arbitrary
account-update functions. Original-read compatibility compares the actual Source
helper; successful overlay writes are not structurally equated to Source backing
updates. Journal materialization, recursive reference copying, guard sequencing,
recorded provenance and evaluator composition remain required.

Storage frame laws now preserve raw cells and effective/default reads at a
distinct path in the same frame, splitting both paths' transient classifications.
A different address preserves the entire effective queried store, even at the
same symbolic path. The monadic sequencing equations retain the state after the
successful write on both subsequent read success and failure; static rejection
skips the read. These are single-cell laws, not a disjointness claim for recursive
copy operations or an independently established Source association.

An explicitly executed rollback after one successful `applyStorage`/`setCell`,
using that operation's actual predecessor journal/log lengths, returns the exact
predecessor `StageState`. No reachability premise or projectability test is needed.
The static branch skips rollback and returns its unchanged empty-revert state.
These primitives do not record history, so this equation cannot erase entries
recorded by later evaluator sequencing. It does not roll back earlier operand
effects, restore heaps at call boundaries or select automatic cleanup for halts.

`Visit.parameterCount` retains Source's `nps`, the parameter count used for
return-slot offsets; it is not modifier fuel. Recursion horizons remain explicit
arguments of execution and reachability laws, not fields of recorded visits.
This avoids recording fuel-only differences in completed histories, but does not
prove stability or any fuel correspondence. Timeout remains a distinct halt.

`StateCore` contains no history or receipt embedding history. `HistoryData` is
also history-free: prepared/check/write payloads are the earlier pure records,
not execution functions, state-agreement proofs or arbitrary transition callbacks.
A history step stores a complete core snapshot at its actual context; its explicit
references are indices strictly below that step. `snapshotAt` must reconstruct
that entry's core together with its entire history prefix through the entry,
not pair an old core with the current later history. The newest-entry equation
returns the stored core and the whole current `History.step`; older-entry lookup
recurses into its predecessor. Thus every recovered snapshot retains all preceding
overlay versions without a recursive record containing itself.

The experimental `History` companion implements the proposed original-node,
visit, cut, check-input and history-data carriers, finite `History`, `StageState`
and `SomeSnapshot`. `snapshot_last` returns the complete current prefix;
`snapshot_old` recurses into the predecessor, and `snapshot_length` is exactly
index plus one. `StageState.record` appends the current core without modifying it;
`record_snapshot` retrieves that inclusive snapshot. Controls distinguish older
and newer entries at different local contexts. These operations do not execute
payloads, validate dependency/provenance or establish fuel correspondence.

The interpreter alone computes visits, payloads, references and snapshot cuts.
Bounds on references establish only existence of an earlier entry, not that it is
the correct operand, frame or write. Prove the actual predecessor relation from
closed transitions. History tags are not those transitions: exact local writes,
account/transient mutation, heap allocation/update/install/restore, capture and
scope/call cleanup equations remain required. Do not accept an arbitrary history
or a well-formedness certificate as a parent input.

`CheckFailure.input` distinguishes an ordinary operation guard from a reached
narrow guard. Ordinary refusal can precede destination resolution/write, so it
must not require a fictitious `ReachedStage` write/capture receipt. The before
and after contexts are retained independently; exact constructor laws must derive
their real relationship. In particular, declarations and heterogeneous copies
need their own provenance equations; the same-context assignment receipt alone
does not cover them. Each narrow failure must be derived from its actual prior
write/capture and policy, even though its raw record is constructible as data.

These halt constructors distinguish candidate observations; they do not approve
assertion catch semantics or cleanup. Only execution laws may establish that a
reachable refusal has the actual ignoring policy and a false successful check,
or that a reachable assertion has the actual checking/panic-data interpretation.
Original halts retain their exact payload; no capacity halt, timeout conversion
or synthetic Source state is introduced by this representation.

`sub` must restore the saved outer staged locals on success and failure while
retaining inner global/overlay changes; capture ownership requires its own protocol. Declaration context extension remains
in `StageOut.normal`, as in Source, not in a silently changed outer monad context.
Rollback changes the specified journal/log prefixes only; it does not restore
locals, captures or heap. Staged modifier/placeholder continuations must be closed
control data preserving actual body lookup and staged locals. Original `Source.Ph`
contains original locals and cannot silently stand in for them; no function field
is added to `StateCore` to hide that remaining evaluator obligation.

A staged continuation must retain the actual original body/signature, decorated
remaining modifier arguments, structural paths and call stack, with staged
`orig` locals distinct from current staged `fnLocals`. At a placeholder, preserve
Source's context-equality check before either resume path. The legacy pipeline
uses current function locals; viaIR zeroes the return slots of retained continuation
locals `orig`, captured after that modifier's argument evaluation, not necessarily
function-entry locals or `originalSnapshot`. Neither path may substitute the other or project pending
locals to obtain an original `Ph`. At zero horizon, timeout precedes this check.
For `runMods`, preserve argument evaluation before dispatched modifier-body lookup,
then the parameter-context check,
saving the outer function locals, installing the reached argument-evaluation
locals, attempted execution, reading returned function locals, restoring the saved
ones, then propagating the outcome or checking the returned context. Derive these
ordered equations for the closed evaluator, including failure states and the
separately reviewed refusal/assertion cleanup. A stored resume callback or a
caller-supplied continuation/frame certificate cannot replace those equations.

`stable` embeds an arbitrary original state: `originalSnapshot` retains that exact
state at its own context, `backing` is its global state, and active/staged function
locals embed its actual locals. Override/undo/history tables and captures are
empty; heap space 0 contains its original heap with `next = heap.next`; root
invocation is 0 and fresh heap/invocation counters start at 1.
It is total on all original states; no new well-formedness admission is requested.
Reachability must prove freshness, scope consistency and heap bounds from this
initializer and the closed transitions, not accept them as caller certificates.
Frame context `F` remains an interpreter configuration input; reached receipts
copy the actual `F`. It is not a LocalFrame field to be invented from an EMState.
For raw legacy equality, `inject` uses the canonical empty tables/history/stacks,
heap ID 0, and fixed fresh counters of `stable` at the returned original state.
The named whole-program legacy branch reuses the existing original execution and
injects its full result. Its lookup is the completely legacy decoration of the
actual original program. This is not a fallback for an unannotated expression in
an enabled program: entered annotated callees still use the closed staged evaluator.
No equality may erase noncanonical metadata from an enabled result by fiat.

**Raw lookup and write equations.** `rawCell view p` searches patches; a matching
`none` is an explicit clear, not a failed search. With no matching patch it returns
`view.base.cell p` mapped through `.original`. `readCellView` returns a present
raw value, or applies the unchanged Source default when the raw cell is absent.
Effective account/transient lookup chooses the newest address override, otherwise
embeds the corresponding backing account/store. This is the only backing fallback:
it is justified by absence of a matching entry, never by failure to project one.

The proposed pure lookup boundary distinguishes three results explicitly:
`lookupPatch p patches : Option (Option (SVal E.layout (E.cellTy p)))`.
Outer `none` means no matching path; `some none` means the newest matching
entry clears the cell; `some (some v)` returns that exact staged value. The
path equality transports the stored dependent value to `E.cellTy p`. Search
stops at the first matching path even when its payload is `none`. Thus clearing
an integer cell backed by a nonzero value reads the Source integer default zero,
not the old backing value; clearing a type without a default still reads `none`.

For this pure boundary, require empty-overlay agreement with `Storage.cell` and
`Storage.read`, first-match and unequal-head equations, and controls for duplicate
paths, explicit clearing and unprojectable values. Heap lookup analogously retains
an unprojectable newest object rather than falling back to the backing heap.
Typed heap access must report exactly `"dangling memory reference"` for an absent
object and `"memory object type"` for a present object of the wrong type, in that
order. These are proposed read-helper obligations, not implemented exports or
proofs of allocation freshness, active heap ownership, journaling, rollback,
complete state projection or recursive execution.

The experimental `ReadViews` companion now implements `CellPatch`, `lookupPatch`,
`StoreView.cell/read`, `HeapObject`, `lookupObject` and `HeapView.get/at`.
Its checked original-read laws are `cell_original`, `read_original` and
`heap_original`; first-match, unequal-head and clearing laws are `lookupPatch_head`,
`lookupPatch_other`, `cell_head`, `read_cleared`, `heap_head` and
`lookupObject_other`. Its pure `HeapView.at` retains the exact Source error order.
The integer controls quantify over paths with the required derived `E.cellTy`;
they are helper laws, not independently assembled `Request.Succeeds` witnesses.
`HeapView.next` is retained without a freshness/boundedness assertion. None of
these definitions implements mutation, active heap ownership, cleanup, full-state
projection, a recursive evaluator or the frozen parent observation bridge.

Closed mutation inputs are `setPersistentCell address path optionalValue`,
`setTransientCell address path optionalValue`, and `setBalance address balance`.
Their fields are values, not `Source.Op.account`'s arbitrary update function.
They preserve unmodified fields of the current effective account. Persistent
mutation pushes the changed address and previous entire Accounts table onto
OverlayUndo and prepends
the updated effective account. Transient mutation analogously records its address and snapshots Transients.
Transfers retain their original ordered balance updates and same-address branch.
Static/type checks execute before these effects exactly where their original
helper performs them; the effect constructor does not make a failing write valid.

`undoOne` pops a table snapshot and restores that table exactly. If overlay undo
is empty it applies Source.ExecState.undo to backing execution state. The effective
journal length is `undo.length + backing.ex.journal.length`. Reached marks save that
length and log length; `rollbackTo` performs the exact difference in undo steps
then the original log drop. Reachability proves the tables are back at their
initial form before undo crosses into inherited journal entries. Snapshotting the
whole finite table preserves whether an override existed, not just its observed
value. The saved address identifies the exact Source.Entry during materialization;
same-value writes still produce entries, so it cannot be inferred from differences.
Heap/local/capture restoration is separate and never follows merely from
journal rollback. Materialization must convert effective views and all undo
entries together; normalizing a value may not add a write or journal entry or
mutate backing storage while retaining snapshots relative to its previous value.

The experimental `StorageUpdates` companion implements typed `StoreView.set`,
`AccountView`, `Accounts`, `Transients`, `OverlayUndo` and a local `JournalView`
bundling backing execution state with the effective tables and their snapshots.
`StorageOp` has only persistent-cell, transient-cell and balance constructors with
evaluated values. `JournalView.apply/undoOne/journalLength` satisfy exact undo,
unchanged backing, journal growth, address-disjointness and effective-update laws;
`set_original_cell` proves pointwise original storage compatibility. Same-value
writes still snapshot the table and increment the effective journal length.
`JournalReachable` starts at `ofExec` and closes under these local updates;
`reachable_undo` derives closure under undo. `reachable_empty_tables` and
`reachable_inherited_undo` derive the absence of stale tables and exact inherited
undo at the empty-overlay boundary. Arbitrary manually constructed views do not
satisfy that boundary theorem automatically. The eventual evaluator must derive
membership, never require it as a new parent admission condition. Static/type
checks, ordered transfers, log rollback, whole-state cleanup, journal materialization
and correspondence to actual Source execution remain separate unfinished work.

The experimental `Rollback` companion adds `JournalView.run`, `undoN` and
`rollback`, plus `rollbackFields` for the journal/log pair. Its run-length and
undo laws restore the exact prior `JournalView`; local reachability is preserved.
`rollback_original_fields` matches original counted undo and log dropping, and
`rollback_fields_run` restores older logs after newly prepended logs and updates.
Oversized marks use truncated subtraction without inventing an error or undo step.
A kernel control equates the complete original `Source.rollbackTo` EM result with
these fields and preserves the current heap, events, locals and resource cursor.
This does not restore the heap saved by `mark`, run staged refusal cleanup, or
prove correspondence for the complete staged evaluator. Undo counts are neither
fuel nor annotation exhaustion; their resource laws remain separate.

**Heap equations.** `heapGet space a` selects the newest object override at `a`,
otherwise embeds `space.base.get a`. `alloc object` returns `space.next`, prepends
that exact staged object, and increments next by one. `write a object` checks
its effective heap type, then prepends the replacement and preserves next.
Prove `a ≥ next → heapGet a = none` from initialization/allocation/write, not as
an input premise. Member/element updates replace the entire effective aggregate,
so aggregate reads and copies see staged descendants. Preserve object-kind,
bounds, element/field-type and heap-type checks in their actual order. Where the original helper allocates a copy, it copies the effective source object;
aliasing and storage-copy paths retain their original behavior. No copy helper may
bypass applicable patches via backing heap.

The experimental `HeapUpdates` companion implements heap-local `HeapView.ofHeap`,
`ty`, `alloc` and `put`. A failed `put` returns the exact error and unchanged heap;
a successful one retains the backing heap and allocation counter. `put_ty`
preserves every effective object type. `alloc_original_get`, `ty_original` and
`put_original_get` give pointwise compatibility with original heap operations;
they do not equate the different heap representations or prove whole-state execution.
`HeapReachable` is the inductive closure of original heaps under these local
allocation and write functions, including failed writes. `reachable_bounded` and
`reachable_alloc_fresh` derive bounds and freshness for that closure. The later
closed evaluator must prove its heaps belong to this closure; no external
reachability certificate or parent admission premise is introduced. Active-space
identity, call ownership, snapshots, rollback and recursive execution are still
unimplemented here. This helper does not establish the observation bridge.

The experimental `HeapSpaces` companion now implements the registry metadata
operations `ofHeap`, `get`, `installEmpty` and `restoreSpace`. `install_exact`,
`install_other`, `restore_other` and `restore_install` prove their exact local
lookup/restoration behavior; `install_bounded`, `restore_bounded` and
`install_fresh` track registry-key bounds and freshness. Restoration removes all
shadow entries for the completed active child, preserves every other lookup,
and never rewinds the counter. Controls retain a pending caller object across
nested spaces and distinguish identical numeric addresses in different spaces.
These are total metadata operations: `Bounded` constrains registry keys only,
not active-space membership or saved-token validity. The closed evaluator must
derive actual saved-token provenance and integrate heap updates, call boundaries,
errors and cleanup. No new runtime error, parent premise, complete-state law or
approved consumer export follows from this component.

The same companion now connects concrete heap operations through `allocActive`
and `putActive`. They select the effective active heap, then invoke its existing
allocation/write function once on already evaluated data. `putActive_failure`
retains the entire original registry, including shadows. Successful operations
prepend the reached heap under the same active ID. `allocActive_state` and
`putActive_state` preserve registry bounds, both space-identity fields and every
other space lookup for all returned outcomes; heap-local allocation bounds remain
separate. `restore_reached_child` restores the exact predecessor registry after
an arbitrary reached child replacement, with only the space counter advanced.
Outer `none` is solely missing active registry membership, not a Source halt,
timeout, annotation refusal or exhaustion. The closed evaluator must derive
membership at actual reached operations; these helpers add no parent premise.

`HeapSpaceReachable` records only the concrete local transitions: original heap,
returned allocation/write outcomes (including failed writes), entry pushing the
actual saved active ID, and restoration consuming the stack head. There is no
empty-stack restoration constructor. `space_reachable_wf` derives registry bounds,
distinct live space IDs and a reachable heap at every active/suspended ID;
`space_reachable_active` then derives active membership and heap-local bounds.
`space_reachable_operations` excludes missing-registry results for this closure.
A nested control retains pending parent data through child allocation, failed
write and two matching returns. This is not a Source call-provenance relation:
the closed evaluator must prove its actual transitions belong to this closure,
including any further registry operation, without adding a parent premise.

`installEmpty` allocates the fresh heap-space ID, installs an empty HeapView and
makes it active; it retains the previous space and returns its ID as a saved
boundary token. It changes no account/transient/local/log/resource field.
`restoreSpace saved` removes the completed child space and reinstates the saved
space with its reached pending entries; the monotone ID counter is not rewound.
Nested restoration uses the actual saved token, never just a numeric heap address.
Ordinary allocation/write changes no space ID. Actual call entry changes local
invocation ownership/capture scope and retains the active space; it does not assert heap
immutability during zeroVals/body evaluation. Generic local `sub` is not itself a new invocation: lexical scopes follow their
actual typed extension/restoration, while call entry allocates invocation identity.
`sub` restores the saved outer locals on both success and failure and returns
the child's reached typed locals where the original operation returns them,
retaining reached global effective state.
Capture allocation prepends one typed value: fresh `.here`, old indices `.there`.
Checked captures remain owned until the actual scope-exit transition.

Required exact laws, quantified over every reached predecessor and all helper
inputs, are `internal_same_heap_space`, `install_empty_space_exact`,
`restore_suspended_space_exact`, `same_space_alias_observation`,
`different_space_nonalias`, `allocation_preserves_space`, and full-result
`library_stage_run`/`instance_stage_run`. Their side conditions are constructor
branches of the evaluator, not new parent assumptions. The latter equations must
include preflight/depth/ABI/encoding failures before installation, the reached
installation boundary, attempt, restoration before inspecting ordinary outcomes,
revert-only journal/log rollback, and post-cleanup resource failures. Refusal and
assertion boundaries require their separately reviewed outcome rules below.
`fixed_length_no_heap_read`, `index_location_before_validation` and
`mem_read_write_stage_exact` preserve declared-bounds failure before heap lookup,
and later dangling/kind/actual-bounds/type failures. No array-only shape invariant
is assumed for `.mem addr i`, whose actual object may select the struct arm.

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

### Append-arithmetic protocols are separate required cases

The staged constructor family must include append arithmetic, not encode it as
an already existing scalar destination. `Arms.lean` emits `pushOpAssign` or
`pushIncDec`, followed by `narrowCheck` on `pushedSlot`. Required complete-result
laws are `stage_pushOpAssign_exact` and `stage_pushIncDec_exact`.

The bare compound-append sequence is: evaluated RHS, resolved receiver, capacity
check, `pushPlace` reset/length/slot effects, arithmetic/write at the new slot,
then the actual post-append narrow check. Bump-append omits the RHS, retains the
same capacity/reset/length order, and discards its prefix/postfix expression value
in the statement case. A receiver/RHS failure skips append; capacity failure skips
reset/arithmetic; arithmetic failure follows append effects in the reference
history; narrow failure follows the arithmetic write. Keep complete checkpoints
at each cut and preserve the real reset/length/element journal order.

The installed `withOF` guard is outside that bare step: its range calculation
uses the newly appended element's zero value, and the composed guard may fail
before capacity is checked. Derive and expose the guard/append/narrow sequence
from the associated construction; do not move the ordinary guard into the bare
step or reevaluate operands to run it. `Semantics/Run.pushOpAssign` and
`pushIncDec` return target `exhausted` on capacity, independently of ignoring
annotations. This label is not evidence of annotation refusal. The concrete
original-Source append association, capacity-producing reference transition and
lossless failure bridge are still missing; no new capacity halt is approved by
listing the target's behavior. Neither successful-Request exclusion nor target
output may fill this gap. Required controls cover capacity, receiver/RHS failure,
arithmetic failure and post-append narrow failure, with and without installed guards.

## Recursive syntax, erasure and execution laws still required

Opaque original operands/callees cannot deliver this prerequisite. Expose expressions,
locations, arguments, statements/items, loops (including next-condition guards),
entered calls, try/catch/self and lazy recursive bodies. Retain actual declaration/
constructor lookup and arbitrary modifier/placeholder continuations. Reuse
`Source.AssumptionV2` bodies indexed by originals and programs indexed by actual
lookup; do not import the decoder or duplicate its equations. Exact operation/narrow
constructors and staged transitions remain unspecified, so the interface is not adoptable.

Required signatures below do not assert that `Decoration`, `StageState` or execution
exists. `inject` embeds complete original results/stable states; it cannot turn a
failed pending state into a fictitious Source state.

```lean
Expr.erase (e : Expr E Γ τ) : Source.RExpr E Γ τ
Expr.erase_legacy (e : Source.RExpr E Γ τ) : (Expr.legacy e).erase = e
legacy_exact :
  (execute (Decoration.legacy G.prog) G F n (Expr.legacy e) plan known).run (stable st) =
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

The existing refusal precedent has a specific cleanup boundary: `AM.attempt`
returns ordinary Source halts as values but propagates refusal. Consequently
`AssumptionV2.EntryStep` and `LibraryStep` can propagate refusal before saved-heap
restoration; `AM.frame` can skip `resource.leaveFrame`; modifier restoration can
also be skipped. `AM.sub` separately restores outer locals even on refusal.
These facts forbid an unconditional cleanup rule for all new tags. New operation
refusal rules must either reproduce the applicable boundary with exact equations
or receive explicit semantic review for a difference; no difference is adopted here.

For assertion handling, investigate the invariant route before inventing catch
semantics: derive from actual associated `withOF` self scopes and narrow
`selfFrame || retainFailureData` that a recoverable self-call overflow uses encoded
panic data. The desired conclusion is that an intrinsic annotation assertion
cannot reach that self-catch boundary; it is not an allowed input hypothesis.
If the derivation fails, retain the failure and return a concrete catch model for
review. Target `tryCall` catches intrinsic panic using `selfPanicCode` (default 1),
not automatically 0x11; encoded reverts decode Error, then Panic, then catch-all.
Failure branches restart at the target caller state; `TRes.error` carries no failed
callee state. The reference must retain its own full failed state and relate the
actual cleanup/observation boundary, not manufacture a target error state.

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

## Lossless result, compatibility boundary and resources

The additive raw observation has one field and loses nothing:

```lean
abbrev StageResult E Γ Δ :=
  Except (StageHalt E) (StageOut E Γ Δ) × StageState E []
structure StageObservation E Γ Δ where
  result : StageResult E Γ Δ
observe (r : StageResult E Γ Δ) : StageObservation E Γ Δ := ⟨r⟩
result_observe : (observe r).result = r
observe_injective : observe a = observe b ↔ a = b
projectOriginal : StageResult E Γ Δ → Option (Source.ExecutionObservation.Result E Γ Δ)
project_inject : projectOriginal (inject r) = some r
```

`StageOut.normal` retains staged locals at Δ; return/break/continue retain them at
Γ, exactly as original Out. `StageHalt.source` retains the exact Source halt;
refusal/assertion require distinct reached receipts. Capacity is not automatically
an annotation refusal or a new approved halt. `TimedOut` means exactly the Source
timeout constructor in the raw result. A family timing out at every finite horizon
requires a separate correspondence proof before any external divergence claim.

`OriginalRepresentable staged ordinary` must be a closed structural relation:
returned values have their original typed projections; all effective original
state fields and raw storage/journal data materialize exactly; ordinary halts keep
their payload; no unrepresentable pending original-state effect is discarded.
Synthetic slots remain in the lossless result even when a proved compatibility
projection erases them. Require `project_exact : projectOriginal r = some s ↔
OriginalRepresentable r s` and `pending_unrepresentable`: an out-of-declared-range
pending original cell forces projection to none, including on an ordinary revert.
Projection failure is neither execution refusal nor admission/resource failure.

The local compatibility matcher is precisely
`ProjectedMatches r t := ∃ s, projectOriginal r = some s ∧ Simulation.Final ... s t`.
For a fixed proved projection its equivalence with Final is a local lemma, not a
new parent premise. The existing AnnotationInputProposal.Matches requires an
ordinary projection for every non-exhausted target result. The lossless wrapper
alone does not supply that projection. An additive versioned pending-failure matcher may be designed alongside the
frozen interface under R11 (an additive versioned form may be considered beside the
frozen one, preserving every frozen body and statement, with owner review and the
normal gates; changing the frozen form still requires a question); that permission does not
approve its semantics or supply the universal frozen parent bridge. Its proposed
production-stage/cleanup derivation must retain unprojectable raw states. It must
also establish the actual boundary normalization/projection wherever needed to
discharge the existing matcher. It does not instantiate that matcher by
definition; frozen V2 and the existing ProposedContract remain unchanged separate
obligations. No pending-failure clause or observation equivalence is adopted
before substantive semantic-owner and live-consumer review. Equal error labels alone cannot discharge either route. Target error
results have no failed post-state to invent or compare with a fabricated Source
uint8 value. Targets occur only in correspondence propositions, never reference
execution, annotation selection, projection or receipt construction.

### Additive pending-revert matcher candidate

The first explicit candidate is `PendingFailureV3Matches`, a correspondence
proposition over the complete raw result and target result. It is not an execution
rule, replacement observation, approved export or sufficient parent contract.
Its unprojectable Source-revert extension is exactly the existing `Simulation.Final` revert
payload relation; it introduces no target post-state:

```lean
PendingFailureV3Matches r t :=
  ProjectedMatches r t ∨
    (projectOriginal r = none ∧
      ∃ d h, r.1 = .error (.source (.revert d)) ∧ t = .error h ∧
        (h = THalt.ofData d ∨ (h = .panic ∧ ∃ c, d = Source.panicData c)))
```

Projection failure alone does not establish that a pending arithmetic cell caused
it: the extra clause covers any unprojectable Source revert. The required
`project_exact` law must characterize all structural projection failures.

This displayed signature is a proposal over the preceding unimplemented stage
carriers, not a Lean declaration or proved theorem. Its `none` test classifies
which correspondence clause applies; it cannot be consulted by the evaluator,
resource readiness, admission, annotation association or guard selection.
The entire `r.2`, including unprojectable pending cells, journals, heaps, locals,
receipts and cleanup effects, remains in the raw observation. The relation is
intentionally many-to-one on failed states because `TRes.error` carries no state;
this is not permission to erase that state from execution or intermediate stages.
The second clause compares payloads by the existing predicate, not merely error
labels. In particular it does not invent a narrow integer or normalize storage.

Required local laws are `projected_implies_v3`, equivalence with
`ProjectedMatches` whenever `projectOriginal r = some s`, and inversion of the
new branch to its exact raw Source revert and payload relation. An ordinary
representable revert must continue through the existing projection branch.
Controls must include two distinct failed raw states with the same revert payload,
an out-of-range stored integer, empty revert data, encoded arithmetic panic data,
an ordinary nonpanic payload, a mismatched target payload, panic without a
panic-data witness, divergence and exhaustion. The last four must be rejected
by the added clause. Retain the distinct
raw observations even when both satisfy the same terminal error predicate.

This extension deliberately supplies no new clause for timeout, stuck, escaping
jumps, annotation refusal, annotation assertion, successful completion or capacity
exhaustion. Their existing obligations remain; this is not an input exclusion or
a claim that such outcomes are unreachable. Exhaustion matching remains separate.
Any extension for another constructor must specify its own exact payload and
boundary behavior for substantive review, rather than relabeling it as a revert.

Before adoption, derive terminal matching from actual closed execution and its
independent Source association, not a caller-supplied reached-state certificate.
For nested catches, prove correspondence at every actual catch/cleanup transition;
the terminal error clause cannot justify continuing from arbitrary pending state.
Prove exact production staging and observation, both refinements, readiness and
resource correspondence on the full original domain. Separately discharge frozen
V2 `Matches` and every `ProposedContract` field, including the ordinary projection
at each required non-exhausted boundary. `PendingFailureV3Matches` does not imply
that frozen matcher: its extra clause explicitly lacks an ordinary projection.
No normalization theorem, equivalence of the two routes, parent premise or route
selection follows from this proposal. Semantic-owner and live decoder-consumer
review of this concrete clause and these boundaries is required before adoption.

For every original s, execution e, plan, known flag and horizon n, require
`executeProgram (Decoration.legacy s e) n = inject (e.result n)`, its observation
equality, and `projectOriginal (...) = some (e.result n)`. Enabled-annotation
coverage and observation correspondence remain additional universal theorems.
`initial_stage` must derive initial correspondence for every independently
associated annotation from the existing initial association/frame obligations.
`production_stage`/`production_observation` must produce the whole reached-stage
relation for actual constructions; a caller does not supply that relation.

Keep CoupledRefinement's exact shape: legacy PassCorrect, rich Cert using the same
legacy.envAbs, and `∀ e n, rich.need () trivial e n = legacy.need e n`. Both
`envSound` and `envOnto`, forward `need_ok`, backward `back`, all guards and resource
fields remain conclusions. No Allowed/Ready/Guard definition may test empty pending
state, projectability, annotation success or producer success. State all-input,
all-horizon readiness and both forward/backward exhaustion-prefix witnesses.
The actual translation `need` and reverse resource witness must be constructed
from the closed recursive evaluator and proved to cover both observations; these
signatures do not assume an offset, cofinality or enabled same-horizon equality.
Event prefixes retain actual events separately from legacy silent projections;
consistency requires event monotonicity and non-timeout stability, accounting for
any horizon-dependent receipt fields rather than asserting literal stability.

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
contract and its assertion/catch interpretation, implement the assigned root modules and authorized companions. Run per-file lean-verify,
serial bounded Lean checks, generators, unchanged checkpoint/touched/full gates,
standard-axiom audits and independent finder/skeptic delivery reviews. The full
Request.Succeeds domain, both refinements, independent original Source association,
frame coherence, recorded-thunk correspondence, all parent obligations, exclusions,
axioms and budgets remain unchanged. No completion or adoption follows from this
proposal, erasure alone, or a partial checkpoint.

The checked experimental helper modules are [Values](../Solidity/Correctness/Lowering/Total/OperationOverflowReference/Values.lean), [Locals](../Solidity/Correctness/Lowering/Total/OperationOverflowReference/Locals.lean), [Returns](../Solidity/Correctness/Lowering/Total/OperationOverflowReference/Returns.lean) and [Literals](../Solidity/Correctness/Lowering/Total/OperationOverflowReference/Literals.lean). Their public `Candidate` names and statements are unchanged by this decomposition. They are not approved decoder exports.

The experimental [operation leaf](../Solidity/Correctness/Lowering/Total/OperationOverflowReference/Operations.lean)
retains exact original helper dispatch and proves operand embedding/projection and complete-state
pure lifting, including errors. Its projection is diagnostic only, never staged execution.
The [write receipt carriers](../Solidity/Correctness/Lowering/Total/OperationOverflowReference/Writes.lean)
keep ordinary, selected numeric and reference-copy results separate. Constructor/accessor equations
prove neither that a write happened nor that numeric metadata agrees with its result.

The [explicit integer-value cast leaf](../Solidity/Correctness/Lowering/Total/OperationOverflowReference/ValueConversions.lean)
uses `intWrap` at the explicit target boundary without consulting input projection.
Its unsigned-high-bit signed-cast control does not settle implicit cross-signedness transport.
Literal, reference, fixed-point, enum and other dispatch requirements above remain unchanged.


### Heap-local aggregate element reads (unfrozen)

`Candidate.SData.outer` exposes only the outer array/struct constructor of original
aggregate data; children remain embedded verbatim. `SData.element` and
`HeapView.element` consume already evaluated indices/addresses. Lookup, bounds,
element type and scalar extraction retain Source's order and exact errors, including
the index panic payload. Pending scalar children pass through without projection.
`element_original_run` compares the actual `Source.memElem` execution for every
original context/state/address/index/type, preserving the complete returned state
on success and error. This helper law is not independent annotation association.
Active heap-space dispatch, complete aggregate-write correspondence, recursive copying and the closed
evaluator/observation/fuel/resource laws remain owed; these exports remain unfrozen.


### Heap-local aggregate scalar writes (unfrozen)

`Candidate.SData.setElement` and `HeapView.setElement` replace an already evaluated
scalar at an already evaluated address/index. Array bounds precede supplied-value
type checking; structs retain `setNth` errors. No old scalar extraction is performed.
Failure retains the complete effective heap. Successful preparation retains the
selected aggregate type, which derives the final `HeapView.put` check and exactly
one replacement. The allocation counter, other addresses and heap-local reachability
are preserved; pending replacement values are not projected. Array readback is exact.
`setElement_original_failure` compares actual `Source.memSet` failure and its complete
unchanged state when the selected original object's preparation fails. Its local
lookup/failure hypotheses are not parent admission conditions. Successful original
write correspondence still requires a relation between staged aggregate contents and
original data, not structural equality of their representations. Recursive copy,
active-space dispatch, complete evaluator/observation correspondence and adoption remain owed.


### Local ordinary aggregate representation (unfrozen)

`Candidate.DataRep` and `DataListRep` relate original data to explicit staged
constructors using scalar projection, identical byte/string contents, pointwise
array children and indexed struct fields. Original mappings remain opaque original
data. Embedding and outer exposure derive this relation; scalar extraction retains
exact errors and projected values. `dataListRep_setNth` uses the existing exact-error
`Unchecked.ResultRel` to compare actual original field updates. `dataRep_array_write`
relates the staged array write to explicit original replacement data, including all
unchanged children. It does not assert execution of `Source.memSet` or full heap/state
correspondence on success. This is a local ordinary-data relation, not a parent input
condition, independent annotation association or a relation covering every pending
value. Unprojectable pending scalars remain admitted by the reference carriers;
full Request.Succeeds, both refinements and the separate pending-failure/observation
obligations are unchanged. All exports remain unfrozen pending required delivery reviews.


### Effective heap and original aggregate-write correspondence (unfrozen)

`Candidate.HeapLookupRep` retains exact absence and shared object type indices;
`HeapRep` compares every effective address and the allocation counter through the
ordinary `DataRep` relation. `heapRep_original`, `heapRep_ty`, `heapRep_put` and
`heapRep_alloc` establish local representation compatibility without equating
overlay and original heap syntax. `source_heapPut_run` and `source_alloc_run`
state actual Source execution; `heapRep_heapPut_run` and `heapRep_alloc_run`
compare exact outcomes, related complete heaps, and every nonheap state field.
Their ordinary-representation hypotheses are local helper conditions, not
parent admission conditions or a restriction on pending values.

`HeapStepRep` records exact unit/error outcomes, complete effective heaps and
unchanged nonheap Source state. `setElement_original_run` proves it for the
actual `Source.memSet` on every original state, address, index and value. It has
no successful-producer, projectability or well-typed-state premise. It includes
array bounds/type priority, struct field failures, missing/nonaggregate errors,
and successful replacement. The source lookup law is `source_heapObj_run`.
Allocation and aggregate writes preserve their actual primitive behavior;
these laws introduce no implicit cleanup, rollback, fuel or guard semantics.

These are local original-primitive laws. Arbitrary pending-state correspondence,
active-space dispatch, recursive copying and the closed evaluator, independent
original Source annotation association, recursive provenance, production
observation/staging, frames/thunks, both refinements, complete fuel/resource
laws and substantive owner/consumer adoption reviews remain outstanding.
The interface remains unfrozen; these exports do not deliver the operation-overflow
reference or close the parent goal. Full `Request.Succeeds`, frozen V2 and ProposedContract
remain unchanged and still owed.


### Related incoming heaps and primitive sequencing (unfrozen)

`sourceElementData` is the pure Source-typed data portion of an aggregate write;
`source_memSet_run` proves its normal form against the actual Source computation.
It is not called by the staged runtime. `dataRep_array_setElement`,
`dataRep_struct_setElement` and `dataRep_setElement` retain exact errors and
related successful data. `setElement_related_run` extends the primitive law to
ordinary related incoming heaps. `setElement_then_related_run` composes two
actual writes, short-circuiting the first error and using its reached heap for
the second. A second failure retains that reached state, without implicit rollback.

`dataListRep_nth`, `dataRep_element` and `heapRep_element` compare ordinary
related reads. `element_related_run` connects them to actual `Source.memElem`,
including exact errors and its complete unchanged Source state.
`setElement_then_element_run` proves actual write-then-read composition,
including aliasing, using the reached heap and retaining every nonheap field.
These are closed primitive computations on already evaluated operands; they do
not evaluate operand expressions or establish their ordering in the evaluator.

Ordinary heap and scalar-projection hypotheses remain local compatibility
conditions, not restrictions on `Request.Succeeds` or added parent premises.
The original-input controls discharge them by embedding; in-range wide carriers
are also exercised. The conditional second-error control uses a first-execution
equation only as a local test input, not as a producer oracle or interface premise.
Arbitrary pending-state correspondence, active-space dispatch, recursive copying,
closed evaluator sequencing, capture/catch/cleanup, independent original Source
annotation association, provenance, production observation/staging, frames/thunks,
both refinements, complete fuel/resource laws and substantive adoption reviews
remain owed. Frozen V2 and ProposedContract are unchanged; these exports are
unfrozen local proof support and do not deliver the operation-overflow reference or
close the parent goal.
