# Operation overflow reference: contract under review

H8208/H8221 prerequisite for `Solidity.Goals.lowerLoopsCorrect`: **unimplemented,
unproved and unfrozen**. Proposed names belong to
`Solidity.Correctness.Lowering.Total.OperationOverflowReference`; none is an
approved decoder export. The earlier single-site/native-Source-width candidate
is insufficient and must not be adopted. Recursive coverage is required.

## Fixed semantics and separate annotation inputs

Read `LoopExhaustionReference` and the existing Source execution/assumption
interfaces without changing them. The preserved decoder `Decode/FullDomain/Overflow.lean`
at `b12de8f90beded517e86787ed55be252ae98952e` agrees with the assigned base
`36c6a8a8e133bbf33b3f9ac73e48fc3f630c4c79`. In that same decoder path at
`3cdffda9291a3d2dbd734e223fd625251f7b6942`, `UncheckedControl` equations
distinguish actual unchecked rewriting from an ambient unchecked reader flag.
Its `Scopes.Context` separates lexical uncheckedness, incoming mode, installed
ordinary policy, the raw unchecked path and panic-data policy. Keep these separate.

The reference must evaluate original operands once, preserving their effects and
order, then operate on the returned values. It cannot evaluate an equivalent
Boolean Source expression that rereads those operands. Nor may it inspect target
execution, accept producer success, or obtain semantic agreement from a callback.

There are two different check stages, fixed by production definitions:

| Stage | Domain and inputs | Continuation position |
| --- | --- | --- |
| Ordinary operation | Native 256-bit signed/unsigned operands, operator spelling, lexical rewriting and explicitly installed ordinary policy; `Checked.rangeU/rangeI/negRange/bumpRange` determine guard coverage. | Guarded operation boundary; no narrow writeback claim follows from a state-preserving value leaf. |
| Narrow result | Successful native-width result, original declared width, independently selected ambient narrow mode, `selfFrame || retainFailureData`, and actual capture/write placement. | `narrowCapture` declares a wide temporary then checks it before the enclosing statement; `narrowPost` and compound/increment paths check after writeback. |

`Syntax/Checked.lean` guards native add/sub/mul, signed div/neg and bump; ordinary
power has no such guard. `Syntax/Elab/Values.lean`'s `checkedNarrow?` includes
narrow power as well as add/sub/mul and signed div/neg. Zero division remains its
own arithmetic failure. Signed narrow MIN/-1 and native MIN/-1 are different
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

structure OrdinaryInput (D : Source.Layout) where
  declared : Source.IntTy
  operands : Operation D (.int declared)
  lexicalChecked : Bool
  installed : Option OFMode
  panicData : Bool

inductive Placement where
  | afterCapture
  | afterWrite

structure NarrowInput (D : Source.Layout) where
  declared : Source.IntTy
  value : Source.Val D (.int (nativeTy declared))
  ambient : Option OFMode
  panicData : Bool
  placement : Placement
```

`Operation.source` delegates to existing `binVal`, `unaryVal`, `incDecVal` and
`shiftVal`; it is the unchanged Source leaf, not the staged narrow evaluator.
For an ordinary integer stage, widening its evaluated operands to `nativeTy`
must be a deterministic, proved value-preserving construction, not a supplied
native result or an agreement premise. The ordinary range and arithmetic use
native bounds. Narrow validation uses `NarrowInput.declared` only after successful
native arithmetic. The transition must produce `NarrowInput.value` from that
actual result and placement; constructing a record is not reachability.
`OrdinaryInput.lexicalChecked` alone is not operator/installation provenance. Failure in native arithmetic skips capture/write and narrow
validation; operand/conversion errors skip all later stages.

These integer stage records do not restrict the original Source language or the
Request domain. The full recursive interface must retain every original construct
and its behavior, including operations to which neither check applies. Annotation
selection, operator spelling, widths and policies must be independently associated
with original syntax; erasure alone does not establish that association.

## State representation: unresolved project choice

`Except … value × Source.EMState` alone cannot represent every intermediate
state: an original Source `uint8` cannot hold transient `256`. The schematic
`uint8(255) + uint8(1)` pattern illustrates a native success followed by narrow
failure, but concrete Request admissibility and capture/write placement still
require proof. Do not fabricate a narrow value or discard a pending write.

**Candidate A: typed pending capture/write overlay.** Retain the complete original
Source state plus an explicitly separate pending stage. A pending write must
retain a typed resolved destination `Source.Loc E.layout Γ (.int declared)`, its
old value, the native value, stage policy and actual origin. A capture must retain
its actual context extension/fresh-slot identity and native value. Both retain
pre-operand, per-operand, post-conversion, arithmetic and post-stage snapshots;
all global fields and alias-relevant information remain represented. Pending
states are not ordinary Source states, and a narrow failure returns the pending
state rather than silently restoring the original one.

Required relation `RepresentsStage` must specify how each pending read, destination,
alias and generated capture denotes the actual stage state. Its exact inductive
clauses and transition functions are **not yet supplied**. No evaluator or parent
theorem may take an arbitrary `RepresentsStage` proof, no-intervening-observation
assumption, convenient producer-origin premise or opaque write callback as a new
admission condition. Prove the relation and observation span from actual associated
syntax and execution, for every applicable construction. Successful narrowing may
construct the original typed value only from the proved bound and commit through
the original write operation; relating that commit timing to the represented
post-write state is a required theorem, not an identification by definition.

**Candidate B: widened intrinsic environment/context.** Execute wide writes and
captures in a derived intrinsic environment retaining original widths as metadata.
Supply complete location, storage, heap, alias and local-frame correspondence.
Only stable in-range states project to original Source; failed/intermediate states
retain the full widened state. Define the environment transformation and its
execution relation before adoption. It is not selected by analogy to target code.

Neither representation is selected or certified sufficient. Both must cover
narrow destinations/aliases, temporaries, compound and pre/post increments,
nested operations, loops and calls. Source identity, frame coherence and recorded
thunk correspondence remain the decoder's existing obligations, not new premises.

## Recursive syntax, erasure and execution laws still required

A one-exposed-site wrapper with opaque original operands/callees cannot deliver
this prerequisite. The recursive syntax must expose expressions, locations,
arguments, statement/item bodies, loops (including the next condition guard),
entered calls, try/catch/self bodies and lazy recursive call bodies. Retain actual
Source declaration/constructor lookup and arbitrary modifier/placeholder
continuations. Reuse the `Source.AssumptionV2` pattern of a decorated body indexed
by its original body, and a program indexed by actual body/constructor lookup.
Do not import the decoder merely to reexport its equations and create a dependency
cycle. Exact operation/narrow constructors and the chosen staged-state family
remain to be specified before this is a precise, adoptable interface.

The following signatures are required obligations. `Decoration`/`StageState` and
the recursive evaluator are deliberately not asserted to exist yet. `inject`
embeds the complete original result and stable state; it cannot erase a failed
pending state into a fictitious Source state.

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

After substantive semantic and live-consumer review and resolution of the model
choices, implement the two assigned Lean modules. Run per-file lean-verify,
serial bounded Lean checks, generators, unchanged checkpoint/touched/full gates,
standard-axiom audits and independent finder/skeptic delivery reviews. The full
Request.Succeeds domain, both refinements, independent original Source association,
frame coherence, recorded-thunk correspondence, all parent obligations, exclusions,
axioms and budgets remain unchanged. No completion or adoption follows from this
proposal, erasure alone, or a partial checkpoint.
