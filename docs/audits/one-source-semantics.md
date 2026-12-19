# One source semantics and one type checker

Design for plan step `ss1-one-source-semantics` (finding 6, H10233; held by
H9970 until the compiler is un-parked). It is written **before any proof**. It
changes no Lean code, statement, premise or goal. Counts come from
`git ls-files … | xargs wc -l` at base `bf4a67afa`. They are physical lines,
not proved savings. Read it together with the [direction](direction.md) and
[size reduction](size-reduction.md) audits.

## Verdict

- **Use one language as the compiler's source.** The compiler should take as
  its source the intrinsic `Prog C Γ Δ` (`Syntax/Scoped.lean:515`) that the
  calculus verifies, plus a thin typed surface layer for `break`, `continue`,
  `return`, `for` and `do … while`.
  - That surface layer gets its run in `Solidity/Semantics`. Every pass is
    stated and proved against that one run.
  - The back half already works this way. `Evm.Compiler.compile`
    (`Evm/Compiler.lean`) takes `Prog`, and `WholeProgram.whole_program`
    (`Backend/Passes/WholeProgram/Correct.lean:48`) states its correctness
    against `Prog.run`.
  - Only the front half (loop and return lowering, unchecked rewriting) still
    reasons about `Source.Eval`.
- **Keep one type checker, the elaborator `Syntax/Elab`.** It is the only one
  whose output is the calculus's syntax. Its soundness is intrinsic, so it
  needs only a completeness theorem.
  - `Source/Infer` and the typing core of `Frontend/Static` retire together with
    the `Source.Syn` AST they type.
  - The non-typing analyses of `Frontend/Static` (C3, overrides, units,
    constants) stay, as resolution steps ahead of elaboration.
- **Candidate retirement: about 280k lines.** The candidates are:
  - `Source/**` (60,791 lines);
  - the Source-to-intrinsic halves of `Correctness/Lowering/**` (111,502) and
    `Lowering/**` (109,042).

  Their importers in Backend (102 files) and Yul (72) are migration work. Every
  deletion still needs a removal rebuild, as the direction audit requires.

## What the base actually has

**Correction to the finding's wording.** The Source evaluator does not use
untyped values. `Val D : STy → Type` (`Source/State.lean:30`) and
`RExpr E Γ τ` are indexed by Solidity types, as the calculus's values are. The
real differences are these:

| | Calculus side (`Solidity/Semantics`) | Compiler side (`Solidity/Source`) |
|---|---|---|
| Syntax | `Prog C Γ Δ`, `Stmt`, `Val C Γ p`, `Src C Γ T`: intrinsically typed and scoped (`Syntax/Scoped.lean`) | `Syn : Cat → Type` (`Source/Syntax.lean:161`), indexed by syntactic category only; typing is a separate relation `Source.Typed` / `StmtD` |
| Types | `Solidity.Ty`, `PrimTy`, `RefTy` (`AST.lean`) | `Source.STy` (`Source/Types.lean:11`); only `sourceTy : PrimTy → STy` (defined twice) and `lowerType : STy → Option PrimTy` connect them |
| Run | `Prog.run`, `Stmt.run` over `TStep … → TRes (Out …)` (`Semantics/Run.lean:668,1187`), with fuel and accelerated variants | the mutual block `evalE`/`execS`/`dispatch` (`Source/Eval.lean:694–1414`), fuel-indexed, in `EM := ExceptT Halt (StateM …)` (`Source/Machine.lean:129`) |
| Failure | revert, panic and divergence only | `Halt.stuck (why : String)` (`Source/Value.lean:54`) as well, with 74 `stuck` sites in `Eval.lean` |
| Loops | one `Stmt.loop (a : LoopAnn) (c) (body)` with break/return flags; no `break`/`continue` constructors | `while`, `for`, `doWhile`, `break`, `continue`, `return` natively |

The about 9.4k lines of progress proofs are exactly `Source/Progress/**`
(9,396 lines). They prove that well-typed Source runs do not get `stuck`.
Related families add more:

| Family | Lines |
|---|---:|
| `*Progress.lean` | 2,269 |
| `Failure*` | 4,619 |
| `Horizon*` | 3,351 |
| `Preservation/` | 3,848 |
| `AssumptionV2/` | 11,094 |

All of these exist because the Source run has a `stuck` outcome and fuel
horizons that the intrinsic run does not.

**The theorems that link the two runs are all open goals:**

- `loweringBySimulation` (`Goals/LoweringSim.lean:52`) and its V2/V3 variants;
- `SessionLift` (`Goals/LoweringSession.lean:249`), through
  `G49Final.PassCorrect`;
- `CoupledRefinement` (`Correctness/Lowering/Total/SemanticAdapter.lean:70`).

They are blocked by `intrinsicSessionSemantics` and
`intrinsicStorageAccounting`. The goal this step targets, `lowerLoopsCorrect`
(`Goals/Loops.lean:15`), is still `Unstated`. Its label
`Solidity.Correctness.Lowering.lowerLoops_correct` names no declaration.

**The three type checkers:**

| Checker | Input → output | Lines | Proved |
|---|---|---:|---|
| A. `Syntax/Elab/**` (`elabProgS`, `Syntax/Splice.lean:31`) | `RawStmt` → `Blk C []` / `Prog C Γ Δ` in `ElabM` | 36,925 | sound by construction (intrinsic output); kernel totality of the loop lowering (`Goals/Loops.lean`) |
| B. `Source/Infer*`, `InferV2/` (`Typed.infer`, `StmtD.infer`) | `Syn c` → `Option` of one `Source.Typed` derivation | 1,636 (2,457 with the relations) | sound by construction; no completeness |
| C. `Frontend/Static/**` (`infer`, `inferTys`, `inferS`) | `Syn c` → `List` of all derivations | 6,564 (typing core 2,323) | complete: `hasType_iff` (`InferComplete.lean:1005`), `stmtOK_iff` (`InferStmtComplete.lean:309`) |

- B and C type the same AST into the same relation. A shares no type with
  them, and no theorem relates A to B or C.
- There are two front doors for solc JSON:
  - `Frontend/SolcJson` produces `Syn` for B and C;
  - `Frontend/ExecutableAst/Shared/Translate.lean:638` (`statements`) already
    produces `RawStmt` for A.

`side-projects/lean/mini-solkey`, named in the plan entry as the model to
follow, is not in this checkout. The design below rests only on what the
repository itself shows.

## Design

### Pipeline

```
Solidity text ──Syntax/Grammar──┐
solc JSON ──ExecutableAst───────┴─> RawStmt ──resolve (C3, overrides, units, consts)──>
  ──elaborate (the one checker)──> XProg C Γ Δ        typed surface: Prog + break/continue/return/for/doWhile
  ──lowerLoops──> Prog C Γ Δ      flags, one Stmt.loop  ── the calculus verifies this
  ──uncheck, lowerReturns──> Prog C Γ Δ
  ──Evm.Compiler.compile──> code   WholeProgram.whole_program (existing)
```

Every arrow after elaboration maps intrinsic typed syntax to intrinsic typed
syntax. Every correctness theorem compares two runs defined in
`Solidity/Semantics`. Elaboration has no semantic theorem to prove, because its
output *is* the program the calculus and the compiler give meaning to. It has a
completeness theorem instead (below).

### The typed surface layer `XProg`

- **What it is.** A new inductive `XStmt C Γ Γ'` / `XProg` in a new
  `Solidity/Semantics/Surface/` family. It has one constructor that embeds
  `Stmt`, plus:
  - `while`, `doWhile` and `for`, with a `LoopAnn`;
  - `brk` and `cont`;
  - `ret (vs : Args C Γ rs)`.

  It stays intrinsic (Gate G0) and leaves `Stmt` untouched. A new `Stmt`
  constructor would break every exhaustive match in the calculus and Backend
  and force a full rebuild.
- **Its run.** `XProg.run` reuses `Stmt.run` for embedded statements and adds
  abrupt completions (`normal | brk | cont | ret vs`) over the same
  `State`/`TRes`. Loops use the same `run`/`runF` combinator as `Stmt.loop`.
  There is no `stuck` and no new fuel notion, so no progress family is needed.
- **Fidelity.** This run *defines* what surface `break`/`continue`/`return`
  mean. Its fidelity is checked as the Semantics run's is:
  - by the SolKey TestSuite derivations;
  - by differential execution against solc;
  - by the mutation runs of the [direction audit](direction.md#making-it-smaller).

  It is not checked against a second Lean semantics.
- **Who uses it.** The calculus keeps verifying the lowered `Prog`, as SolKey
  does after its own `LoopLowering` meta-construct
  ([rule map](../lean-key-rule-map.md), `LoopLowering`). So no rule changes.

### Passes, each stated once against one run

1. **`lowerLoops : XProg C Γ Δ → Except String (Prog C Γ Δ)`.** This is the
   flag encoding that today runs on `RawStmt` before typing
   (`Syntax/Elab/Lower.lean:925`).
   - It moves after typing, so the pass and its theorem talk about the same
     syntax.
   - The `LowerM` state (`LoopFlags`, fresh counter) and the refusals
     (out-of-loop jumps, return without slots, jumps in `try`) carry over
     unchanged. A refusal stays a refusal, never a miscompilation.
   - The termination measure of the proved kernel totality transfers. Its
     statements in `Goals/Loops.lean` do not, and must be re-pinned.
2. **`uncheck`** (today `uncheckStmts`, `Lower.lean`, on raw syntax). It becomes
   a typed rewrite of arithmetic nodes under an unchecked scope. Its theorem
   compares checked-free runs.
3. **`lowerReturns`.** Its call site is `lowerReturns [] (← lowerLoops (some [])
   code)` (`Lower.lean:1072`). It becomes the `ret` case of pass 1, or a second
   typed pass with the same statement shape.
4. **`Evm.Compiler.compile`** is unchanged. The front passes compose with
   `WholeProgram.whole_program` by transitivity, because all of them state
   agreement of `Prog.run`/`XProg.run` outcomes.

### Proposed statement of `lowerLoopsCorrect`

This is stated here as text only. The goal module is outside this step's lease
(see the questions below).

```lean
-- in Solidity/Goals/Loops.lean, replacing `Unstated`
def lowerLoopsCorrect : Prop :=
  ∀ {C : Contract} {Γ Δ : Ctx} (X : XProg C Γ Δ) (P : Prog C Γ Δ) (σ : State C Γ),
    lowerLoops X = .ok P →
    XOutcome.agrees (X.run σ) (P.run σ)
```

- `XOutcome.agrees` matches `normal` with `.ok` on the same state, restricted
  to `Γ`'s locals, with the flag slots erased. It matches revert, panic and
  divergence one to one.
- The statement has no fragment, simulation or capacity premise. The direction
  audit asks for exactly this kind of reusable per-pass invariant instead of
  scenario-indexed families. A premise may be added only where `lowerLoops`
  itself refuses.
- If the goal must keep naming the raw production function, the alternative
  replaces `X` with `elabX raw` and quantifies over `raw`. That would need a
  second elaborator into `XProg`, which is the duplication this step removes.
  It is not recommended.

### One type checker

- **Keep A (`Syntax/Elab`).** Its output is intrinsic, so soundness is free.
- **Add completeness**, modelled on C's `hasType_iff`. Let
  `erase : XProg C Γ Δ → List RawStmt` (printers for `Prog` already exist).
  Then prove:

  ```lean
  ∀ X, elabX (erase X) = .ok X'  ∧  erase X' = erase X
  ```

  for programs inside the accepted fragment. This replaces C's completeness
  theorem, which is about a relation nothing downstream consumes once Source
  retires.
- **Retire B** (`Source/Infer*`, `InferV2/`, `ExpressionTyping`, `Typing*`,
  `WellTyped`) and **C's typing core** (`Frontend/Static/Infer*.lean`). Their
  only consumers are `Correctness/Lowering` (84 files call `Typed.infer` and
  related functions), `Examples/Lowering` (66), `Source/Progress` (12) and
  `Lowering/P9` (6), which all retire with the Source run.
- **Keep C's resolution analyses** (`C3`, `Inheritance`, `Overloads`, `Units`,
  `Consts`, `Closure`, `UserOps`). Re-target them from `Syn` to `RawStmt`
  wherever the elaborator does not already resolve the same thing.
- **Keep one solc door.** `Frontend/ExecutableAst` (JSON → `RawStmt`) becomes
  the only path. `Frontend/SolcJson` → `Syn` retires once its tests run through
  `ExecutableAst`.

## What it retires

Each family retires only after three things hold:

1. its replacement theorem is proved;
2. its consumers are migrated;
3. a removal rebuild passes.

The line counts are ceilings, not savings.

| Family | Lines | Replaced by | Blocker |
|---|---:|---|---|
| `Source/Progress/**`, `*Progress.lean`, `Failure*`, `Horizon*`, `Preservation/` | 23,483 | nothing: the intrinsic run has no `stuck` | consumers in `Lowering/P9`, `Theory/Progress`, Yul (2 files) |
| `Source/AssumptionV2/` | 11,094 | nothing | 17 Correctness and 21 Examples importers |
| `Source/Eval`, `Machine`, `Value`, `State`, `Semantics`, `Session`, `Resolved`, `Unique`, `Ctor` and the rest of the Source core | ~10k | `Semantics` run, `XProg.run` | Backend 17 and Yul 3 importers of `Source.Eval`; `Semantics/CtxEquiv/Source`, `Semantics/Nondeterminism/Source*` |
| `Source/Infer*`, `InferV2/`, `ExpressionTyping`, `Typing*`, `WellTyped` | ~4.3k | elaborator completeness | Correctness/Lowering |
| `Source/Agreement/`, `ModelWidthV2*`, `Calldata*`, `Monetary*`/`Funds*`, examples | ~11.9k | per-family review: ABI/calldata facts may move to `Semantics` | Backend users of calldata layout |
| `Correctness/Lowering/Total/**` | 82,371 | per-pass theorems on one run | open goals `loweringBySimulation`, `SessionLift`, `CoupledRefinement` |
| `Correctness/Lowering/Sim/**` | 23,410 | same | same |
| `Correctness/Lowering/Unchecked/**` (Source `EM` laws) | 2,247 | typed `uncheck` theorem | none outside the area |
| `Correctness/Lowering/Checker/**` (contract on raw `lowerLoops`) | 1,049 | the statement above | `Goals/Loops.lean` re-pin |
| `Correctness/Lowering/Loops/**` | 2,425 | `lowerLoopsCorrect` | its target-side flag lemmas (via `G19`) are worth keeping |
| `Lowering/{V07,V08,StorageOps,Readonly,P8,P8b,P9,G16,G17,G19}/**` (Source↔intrinsic agreement through `V07.ContextMap`) | 109,042 | per-pass theorems; whole-program correctness is already `whole_program` | `G19` and `G16` target-side lemmas, `Lowering/P8`/`V07` importers of `Frontend/Static` |
| `Frontend/Static/Infer*.lean` | 2,323 | elaborator completeness | none once Source retires |
| `Frontend/SolcJson/**` → `Syn` | 14,316 (4,440 unreached by the facade, direction audit) | `Frontend/ExecutableAst` | test fixtures |

The new code needed is an estimate, not a measurement:

| New code | Estimate |
|---|---:|
| `XProg` and its run | 1–2k |
| three typed passes and their theorems | 5–10k |
| elaborator completeness | 2–4k |

**What is lost.** `Source/` was meant as an *independent* cross-check of the
semantics ([architecture](architecture.md), "independence is the point").
Retiring it gives that up. In its place come differential execution against
solc and the SolKey TestSuite. This is a judgement for the user (Q-SS1-XCHECK).

## Order of work

Each stage is small enough to commit and check on its own. Stages 1–3 add code
and delete nothing. They do not grow Backend, Yul or Lowering.

1. **State the goal.** State `lowerLoopsCorrect` (above) and the completeness
   goal `elabComplete` in goal modules. This needs the lease asked for in
   Q-SS1-LEASE.
2. **Add `XProg`.** Add `Semantics/Surface/{Syntax,Run}.lean` with
   `XProg.run`, plus controls for `while`, `doWhile`, `for`, `break`,
   `continue` and `return` that are checked with `decide` (never
   `native_decide`).
3. **Elaborate to `XProg`.** Make the elaborator produce `XProg`, then call
   typed `lowerLoops` where it called raw `lowerLoops`.
   - Check by script that the elaborated `Prog` of the existing elaboration
     corpus is unchanged.
   - No semantics changes: the lowered output must be the same term.
4. **Prove the passes.** Prove `lowerLoopsCorrect`, then the `uncheck` and
   `lowerReturns` theorems. Compose them with `whole_program` into one front-
   to-back endpoint that states its refusals.
5. **Prove completeness.** Prove elaborator completeness against `erase`.
6. **Retire.** Retire one family at a time, in the table order, each with a
   removal rebuild and the mutation re-run. Re-point or close each open goal
   whose statement mentions Source, as the user decides (Q-SS1-GOALS).
7. **Merge the solc doors.** Move solc JSON tests to `ExecutableAst`, then
   retire `Frontend/SolcJson`.

**Speed warning** (contributing, design and speed):

- Stage 2 adds an inductive with a run over the existing `State`. Defining it
  in a new module keeps `Semantics/Run.lean` and its dependents from
  rebuilding.
- Stage 3 touches `Syntax/Elab/Lower.lean` and so rebuilds the elaborator's
  dependents: about 120 direct importers (Correctness/Elab, Examples/ElabTotal and
  others).
- No `maxHeartbeats` increase is expected.

## Choices taken

- assumed: the lowering moves after typing (`XProg → Prog`) because a raw-syntax
  pass has no meaning except `Source.Eval` or a second elaborator, and moving
  it puts every pass on one run, as CompCert does.
- assumed: `XProg` is a separate surface type rather than new `Stmt`
  constructors because `Stmt` is matched exhaustively across the calculus and
  Backend, and SolKey also verifies the lowered program.
- assumed: the elaborator (A) is the one checker because it alone emits the
  calculus's syntax; C contributes its completeness pattern and its resolution
  passes, not its typing core.
- assumed: this note carries the design only, because the lease covers this
  file alone; no goal is stated in Lean yet.
