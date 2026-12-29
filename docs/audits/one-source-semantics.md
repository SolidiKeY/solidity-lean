# One source semantics and one type checker

Design for giving the compiler one source semantics and one type checker
(finding 6; held by a user decision until the compiler is un-parked). It is
written **before any proof**. It changes no Lean code, statement, premise or
goal. A checked prototype of its first stage is in the lane branch's history
(commit `9b8865a8`); it was left out of this change because the step's scope is
this file only. Counts come from `git ls-files … | xargs wc -l` at base
`bf4a67afa`. They are physical lines, not proved savings. Read it together with
the [direction](direction.md) and [size reduction](size-reduction.md) audits.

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
- **Candidate retirement: at most about 280k lines.** The ceiling counts whole
  directories:
  - `Source/**` (60,791 lines);
  - `Correctness/Lowering/**` (111,502) and `Lowering/**` (109,042).

  Target-side lemmas inside them are kept: the arithmetic guards (the
  `Lowering/` folder with `PanicGuard.lean`), the loop, conditional and
  return-flag lemmas (the folder with `AssignmentReturnFlag.lean`) and
  `Correctness/Lowering/Loops`. So the real figure is lower.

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
| Run | `Prog.run`, `Stmt.run` over `TStep … → TRes (Out …)` (`Semantics/Run.lean:668,1183,1187`), with fuel and accelerated variants | the mutual block `evalE`/`execS`/`dispatch` (`Source/Eval.lean:694–1414`), fuel-indexed, in `EM := ExceptT Halt (StateM …)` (`Source/Machine.lean:129`) |
| Failure | `THalt` (`Semantics/Run.lean:57`): `revert`, `revertWith d`, `panic`, `diverge`, `exhausted`; no `stuck` | `Halt` (`Source/Value.lean:54`): `revert`, `timeout` and `stuck (why : String)`, with 74 `stuck` sites in `Eval.lean` |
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

**The statements meant to link the two runs are not proved:**

- `loweringBySimulation` (`Goals/LoweringSim.lean:52`) and its V2 to V6 variants are open
  goals;
- `SessionLift` (`Goals/LoweringSession.lean`), stated through
  `G49Final.PassCorrect`, is a proposition that `loweringBySimulation` requires;
- the draft `CoupledRefinement` (`Correctness/Lowering/Total/SemanticAdapter.lean:70`).

The two goals `loweringBySimulation` depends on, `intrinsicSessionSemantics` and
`intrinsicStorageAccounting`, are proved. The goal this step targets,
`lowerLoopsCorrect` (`Goals/Loops.lean:15`), is still `Unstated`. Its label
`Solidity.Correctness.Lowering.lowerLoops_correct` names no declaration.

**The three type checkers:**

| Checker | Input → output | Lines | Proved |
|---|---|---:|---|
| A. `Syntax/Elab/**` (`elabProgS`, `Syntax/Splice.lean:31`) | `RawStmt` → `Except String (Blk C [])`, where `Blk C Γ := Σ Γ', Prog C Γ Γ'` (`Elab/Context.lean:2253`) | 36,925 | sound by construction (intrinsic output); kernel totality of the loop lowering (`Goals/Loops.lean`) |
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
  ──lowerLoops──> Stmt C Γ Γ      flags, one Stmt.loop  ── the calculus verifies this
  ──uncheck, lowerReturns──> Prog C Γ Δ
  ──Evm.Compiler.compile──> code   WholeProgram.whole_program (existing)
```

Every arrow after elaboration maps intrinsic typed syntax to intrinsic typed
syntax. Every correctness theorem compares two runs defined in
`Solidity/Semantics`. Elaboration has no semantic theorem to prove, because its
output *is* the program the calculus and the compiler give meaning to. It has a
completeness theorem instead (below).

### The typed surface layer `XProg`

Proposed home: a new `Solidity/Semantics/Surface/` family, with modules
`Solidity.Semantics.Surface.Syntax`, `.Run` and `.Lower`. The prototype at
commit `9b8865a8` checked all three, with no errors and no `sorry`; the
description below follows it.

- **Syntax** (`Surface.Syntax`). `XStmt C Γ Γ'` / `XProg` has these
  constructors:
  - `stmt`, which embeds an intrinsic `Stmt`;
  - `ite` and `block`, whose bodies may jump;
  - `loop a pre c body upd`, which is `for` (`while` when `upd` is empty);
  - `doWhile a body pre c`;
  - `brk`, `cont` and a bare `ret`.

  Three choices shape it:
  - **Condition prefix.** The loop condition is `pre : Prog C Γ Γc` followed by
    `c : Val C Γc .bool`. The raw pass also rewrites loops whose condition has
    effects, and `Stmt.loop` takes a pure `Val`.
  - **Bare `ret`.** `return e` assigns the named return locals first, as
    `lowerReturns` does, so no value travels with the jump and no
    return-slot index is needed.
  - **Surface annotations.** These are `LoopAnn C Γ`. Rebuilding them with the
    break flag (`Val.breakExit`) is left to the calculus side. The lowering only
    weakens them past the flags, and annotations do not change the run.

  `Stmt` is untouched. A new `Stmt` constructor would break every exhaustive
  match in the calculus and Backend and force a full rebuild. Nested intrinsic
  programs (call bodies, `try` branches) stay intrinsic, so no jump crosses
  them. The elaborator already refuses a jump inside `try` in a loop.
- **Run** (`Surface.Run`). `XStmt.run` reuses `Stmt.run` for embedded
  statements.
  - A jump is an abrupt completion, `XOut.jump j o`, whose state has the
    statement's own locals popped.
  - Loops run on `TLoop.run`, the combinator `Stmt.loop` uses, with the state
    paired with a stop flag (`go | done | ret`).
  - There is no `stuck` and no fuel, so no progress family is needed.
  - `XProg.runTop` runs a body as a whole: its locals are popped, and a
    `return` ends it early.
  - First lemmas: `Prog.surface_run` (an embedded intrinsic sequence runs as
    `Prog.run`) and `Prog.surface_runTop` (it runs as its block). The
    prototype proved both from the standard axioms only.
- **Fidelity.** This run *defines* what surface `break`, `continue` and
  `return` mean. Its fidelity is checked as the Semantics run's is:
  - by the SolKey TestSuite derivations;
  - by differential execution against solc;
  - by the mutation runs of the [direction audit](direction.md#making-it-smaller).

  It is not checked against a second Lean semantics.
- **Who uses it.** The calculus keeps verifying the lowered `Prog`, as SolKey
  does after its own `LoopLowering` meta-construct
  ([rule map](../lean-key-rule-map.md), `LoopLowering`). So no rule changes.

### Passes, each stated once against one run

1. **`XProg.lowerLoops : XProg C Γ Δ → Except String (Stmt C Γ Γ)`**
   (`Surface.Lower`). It is the typed form of the flag
   encoding that today runs on `RawStmt` before typing
   (`Syntax/Elab/Lower.lean:925`).
   - **Output.** One block that declares a `return` flag.
   - **Loops.** Each loop becomes a block that declares `break`, `continue`
     and `go` flags around a single `Stmt.loop` on `go`. One turn does this:
     1. run `pre`, then set `go := c`;
     2. if `go`, run the body;
     3. reset `continue`;
     4. run the update unless `break` or `return` is set;
     5. set `go := ¬break ∧ ¬return`.

     `do … while` runs the body first.
   - **Guards.** After a statement that may set a flag, the rest of its
     sequence is guarded by "no flag set".
   - **Typing.** The source is lowered through a thinning into the target
     context (`Stmt.wk`, `Prog.wk`), so nothing is renamed or re-elaborated.
     The pass is total and structural.
   - **Refusals.** It refuses exactly a `break` or `continue` outside every
     loop.
   - **Raw production pass.** The raw pass stays in production until the
     elaborator emits `XProg`. Its call sites are `Elab/Arms.lean:829, 1522,
     1926` and `Lower.lean:1072` (modifiers), and the proofs about it are in
     `Elab/Measure*` and the kernel-totality contract of `Goals/Loops.lean`.
     They move with it, and their termination measure transfers.
2. **`uncheck`** (today `uncheckStmts`, `Lower.lean`, on raw syntax). It becomes
   a typed rewrite of arithmetic nodes under an unchecked scope. Its theorem
   compares checked-free runs.
3. **`lowerReturns`.** Its call site is `lowerReturns [] (← lowerLoops (some [])
   code)` (`Lower.lean:1072`). Its jump half is now the `ret` flag of pass 1.
   What is left is the assignment of returned values to the named return
   locals, done during elaboration.
4. **`Evm.Compiler.compile`** is unchanged. The front passes compose with
   `WholeProgram.whole_program` by transitivity, because all of them state
   agreement of `Prog.run`/`XProg.run` outcomes.

### The statement of `lowerLoopsCorrect`

The proposed statement, `Solidity.LowerLoopsCorrect` (`Surface.Lower`), is:

```lean
def LowerLoopsCorrect : Prop :=
  ∀ (C : Contract) (Γ Δ : Ctx) (X : XProg C Γ Δ) (s : Stmt C Γ Γ) (σ : State C Γ),
    X.lowerLoops = .ok s → s.run σ = X.runTop σ
```

- Both sides have type `TRes (Out C σ.H Γ)`. All flags are scoped inside
  blocks, so the statement is plain equality, and no projection or erasure has
  to be invented.
- Every `THalt` (`revert`, `revertWith`, `panic`, `diverge`, `exhausted`) is
  compared by the same equality.
- The statement has no fragment, simulation or capacity premise. The direction
  audit asks for exactly this kind of reusable per-pass invariant instead of
  scenario-indexed families. The only premise is the pass's own success.
- **Executed checks** (scratch `#eval` on the prototype, not committed). Source and lowered runs
  agreed on six programs:
  - `while (true)` with `break`;
  - `for` with `continue` and `return`;
  - `do … while` with `continue`;
  - a `break` in a nested loop;
  - `do … while` ending in a `revert`, and one ending in a `panic`.

  A stray `break` was refused. This is evidence, not a proof.
- **Annotations.** The weakened surface invariant says nothing about the
  flags. The lowered loop head is reached again after `break`, `return` or a
  false condition, and there the source invariant need not hold. The calculus
  may therefore fail to verify correct programs until the lowering rebuilds
  the invariant (for example `go → inv`). That is incompleteness, not
  unsoundness, and it does not touch `LowerLoopsCorrect`.
- **Not yet the goal.** `Solidity.Goals.lowerLoopsCorrect` is still `Unstated`.
  Its statement digest is pinned in `Goals/Pins/Stable.lean` by a user decision,
  and a changed statement is a hard `digest mismatch`. Pointing the goal at
  `LowerLoopsCorrect` therefore needs a new pin decision (Q-SS1-PIN). The change
  is one line, `def lowerLoopsCorrect : Prop := LowerLoopsCorrect`.
- **Rejected alternative.** The goal could keep naming the raw production
  function, replacing `X` with `elabX raw` and quantifying over `raw`. That
  would need a second elaborator into `XProg`, which is the duplication this
  step removes.

### Proposal: re-point `lowerLoopsCorrect` (Q-SS1-PIN)

This is a proposal only. Changing a pinned statement needs a
`Goal-Change: H<n>` trailer that cites a user decision, as the user's pin
decision requires. No such decision exists, so this lane edits neither
`Solidity/Goals/**` nor the pin list.

- **Old.** `Solidity.Goals.lowerLoopsCorrect : Prop := Unstated`
  (`Goals/Loops.lean:15`), labelled
  `@[goal Solidity.Correctness.Lowering.lowerLoops_correct …]`. Its planned shape
  (set by the user's pin decision, `Correctness/Lowering/Loops/Statement.lean`) is
  Source-based: a relational `LowersTo` spec of the raw `lowerLoops`, composed
  with `Loops.LoopFamilyCorrect`. Its drafts are:
  - `Total.LowerLoopsCorrectContract b i decode`
    (`Correctness/Lowering/Total/Contract.lean:222`), over a raw-to-Source
    decoder, a semantic boundary and an interpretation;
  - its V3 draft (`Total/SemanticAdapter.lean:146`), which adds a Source
    specification and a state relation;
  - the name interface `Total/Relation.lean`.
- **New.** `def lowerLoopsCorrect : Prop := Solidity.LowerLoopsCorrect`. The
  label becomes `Solidity.XProg.lowerLoops_correct`, the theorem to prove next
  to the `Surface.Lower` module. `Goals/Loops.lean` gains the import
  `Solidity.Semantics.Surface.Lower`. The goal keeps its name, so no consumer
  is renamed.
- **Why.** The planned shape needs exactly what this design retires: the
  Source run, a decoder into it, a semantic boundary and a simulation. The new
  statement is one equality of two runs in `Solidity/Semantics`, and its only
  premise is the pass's success.
- **Pin row that changes.** `Goals/Pins/Stable.lean:16`,
  `#goal_pin Solidity.Goals.lowerLoopsCorrect … gp_bytes …`. Its digest is
  recomputed with `#goal_pin_digest Solidity.Goals.lowerLoopsCorrect gp_fuel 48`,
  and its decision id becomes the new H-number.
- **Lean consumers that move with it.** These keep their text, but their
  content changes:
  - `Goals/Loops.lean:17–18`: `loweringStudyTarget`, whose `"pa-lowering"`
    label reuses the statement;
  - `Goals/Finish.lean:18,21`: a conjunct of `projectFinished`;
  - `Finish/Assembly.lean:11`: the hypothesis `hLoops` of
    `project_finished_of_open`.
- **What stops serving the goal.** These are kept until the retirement stage
  and are not deleted by the re-point:
  - `Correctness/Lowering/Total/**` (the contract, its V2/V3 adapters, the
    relation and boundary modules);
  - `Correctness/Lowering/Loops/Statement.lean`.

  About 30 docstrings cite the goal and go stale. They are under
  `Correctness/Lowering/Total/`, `Examples/Source/DispatchTraversal*`,
  `docs/operation-overflow-reference.md` and
  `docs/audits/semantic-fidelity.md`, and are updated when those families
  retire.
- **What it leaves open.** Until the elaborator emits `XProg` (proposed
  follow-up steps below), production elaboration still calls the raw
  `lowerLoops`. A proof of the re-pointed goal would then certify the typed
  pass, not the running elaborator. Two alternatives:
  - re-point only after the elaborator switch, when the elaborator emits `XProg`
    and calls `XProg.lowerLoops`;
  - add a second conjunct now: the elaborated `Prog` of the raw pipeline equals
    `XProg.lowerLoops` of the elaborated `XProg`.

  The first is recommended. The kernel-totality contract in `Goals/Loops.lean`
  is about the raw pass and is unaffected either way.

### Proof plan for `LowerLoopsCorrect`

The proof is design only here; no part of it is written.

1. **Invariant.** Relate a source state `σ : State C Γ` to a target state over
   the thinned context `Γt` (`Thin Γ Γt`) when:
   - the target restricted along the thinning is `σ`;
   - the flags agree with the source completion: all clear on `normal`,
     `return` set on `jump .ret`, and `break`/`continue` set on `jump .brk` /
     `jump .cont` of the innermost loop.

   Restriction uses `TEnv.thin`/`put` (`Semantics/RunWk.lean`). The existing
   weakening lemma `Prog.wk` with `TWkRel` gives that a weakened intrinsic
   statement runs as the original on related states.
2. **Statements, by mutual induction on `XStmt`/`XProg`.**
   - `stmt` is the weakening lemma.
   - `brk`, `cont` and `ret` are one `assignLocal`.
   - `ite` and `block` follow from the branch hypotheses.
   - A sequence after a possible jump uses the guard: when a flag is set, the
     guarded rest is skipped, and the source `XRun.seq` skips it too.
3. **Loops.** Use `TLoop.run_induct` on both sides with one iteration map. A
   source turn from `(o, .go)` corresponds to one target turn from a state
   where `go` is set and the flags are clear, and a source `.done`/`.ret`
   corresponds to `go` cleared. Equal outcomes after a finite number of turns
   follow from `TLoop.run_of_iterN`. Divergence follows because `iterN` steps
   match one to one.
4. **Top level.** Pop the `return` flag's block and compare with
   `XProg.runTop`. A stray jump cannot occur, because the lowering refused it.

**Likely helper lemmas:**

- `TEnv.drop` commutes with thinning;
- `Val.evalT` of a weakened value is the value
  (`Semantics/RunWk.lean` has the `Stmt`/`Prog` forms);
- the flag reads `vnot`/`vand` never halt.

**Estimate:** 1.5–3k lines, under the per-merge cap if it is split by
constructor family.

### One type checker

- **Keep A (`Syntax/Elab`).** Its output is intrinsic, so soundness is free.
- **Add completeness**, modelled on C's `hasType_iff`. Let
  `erase : XProg C Γ Δ → List RawStmt` (printers for `Prog` already exist).
  Then prove:

  ```lean
  ∀ {Δ} (X : XProg C [] Δ), Accepted X →
    ∃ Δ' (X' : XProg C [] Δ'), elabX (erase X) = .ok ⟨Δ', X'⟩ ∧ erase X' = erase X
  ```

  `Accepted` names the fragment the elaborator admits, and has to be defined as
  part of this goal. This replaces C's completeness
  theorem, which is about a relation nothing downstream consumes once Source
  retires.
- **Retire B** (`Source/Infer*`, `InferV2/`, `ExpressionTyping`, `Typing*`,
  `WellTyped`) and **C's typing core** (`Frontend/Static/Infer*.lean`). Their
  only consumers are `Correctness/Lowering` (84 files call `Typed.infer`, `StmtD.infer` or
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
| `Correctness/Lowering/Loops/**` | 2,425 | `lowerLoopsCorrect` | its target-side flag lemmas (from the `Lowering/` folder with `AssignmentReturnFlag.lean`) are worth keeping |
| `Lowering/**`, all ten subfolders: `V07`, `V08`, `StorageOps`, `Readonly`, `P8`, `P8b`, `P9` and the ones with `PanicGuard.lean` (arithmetic), `OperandStore.lean` (conditionals, index capture) and `AssignmentReturnFlag.lean` (loops, return flags) (Source↔intrinsic agreement through `V07.ContextMap`) | 109,042 | per-pass theorems; whole-program correctness is already `whole_program` | target-side lemmas for arithmetic guards and for loops and return flags, `Lowering/P8`/`V07` importers of `Frontend/Static` |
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

## Proposed follow-up steps

These are proposals; none is opened. Each step lands in merges of at most 500
net Lean lines (`scripts/lean-budget/allow.json`, `cap`, set by the user). The
prototype of the surface layer stays on this lane's branch at commit `9b8865a8`.

**Prerequisites for every step:**
- **Q-SS1-SURFACE:** adopting `XProg` as the compiler source.
- **Un-parking (parked by the user).** `lowerLoopsCorrect` is in
  `closure.parked_goals`, so a `Lean-Goal:` trailer naming it is refused. Growth
  of the budgeted area `Solidity/Semantics` therefore needs that goal un-parked
  first, or a goal of its own.
- Steps that retire code also need Q-SS1-GOALS and Q-SS1-XCHECK.

| Step | Write scope | Lands | Goal | Retires | Size, merges |
|---|---|---|---|---|---|
| Surface layer | `Solidity/Semantics/Surface/**`, its module-map fragment, generated roots | `Surface.Syntax`, `.Run`, `.Lower`, a `*Checks*` module (the prototype at `9b8865a8`); `LowerLoopsCorrect` stated | advances `lowerLoopsCorrect` (`LowerLoopsCorrect` is its proposed statement); proves `Prog.surface_run`, `Prog.surface_runTop` | nothing | 497 lines, 1 merge |
| Fuel-bounded surface run | `Solidity/Semantics/Surface/**` | a `runF` twin of `XStmt.run` with its approximation lemma (as `Prog.runF_approx`); fixed-input kernel checks of `break`, `continue`, `return` and halts, by `decide` | none | nothing | ~250–400 lines, 1 merge |
| Loop lowering proof | `Solidity/Semantics/Surface/LowerCorrect/**` | the proof plan above | proves `Solidity.LowerLoopsCorrect` | nothing yet | 1.5–3k lines in 4–6 merges: (a) drop/thin/`evalT` weakening helpers, (b) `stmt`, jumps, `ite`, `block`, guarded sequences, (c) `for`, (d) `do … while`, (e) the top level |
| Goal re-point | `Solidity/Goals/Loops.lean`, `Solidity/Goals/Pins/Stable.lean` | the one-line re-point and its recomputed pin | closes `Solidity.Goals.lowerLoopsCorrect` once the loop lowering proof and the elaborator switch hold | nothing | ~10 lines; needs a `Goal-Change: H<n>` decision (Q-SS1-PIN) |
| Elaborator switch to `XProg` | `Solidity/Syntax/Elab/**` | the elaborator emits `XProg` and calls `XProg.lowerLoops`; a script compares the elaborated `Prog` of the existing corpus before and after, and lists every difference | makes the pass that the loop lowering proof covers the production pass | the raw loop lowering in `Syntax/Elab/Lower.lean` (2,829 lines in all), its `Elab/Measure*` proofs, and the kernel-totality contract (re-pinned) | net negative expected; 2–4 merges; rebuilds about 120 direct importers |
| Typed `uncheck` | `Solidity/Semantics/Surface/**`, `Solidity/Syntax/Elab/**` | the typed `uncheck` pass and its theorem; the value half of `lowerReturns` stays in elaboration | a new goal of its own | `Correctness/Lowering/Unchecked/**` (2,247 lines) once the theorem holds | ~600–1,000 lines, 2 merges |
| Elaborator completeness | a new goal module, `Solidity/Syntax/Elab/Complete/**` | `erase`, `Accepted`, and elaborator completeness | a new goal `elabComplete` (in its own goal module) | `Frontend/Static/Infer*.lean` (2,323 lines); B's typing core (~4.3k lines) once Source retires | 2–4k lines, 5–8 merges |
| Lowering retirement | `Solidity/Lowering/**`, `Solidity/Correctness/Lowering/**` | removal rebuilds, one family per merge, in the retirement table's order; the mutation re-run after each | re-points or closes `loweringBySimulation` V1–V3, `SessionLift` and `CoupledRefinement`, as Q-SS1-GOALS decides | up to 220,544 lines (`Lowering/**` 109,042 and `Correctness/Lowering/**` 111,502), keeping the target-side arithmetic-guard and loop-flag lemmas the loop lowering proof uses | negative; one family per merge |
| Source retirement | `Solidity/Source/**`, the importers in Backend (102 files) and Yul (72) | migration of each importer to the `Semantics` run, then removal | none | up to 60,791 lines | negative; many merges; Backend and Yul are frozen areas, so a migration that adds lines there needs its own budget step |
| Single solc door | `Solidity/Frontend/SolcJson/**`, `Solidity/Frontend/ExecutableAst/**`, their tests | solc JSON tests moved to `ExecutableAst`, then `SolcJson` → `Syn` removed | none | `Frontend/SolcJson/**` (14,316 lines) | negative |

**Order and parallelism:**
- Surface layer → fuel-bounded surface run → loop lowering proof is one chain.
- The elaborator switch can run beside the loop lowering proof once the surface
  layer lands.
- The goal re-point waits for the loop lowering proof and the elaborator switch.
- Typed `uncheck` and elaborator completeness are independent of the loop
  lowering proof.
- The lowering retirement waits for the goal re-point and Q-SS1-GOALS.
- The Source retirement waits for the lowering retirement and Q-SS1-XCHECK.
- The single solc door can run any time after elaborator completeness.
- Every addition step adds code and deletes nothing. No step grows Backend,
  Yul or Lowering.

**Speed warning** (contributing, design and speed):
- The surface layer adds an inductive with a run over the existing `State`.
  Defining it in a new module keeps `Semantics/Run.lean` and its dependents from
  rebuilding.
- The elaborator switch touches `Syntax/Elab/Lower.lean` and so rebuilds the
  elaborator's dependents: about 120 direct importers (Correctness/Elab,
  Examples/ElabTotal and others).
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
- assumed: `Goals/Loops.lean` stays unchanged, because its pinned digest (a user
  decision) makes any statement change a hard error and the coordinator said not
  to reset a goal. The statement is proposed for the `Surface.Lower` module
  instead.

## Open questions for the user

- **Q-SS1-PIN** (with the user). May `Solidity.Goals.lowerLoopsCorrect`
  become `Solidity.LowerLoopsCorrect`, with its pin recomputed? The coordinator
  refused it in this lane under the user's pin decision; the proposal above is
  what a `Goal-Change: H<n>` commit would do.
- **Q-SS1-SURFACE** (with the user). Open the surface layer step (see the proposed
  follow-up steps), with write scope `Solidity/Semantics/Surface/**`, to land
  the `XProg` prototype (commit `9b8865a8`), and the steps after it?
- **Q-SS1-PIN and Q-SS1-SURFACE** were answered "not in this lane, not now"
  by the coordinator; the user had not decided them.
- **Q-SS1-GOALS** and **Q-SS1-XCHECK** are in the user's queue. Their options
  follow.

### Q-SS1-GOALS: the open goals stated over Source

The goals in question:
- `loweringBySimulation` (`Goals/LoweringSim.lean:54`);
- `loweringBySimulationV2` (`Goals/LoweringDiagramV2.lean`);
- `loweringBySimulationV3` (`Goals/LoweringDiagramV3.lean:43`, with a draft
  composition in `Goals/LoweringUncheckedEntryV2.lean`);
- `SessionLift` (`Goals/LoweringSession.lean`);
- the draft `CoupledRefinement` (`Correctness/Lowering/Total/SemanticAdapter.lean`).

`loweringBySimulation` and `loweringBySimulationV3` are parked by a user decision.

**Option A: re-point or close them.**
- Each goal is either closed as superseded or restated over the
  `Semantics` run, as the composition of:
  - the per-pass theorems (`LowerLoopsCorrect`, the typed `uncheck` theorem);
  - `WholeProgram.whole_program`.
- `SessionLift`'s world-level content, which relates source events to
  `IntrinsicSession.spec`, is not dropped. It is restated against the
  intrinsic session (`intrinsicSessionSemantics`,
  `intrinsicStorageAccounting`), which it already needs.
- **Consequences:**
  - The lowering retirement can remove `Correctness/Lowering/{Total,Sim}/**`
    (105,781 lines) and `Lowering/**` (109,042), keeping only the target-side
    lemmas the new proofs use.
  - Every finish-line statement then speaks of one run.
  - Each pinned goal needs its own `Goal-Change: H<n>` decision.
  - Work credited to these goals (the loop lowering families, their Source
    contract and decoder work, and the simulation diagrams) stops counting toward the finish line.
- **Risk:** the new statements must be at least as strong at the world level.
  That is reviewed goal by goal before each re-point, as the user's pin decision
  requires.

**Option B: keep them as stated.**
- The Source goals stay, and Source and the two lowering trees stay with
  them, so the lowering and Source retirements do not run.
- The steps from the surface layer to elaborator completeness can still land.
  Their per-pass theorems on one run are extra evidence and an alternative
  route.
- **Consequences:**
  - Finding 6 stays open: two semantics, linked only by these goals.
  - About 280k lines stay under maintenance.
  - Every new language feature is modelled twice, once in the Source run and
    once in the `Semantics` run.
  - Under Option B, Q-SS1-XCHECK is moot.

**Recommendation:** A. It is what finding 6 asks for, and it ties the
finish line to the run the calculus verifies.

### Q-SS1-XCHECK: Source as an independent cross-check

`Source/` was built as a second, independently written model of Solidity
([architecture](architecture.md), "independence is the point").

**Option A: retire it.**
- Fidelity of the one run rests on three checks:
  - differential execution against solc (`differentialAgreement`, currently
    parked);
  - the SolKey TestSuite (552 of 566 obligations derived, per the
    [direction audit](direction.md#making-it-smaller));
  - the mutation runs (39 of 39 mutants killed).
- **Consequences:**
  - All 60,791 lines can retire.
  - A modelling error shared by every part of the `Semantics` run is no longer
    exposed by a second Lean model. It is caught only if solc or a SolKey
    obligation disagrees.
  - The mutation runs show that the proofs constrain the semantics, not that
    the semantics matches Solidity.

**Option B: keep a reference core as an oracle, outside the compiler path.**
- These stay, frozen to the current language:
  - the Source evaluator core (`Eval`, `Machine`, `Value`, `State` and the
    rest of the core, about 10k lines);
  - the syntax and typing it needs (`Syn` and the inference relation, about
    4.3k lines).
- A committed differential check runs the Source and `Semantics` runs on the
  existing corpus and compares the outcomes: an executable comparison, not
  proofs.
- These retire anyway, since they serve only the compiler path: the progress,
  failure, horizon, preservation and assumption families (about 34.6k lines),
  and the agreement and lowering trees.
- **Consequences:**
  - About 14k lines stay; about 46.5k of the 60,791 still retire.
  - Independence is kept as testing.
  - New features need a Source model only if they are to be cross-checked.
  - The oracle's own `stuck` outcomes are reported as gaps, not failures.

**Recommendation:** B for one release cycle, then A once differential
execution against solc is un-parked and covers the corpus. Until then, the
oracle is the only independent check of semantic fidelity in Lean.
