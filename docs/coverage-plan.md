# Full compiler and proof roadmap

The endpoint is a complete, optimizing compiler for the **whole** pinned
Solidity language, with kernel-checked proofs from source through executable
EVM bytecode, and a checker that proves solc's own output refines the same
semantics ([full scope](feature-work/full-scope.md), 2026-11-04). Source-model coverage, a restricted compiler
simulation, passing fixtures, or a list of named proof gaps does not meet this
endpoint. This roadmap incorporates the source/model obligations of the 19-step feature-coverage plan.
Existing integrated work is reused after checking its exact theorem and input
coverage; the groups below are remaining obligations, not claims of missing code.

The finished repository must also be **trustworthy despite its size** (a
small readable trusted surface, an independent kernel re-check, continuous
validation against solc and a reference EVM) and **usable on real contracts**
(measured per-function budgets, a fast mode and a certified mode):
[trust-usability.md](feature-work/trust-usability.md), 2026-11-07.

Audit: [proof-coverage audit](audits/proof-coverage.md) (2026-11-06) traces each claimed row to its backing theorem and lists the open end-to-end links.

## Scope contract

The versioned starting point is [solidity-scope.md](solidity-scope.md), the
[feature manifest](solidity-features.json) and the
[upstream ledger](solidity-upstream-inventory.json). The
[full-scope decision](solidity-scope.md#full-scope-decision-2026-11-04)
withdrew every exclusion: general assembly/Yul, gas and machine resources, raw
calldata and low-level calls, `delegatecall`/`staticcall`, selfdestruct, salted
creation, code observations and execution, physical storage/transient/memory
layout, logs and the extra chain/transaction fields are all in profile. Groups
X01–X08 of [full-scope.md](feature-work/full-scope.md) cover them; a manifest
row still marked `exclude` is open work, never a boundary.

An implementation refusal, recursive type, signature, combination of features,
proof timeout, difficult theorem, finite test universe or backend limitation is
**not an exclusion**. Neither source admission nor compiler correctness may be
made complete by narrowing the profile, adding an oracle, assuming the desired
result, or treating unsupported input as a successful compilation.

Physical layout is observable (raw slots, `layout at`, memory addresses), so
the compiler's storage, transient and memory representation must agree with
solc's documented layout (decision D3), and the abstraction from EVM execution
must be proved. Hash collisions cannot be dismissed by assuming global
injectivity. Existing cryptographic/environment premises must be stated exactly;
new premises require approval and cannot conceal a representation defect.

### Manifest citation schema

Each feature row in schema version 2 retains its existing fields and adds a
`theorems` list. An entry has `name` (fully qualified Lean declaration),
`module` (Lean import module), `class` (`a`, `b`, `c`, or `d`), `premises`
(a list of named premises, required and nonempty for class b), and `direction`
(`model` or `model-to-solc`). Classes follow F8: a is kernel-proved against
repository semantics; b is proved modulo named premises; c is finite tested
evidence; d is definition/table evidence. A resolvable declaration alone does
not establish relevance, coverage, or agreement with solc. Empty lists record
an uncited row, never proof of absence. The planned checker must reject a
`present` row with no citation or only class d, and resolve names through an
elaborated Lean environment rather than source-text matching.

Optional `citationNotes` records the narrow meaning of a citation and its gap.
The reader accepts versions 1 and 2; the compatibility test covers both.
The citation map, the feature-work note that
`scripts/check-feature-citations-docs.py` writes, distinguishes model proofs,
explicit premises, finite observations and definition-only traces. Six
definition-only original present rows become partial. Per-row `modelToSolcGap`
text preserves the remaining agreement obligations.

<!-- BEGIN_E3_MANIFEST_CITATIONS -->
### Manifest citations

Derived from source snapshot `a0a9ca15ba35fd6e8d9a9be10e4b6b45dbf45d3e`: 173 of 212 rows carry 196 citation entries; Cited present rows: 7/7; cited partial rows: 166/166. Uncited rows by current status: missing=2, notApplicable=37. Rows with class a/b/c/d citations: 19/8/11/139 (overlapping evidence tags, not counts of fully proved language features). Model-only rows: 172; model-to-solc rows: 1 (finite numeric fixtures, class c). Six definition-only original present rows were downgraded to partial; all 212 rows retain explicit general-agreement gaps. No universal solc-equivalence or full-source theorem is inferred from these counts. See [the citation map](feature-work/e3-feature-citations.md).

| Current | Class | Direction | Rows |
|---|---|---|---|
| missing | uncited | none | 2 |
| notApplicable | uncited | none | 37 |
| partial | a | model | 18 |
| partial | b | model | 7 |
| partial | c | model | 4 |
| partial | c | model-to-solc | 1 |
| partial | d | model | 138 |
| present | a | model | 1 |
| present | b | model | 1 |
| present | c | model | 6 |
| present | d | model | 1 |

Cells overlap when a row cites multiple classes/directions.
<!-- END_E3_MANIFEST_CITATIONS -->

## Final proof obligations

These are required artifacts, not existing theorem names. The interface specification fixes their
intrinsic types and relations; S00–S05 implement the independent source
definitions before preservation proofs begin. Definitions must not make
correctness true merely by running the compiler to define source semantics.

1. **Source admission and parsing:** an independent, pinned source grammar,
   static semantics and operational meaning; a checked parser/resolver, or a
   proof-producing frontend whose certificate is checked in Lean. Prove
   soundness and completeness of acceptance for well-formed in-profile source,
   across compilation units and supported settings. A solc JSON AST, matching
   digest or `ScopeScan.within` alone does not prove source correspondence.
2. **Lowering:** every such source unit lowers to intrinsic programs and a
   contract world, with preserved typing, evaluation order, observable outcomes
   and execution behavior. Prove admission coverage, not just preservation for
   whichever inputs the importer happens to accept.
3. **Compilation:** every lowered in-profile program/contract has executable
   output. Prove each lowering/backend pass, calls, deployment, runtime dispatch
   and linking. Fragment predicates may organize intermediate proofs but cannot
   remain additional restrictions of the final public theorem.
4. **EVM execution:** prove assembly, byte encoding, jumps and the relation to
   a pinned EVM semantics. Cover returns, revert bytes/panic, rollback, payments,
   storage, memory, calldata, transient state and typed external interactions
   wherever in scope. A symbolic-slot or word-memory machine alone is insufficient.
5. **Composition:** one public source-to-bytecode correctness theorem, including
   deployment and transaction sequences, plus coverage/compilability and
   specification-transfer corollaries. State behavior refinement/equivalence and
   nondeterministic environment quantification precisely. Preserve success and
   failure observations; do not permit a compiler that always reverts. Include
   termination/divergence or matching finite-prefix behavior; arbitrary fixed
   fuel cannot stand in for source semantics. Gas values are observations
   read from the compiled artifact (decision D1 of
   [full-scope.md](feature-work/full-scope.md)); exhaustion stays a failure the
   source allows, never silent loss of functional behavior.
   The interface and EVM specifications must define it before backend work: for each finite source execution
   prefix, prove a corresponding EVM prefix with sufficient gas/memory/stack/code
   resources under the approved profile; conversely, each target functional step
   must match source behavior. State resource adequacy constructively or by a
   proved bound, never by assuming execution already has the desired result.
   Model unbounded behavior by a consistent family of resourced finite prefixes,
   not a claim that one finite-gas EVM transaction diverges. If an actual fixed
   EVM limit prevents that theorem, record and resolve the conflict with the
   approved profile; do not erase the source program or silently idealize the EVM.
6. **Verification and trust:** soundness of all added calculus rules and their
   connection to compiled executions, audited assumptions, no `sorry` or new
   axioms, and a reproducible kernel check of all public results. Automatic
   theorem search need not decide arbitrary specifications; its approved target
   and exclusions remain unchanged. Incomplete search is distinct from an
   incomplete compiler proof.

7. **Optimizer:** every optimization pass of this compiler proved to preserve
   obligations 3–5, or checked per program by a validator proved sound
   (O01–O05).
8. **solc validation:** for solc 0.8.38 in both pipelines, optimizer off and
   on, a kernel-checked per-contract theorem that the emitted bytecode refines
   the source semantics, by translation validation of the IR, each Yul
   optimizer step, the Yul-to-bytecode transform and the legacy pipeline
   (T01–T08). This certifies solc's output contract by contract, not solc's
   source code.

9. **Trusted surface:** one statements page whose definition closure is
   measured and guarded in CI, an independent kernel re-check of the public
   closure, every `implemented_by` linked to its proved definition, and a
   published trust report (A01–A06 of
   [trust-usability.md](feature-work/trust-usability.md)).
10. **Usability:** end-to-end per-function time and memory budgets on real
    contracts, approved by the user and enforced in CI, in fast mode (compiled
    ⊢ with proved rules, a verdict and not a theorem) and certified mode
    (kernel-checked), with the two modes agreeing (U01–U08).

An optional external EVM integration stays in `Bridge/`; the core stays
dependency-free.

## VM execution contract

The allocation contract specifies **18 lanes** (see [VM assignments](#vm-assignments-revised-2026-10-29)),
each on an isolated **16 GiB VM** for **eight to ten hours including
validation**, with one branch/worktree and a reviewable patch per
checkpoint. The 118 proof work packages below are checkpoints within
those assignments, **not 118 separate VM launches**. An assignment performs
its checkpoints sequentially, reusing the environment, caches and context.

These are unmeasured allocation estimates, not a guarantee that an open research
proof finishes within ten hours. Measured checking costs calibrate them before implementation
launches; the sizing rules below retain the allocation measurements. Rebalance checkpoints between assignments when measurements support it;
add a continuation assignment only for actual unfinished work. Keep all theorem
obligations open until integrated. Splitting a proof into smaller lemmas does
not automatically allocate another VM. Never replace an unfinished deliverable
with a refusal, a new exclusion or a promise of a later proof.

- Start with `LEAN_NUM_THREADS=1` and explicit `-j1`. On the host, add a
  process-group `MemoryMax=12G` and `MemorySwapMax=0`; on a cloud VM without
  systemd, follow the cloud-VM rule in
  [resource bounds](refactoring-progress.md#resource-bounds-and-resuming-work)
  Leave the remaining RAM for the OS.
  Use disk-backed private caches, monitor aggregate RSS and available memory,
  and stop before exhausting the VM. Run Lean MCP or a build, not both.
- Seed the build first: `bash scripts/ci/fetch-lake-cache.sh` installs
  master's Lake artifacts from the `lake-cache` release, so unchanged
  modules are fetched; a cold build is needed only if that download fails.
  If clean validation still exceeds one timebox, split validation targets
  into VM groups and check their final joint import closure.
- Use [module-map.md](module-map.md), the feature's `localEvidence` and current
  source before editing. Reproduce current behavior and audit existing proofs;
  do not rebuild integrated foundations. Follow [intrinsic.md](intrinsic.md),
  [parallelism.md](parallelism.md) and the matching repository conventions.
- Freeze shared interfaces in the interface specification first. Same-wave groups may run concurrently only
  where their writes and proof interfaces are independent. Record ownership of
  shared files; serialize shared edits and integration. A local shared checkout
  also requires the [writer lock](refactoring-progress.md#resource-bounds-and-resuming-work).
- Every group delivers its specified artifact, checks and updated
  coverage/proof ledger. Implementation groups additionally deliver code,
  kernel-checked proofs, inhabited nontrivial witnesses, relevant negative
  controls and feature-combination regressions; audit/measurement groups deliver
  reproducible evidence rather than invented implementation theorems. No `maxHeartbeats` rescue, new axioms, weakened
  observations, changed expected verdicts or extra profile restrictions.
- Handoff: base/patch revision, feature IDs/source constructors, new theorem
  names and exact premises, dependencies, before/after fixtures, checks, audit
  results, elapsed time/peak RSS, and every remaining child obligation. Resource
  stops and timeouts remain open work.
- After each milestone, perform separate read-only finder and skeptic reviews,
  neither using the Lean server. Record and fix confirmed findings in the
  owning feature document. Rebase dependent work on integrated prerequisites;
  the coordinator validates the combined imports and proofs before pushing.

## Groups and dependencies

All rows are planned obligations. No row is marked complete by this documentation
change. The seven waves are dependency phases, not seven simultaneous launches.
Every wave depends on the preceding wave (with the deferred checks of effectful loop traces after payments and of transient sharing after self-calls and callbacks, below); within each wave, the additional
prerequisites below define subwaves. Unlisted rows may run together only with
independent writes and the frozen proof interfaces. Work may prepare against an
interface, but cannot pass its final check until actual prerequisites merge.

| Wave | Additional prerequisites within the wave |
|---|---|
| 0 | The obligation ledger and the frontend and EVM specifications follow profile and pins and the interface specification; gates and controls follow build measurement, the ledger, the restriction audit and the frontend and EVM specifications, and close with current-fragment/checker controls only; future whole-pipeline controls belong to coverage and progress (wave 6). |
| 1 | Statement and unit syntax follows the lexer, type syntax and expression syntax; admission follows statement and unit syntax, imports and resolution, static typing and inheritance and binding. |
| 2 | The whole-source composition follows the other wave-2 lowering areas. |
| 3 | The other wave-3 areas follow the unified compiler interface; storage access follows storage representation; storage copies and storage allocation follow storage access. |
| 4 | Allocation, memory paths, failures and transient state follow memory representation; location copies follow allocation and memory paths; the call cases of control flow and loops follow internal calls. |
| 5 | External calls follow ABI input and ABI output; payments and creation follow external calls; the EVM call and transaction bridge follows external calls, payments, creation, assembly and the EVM primitive bridge. |
| 6 | The runtime theorem follows frontend composition; deployment and transactions follow the runtime theorem; calculus transfer follows deployment and transactions; proof reproduction follows the other wave-6 areas; the final audit follows proof reproduction. Differential testing and the SolKey re-pin can start at the phase boundary. |

The obligation ledger records the detailed module/lemma dependencies and must add any newly
found dependency before scheduling. Split cyclic proof interfaces into mutual
induction or shared foundation child groups; do not claim independence by
assuming each other's unproved conclusions.

<a id="wave-0--scope-interfaces-and-measured-baseline-g00g07"></a>
### Wave 0 — scope, interfaces and measured baseline

| Area | Deliverable and completion evidence |
|---|---|
| Profile and pins | Freeze the exact approved profile, Solidity/fork/settings pins and exclusion evidence. Reconcile every manifest row and upstream source constructor, including feature combinations; assign every in-profile obligation to an area below. Unconfirmed exclusions remain unresolved work. |
| Interface specification | Specify intrinsic source/typed/bytecode interfaces, observations, state/world relations and all six final theorem contracts. Specify compositional pass certificates and the frontend, backend and EVM proof boundaries without circular semantics. |
| Build measurement | Measure cold/warm per-target checking on 16 GiB; publish bounded build/cache reproduction and split any oversized target. Preserve current baseline evidence and identify stale artifacts. |
| Obligation ledger | Build the source-constructor/feature → admission → lowering → backend → EVM → theorem ledger, including combinations. Check missing owners/cases mechanically; do not change generated feature statuses without evidence. |
| Restriction audit | Audit current compiler theorems and all fragment/input restrictions: core/memory split, capacities, loops, copies, payment asymmetry, hashes, alias liveness and divergence. Map each restriction to the area that discharges it. |
| Frontend specification | Audit current frontend/provenance/unsafe elaborator paths and define checked certificate interfaces for raw source, parsed syntax and resolved metadata. Digests prove identity only. |
| EVM specification | Establish reproducible pinned EVM semantics/observation interfaces and a dependency-free core certificate boundary, with external adapters in Bridge. Inventory every existing machine disagreement and required bridge lemma. |
| Gates and controls | Establish proof/trust regression gates, axiom inventories and inhabited source-to-machine controls; record existing failures separately. Check that malformed source, altered bytecode and always-revert output cannot satisfy the planned contracts. |

Profile and pins: pins, the exclusions and their decision, reconciliation and per-row obligations are in [feature-work/roadmap-g00-scope.md](feature-work/roadmap-g00-scope.md); its questions Q1–Q6 are answered in [solidity-scope.md](solidity-scope.md#user-decisions-2026-10-29), which confirmed all 30 exclusions before the full-scope decision withdrew them.

Manifest: the manifest cites the decisions (30 exclusions tier A, the Q2 outcomes on the 23 abstract rows) and `fixedPoint` is in profile (model/missing, owned by S00–S02 and the frontend, lowering and compiler areas); pin work left for the frontend and EVM specifications is in [feature-work/roadmap-g00-scope.md](feature-work/roadmap-g00-scope.md#pin-decisions-2026-10-29).

Interface specification: contracts and pass certificates are specified in [roadmap-g01-interfaces.md](feature-work/roadmap-g01-interfaces.md) and `Solidity/Roadmap/Contracts.lean` (statements only); its questions Q1–Q8 are answered in [solidity-scope.md](solidity-scope.md#user-decisions-2026-10-29), which lists the contract revisions they require before the contracts count as frozen.

Build measurement: cold/warm/cache-restore measurements on the 16 GiB VM are in [roadmap-g02-measure.md](feature-work/roadmap-g02-measure.md): cold `./run-lean.sh` 58 min with `TestSuite/Derived17` OOM-killed beside its siblings (11.5 GiB peak alone), warm 2 s, cache restore 3 s, Bridge 17 min with `Arith/Widths` failing at the base; splits are recommended there, not made.

Obligation ledger: the constructor-to-theorem, combination, decision-row and module/lemma dependency ledger is in [roadmap-g03-ledger.md](feature-work/roadmap-g03-ledger.md), checked by `scripts/roadmap-g03-ledger.py --check`; no obligation is closed and no feature status changed.

Restriction audit: the theorem inventory, restriction ledger and discharge requirements are in [roadmap-g04-restrictions.md](feature-work/roadmap-g04-restrictions.md); no obligation is closed; its questions Q1–Q3 are answered in [solidity-scope.md](solidity-scope.md#user-decisions-2026-10-29).

Osaka pin: the hand-written `scripts/check-*.mjs` EVM vectors pass 16/16 on Cancun and on Osaka; they exercise no Osaka-specific behaviour beyond the EIP-7825 transaction cap, and the frame trace behind "no differing vector" is not committed. Their pins are Osaka ([roadmap-g06-osaka.md](feature-work/roadmap-g06-osaka.md)); the bridge `TargetSchedule` and the Cancun AST fixtures remain EVM-specification obligations.

Contract revision: `Solidity/Roadmap/Contracts.lean` and [roadmap-g01-interfaces.md](feature-work/roadmap-g01-interfaces.md#decisions-applied) apply both decision rounds, the EVM specification's findings F1–F8 and the integration reviews (the hash premise on source-determined preimages, `Fixed.Sane`, the unified hash premises); statements only, pending integration review.

Frontend specification: audit and certificate interfaces are in [roadmap-g05-frontend.md](feature-work/roadmap-g05-frontend.md) and `Solidity/Roadmap/Frontend.lean` (statements only); link maps are recorded and only the empty map is admitted; settings are solc's two pipelines; no instance exists.

EVM specification: the machine inventory (23 disagreements with pinned Osaka), the pinned semantics and observation interfaces, the core/Bridge certificate boundary and bridge lemmas B01–B28 with owners are in [roadmap-g06-evm.md](feature-work/roadmap-g06-evm.md) and `Solidity/Roadmap/Evm.lean` (statements only); no obligation is closed; its questions Q1–Q3 are answered and encoded.

Gates and controls: [roadmap-g07-gates.md](feature-work/roadmap-g07-gates.md): a toy source, EVM and compiler meet `PublicCorrectness` (`Solidity/Roadmap/Controls.lean`), and always-reverting, byte-altering, data-erasing and malformed-source-accepting compilers are refuted; `node scripts/check-g07.mjs` runs the non-circularity, axiom-pin and trust gates and reports base failures (46 doc paths, `Derived17` memory, 37 SolKey mismatches; the obligation-ledger baseline is 0 errors) apart from new ones.

Fixed point: reference semantics are in [fixed-point-semantics.md](feature-work/fixed-point-semantics.md) and `Solidity/Language/FixedPoint.lean` (values, operations and laws; not wired into the frontend or compiler); its scope questions Q1–Q8 are answered and encoded; owners (S00–S02, S04.02 and the frontend through compiler areas) are listed in its §4.

Decision impact: [roadmap-decisions-impact.md](feature-work/roadmap-decisions-impact.md) maps every user decision to the definitions, theorems, rules, tests, scripts and documents it affects; restrictions R32–R36 carry the decided premises; no obligation is closed.

Contract review constraints (2026-10-29):

- **Contract revision constraints.** Both
  defects below have fixes in the revision, but `refines` remains unmeetable through `Collided`, which
  requires the source to be failure-free (a real collision after any gas
  failure has no source match).
- **Original contract defects.** The reviewed version of
  `PublicCorrectness.refines` cannot be met for long sessions: the
  2^128-hash bound restricts only the target, and unconstrained
  `Fixed.regionLen`/`rootSlots` can make the hash premise false on every
  hashing run, letting an always-reverting compiler through. The recorded
  integrated contracts remain the first contract version.
- **Pending on the contract revision:** the EVM specification's findings F1–F8
  ([roadmap-g06-evm.md](feature-work/roadmap-g06-evm.md)), the frontend specification's C1 adapter,
  and one correspondence between the contracts' and the EVM specification's `Fixed`, precompile
  predicates and `keccakWord`, and the hash premises in
  `Solidity/Hash/CollisionBound.lean`.
- **Ledger checker follow-ups** (integration review): `FROZEN` also silences
  parallel shared writes; `ACK_MODULES` silences findings by module whatever
  their kind; refusal anchors count as stage coverage; some definition
  anchors are tagged `theorem`; proposed unified-interface children are labelled
  `roadmap`. The discharge parser reads only the restriction-audit table.
- **Decision-impact follow-ups:** `Storage.full`'s verdict should cite restriction
  R24 (solc's `Panic(0x41)` past 2^64 elements); the Lean docstrings of
  `StmtOut.refused`/`compile_correct` still describe the stale payment
  disjunct as live.

Precompiles: all 18 Osaka precompiles are computed core definitions with Osaka gas, checked by vectors from Osaka's execution specification; `Precompiles.Osaka.fixed` instantiates the EVM specification's `Fixed`, with failure exactly on malformed input (`run_eq_none_iff`) and length-monotonic gas (`gas_mono`) ([precompiles.md](feature-work/precompiles.md)). The stipend cost rule is `Stipend.rule` with the payment obligation `Stipend.Obligation` ([stipend-cost-rule.md](feature-work/stipend-cost-rule.md)). Bridge agreement (B16) is blocked: the Bridge's Mathlib cache hosts are unreachable from the VM, and the vendored crypto outputs are Python/FFI calls; the agreement table is recorded by reading.

### Independent source definitions — after wave 0, before wave 1

These six source-definition workstreams implement the source side of the interface specification. They
must define semantics from the pinned language specification and reviewed source
rules, independently of the lowering/compiler. Reusing an intrinsic datatype
requires proving its correspondence, not defining the source by compiled output.
S00 precedes S01 and the state/value definitions S04.01–S04.03. S02 follows
S01 and those three definitions. S03.01–S03.03 follow S02; S03.04 composes
them. S04.04 then composes transactions/observations, and S05 follows all
S-groups. Wave 1 follows S05. S03/S04 are parent milestones with proof
checkpoints below, not individual VM launches.

| Group | Deliverable and completion evidence |
|---|---|
| S00 | Implement the pinned source grammar/typed declaration graph and constructor index, with an explicit mapping from upstream syntax. Include syntax outside the profile for precise rejection; preserve intrinsic contexts. |
| S01 | Implement source static typing, resolution judgments and compile-time constant/conversion semantics; prove their well-formedness and constructor coverage. |
| S02 | Implement independent scalar/reference expression semantics, effect ordering, values, aliases and failures; cover every admitted expression constructor. |
| S03 | Implement independent statement/control/call/modifier/constructor operational semantics, including finite traces and divergence, without fixed inlining/fuel limits. |
| S04 | Implement independent aggregate/storage/memory/calldata/world/environment/ABI observations and transaction semantics under approved abstractions. Give inhabited models of the relations. |
| S05 | Compose S00–S04, check the full source-constructor ledger against the approved profile, prove source well-formedness/progress interfaces and independent nontrivial behavior controls. Missing semantic cases block frontend/backend preservation work. |

S00/S01 status (2026-10-29): [source-s00-s01.md](feature-work/source-s00-s01.md). S00: the pinned solc 0.8.38 grammar as intrinsic syntax over `Solidity/Source/` (112 constructors indexed by category and loop/`unchecked` context), its complete constructor index, precise rejection of the six syntax-level exclusions, the checked mapping from all 119 grammar rules and labels and the manifest's syntax features, and the declaration graph. S01: constants, conversions (fixed point per the second round), C3 resolution with builtin profile status, expression and statement typing as derivations elaborated into the intrinsic resolved layer `RExpr`/`RStmt` (every expression and statement constructor classified, 23 of 29 expression constructors typed, the rest deferred with stages), settings over the two pipelines and well-formedness of every body kind; typing is a relation, a checker and derivation uniqueness are open.

S04.01–S04.03 status (2026-10-29): [source-s04-state.md](feature-work/source-s04-state.md). The source state over S01's types and a declaration layout: values with intrinsic ranges, enum bounds and reference locations; recursive aggregates with content-keyed mappings; typed memory with copy and aliasing laws; read-only calldata; storage typed by its layout; ABI words, selectors and Panic/Error revert data under the contracts' Q5 decision; instance accounts, transient storage, transaction configuration, and a journal whose rollback undoes any operations since a call's entry (`rollback_run`, nested calls, transfers). Aggregate storage copies, calldata decoding, the frame stack and its depth limit, static-call enforcement and logs remain for S04.04.

S02 status (2026-10-29, lane V04; partial): [source-s02.md](feature-work/source-s02.md). Literal typing follows solc (Q1) and uniqueness of meaning is proved for every expression, statement and body (`Typed.unique`, `StmtD.unique`, `RBody.ofDerivation_unique`); type inference computes derivations and `elaborate` builds the program from a resolution, every part tied to its syntax and a derivation (item 1b); the expression semantics on `RExpr` has an arm for every constructor (some `stuck` on unmodelled inputs). Dynamic ABI arguments (`bytes`, `string`, dynamic value-type arrays) are decoded. Open: calldata structs and static/nested calldata arrays (references to `bytes`, `string` and one-word arrays and their slices: lane FU2-B), `abi.decode` beyond the decoder's types (closed at them by lane FU2-B), `new`, inline arrays, `try`, tuple declarations; ABI decoding of static arrays, structs and external function types (user-defined value types decoded since V04b); immutables assigned in a constructor (such contracts do not elaborate, [source-s02.md](feature-work/source-s02.md)); progress, failure points and `SourceSpec` (V04b, [source-soundness.md](feature-work/source-soundness.md)).

S03 status (2026-10-29, lane V04; partial): [source-s03.md](feature-work/source-s03.md). Statements, modifiers, constructors and call frames as before; public value-type getters, `emit` reverting in static frames and value to non-payable constructors are modelled; horizon independence is proved (`runTx_stable`, `firstDone_runTx`). Open: gas/resource failure points, the stipend rule, Panic 0x41 (allocation too large) outside the ABI decoder (modelled there by V04b), `fallback` with parameters, getters of non-value types.

S04.04 status (partial): [source-s04-state.md](feature-work/source-s04-state.md#s0404-transactions). Deployment, transactions, the frame stack, static guards, logs, transient reset and the projection to the contracts' events, with kernel-checked rollback and reentrancy controls. Open: sender-funds validity is not checked. A call with value from a static frame fails the call instead of halting the frame (EIP-214); this is fixed ([source-s04-state.md](feature-work/source-s04-state.md)).

S05 status: [source-s05.md](feature-work/source-s05.md). The composition has the type of the contracts' `Lang Event Outcome` with consistent sessions, now also showing the events of unfinished transactions and deployments (`sourceLangEvents`, from `runTx_events_mono`, `deploy_approx`); horizon independence is proved, and a stuck transaction is told apart from a divergent one by `txFate` (`stuck_not_diverges`), not in the contracts' `Prefix`; a callback from depth 1024, or with value from a static frame, fails; the ledger and nontrivial controls as before. `SourceSpec`, failure points and a progress theorem (for a modelled fragment: unmodelled features are `stuck`) remain.

### Wave 1 — source syntax and checked admission

| Area | Deliverable and completion evidence |
|---|---|
| Lexer | Checked lexical analysis of comments, escapes, identifiers, number/unit/string/hex literals and source ranges; prove token/source correspondence and coverage of the pinned lexical classes. |
| Type syntax | Checked type/declaration syntax, data locations, structs/enums/UDVTs and recursive declaration references; parsing and printing/source certificates with soundness and acceptance coverage. |
| Expression syntax | Checked expression syntax, precedence, associativity, tuple/slice syntax, calls and options; prove parse correspondence for all in-profile expression forms. |
| Statement and unit syntax | Checked statement/function/contract syntax, loops, try/catch, modifiers, inheritance and compilation-unit syntax; prove parse correspondence and assemble whole-source parsing from the lexer, type-syntax and expression-syntax interfaces. |
| Imports and resolution | Resolve imports, remappings, source-unit identities, namespaces and overload signatures; prove declaration identity and resolution correctness/coverage across units. |
| Static typing | Check type inference, conversions, constants, UDVT operators and overload selection; certify static semantics and discharge compiler-provided type metadata trust. |
| Inheritance and binding | Check inheritance linearization, overrides, modifier binding, constructor order, library/using-for resolution and callable identities; prove resolution against the independent source definitions. |
| Admission | Complete admission extraction over all execution roots and observations; prove exact profile classification and coverage. Prove the existing solc-JSON import agrees with certified source, or route the public compiler through the checked frontend. |

Imports and resolution: [frontend-static.md](feature-work/frontend-static.md). Multi-unit programs over S00 syntax with solc's path resolution and remappings, declaration identities, the file-level scope across imports as a least fixpoint (`Sees`), the judgment `UnitsOK` (imports and imported symbols found, no clash) decided by a resolver proved sound and complete (`globals_sound`, `globals_complete`, `unitsOK_iff`) and conservative over S01's lookup; overload sets across bases (`InheritedFn`, `mem_inheritedFns`) and overload selection. Typing across units and S01's use of the combined overloads remain open in the source semantics.

Static typing: [frontend-static.md](feature-work/frontend-static.md). Type inference returning S01's own derivations (sound by construction) and complete for every `Typed`/`LVal`/`StmtD`/`ItemsD` rule (`typed_complete`, `stmt_complete`, `hasType_iff`); S01's `WellFormed` decided (`wellFormed_iff`), the typing component of the frontend metadata stage (`metadataChecker`); new relations with checkers for compile-time constant initializers, solc's typed constant evaluation with named array lengths, acyclic constants and user-defined value type operators. S01's per-typing overload uniqueness deviated from solc before solc's literal typing was adopted (below); S01's use of the new relations remains open in the source semantics.

Static typing with solc's literal typing: [source-soundness.md](feature-work/source-soundness.md). The checker follows S02's typing changes (solc literal typing `hexConst`, `shiftTy`, the new `const`/`expr`/`retTuple`/`rethrow` premises) and has arms for `member`, `structNew`, `extCall`, `extCallValue`, `transfer`, `send`, `abiEncode`, `assignCopy` and `LVal.member`; `hasType_iff`, `stmtOK_iff`, `itemsOK_iff` and `wellFormed_iff` hold. With solc's literal typing the overload deviation is gone: `f(0x01)` with `f(uint8)`/`f(bytes1)` is refused, as by solc (`hexCall_typed`).

Inheritance and binding: [frontend-static.md](feature-work/frontend-static.md). New relations `InheritanceOK` (linearization, overrides, required overrides, implementations, `virtual` declarations, base-constructor arguments, modifier invocation resolution, `using L for`) each naming solc's error, decided by checkers (`inheritance_iff`, the frontend's `inheritanceChecker`); a declarative C3-consistency relation met by S01's `Env.linearize` (`linearize_sound`); constructor order and callable identity (`callable_unique`). Cross-checked on 26 transcribed solc syntax tests; solc's override-graph pruning for 6480, getters, fallback/receive, modifier overriding and several units are recorded gaps.

Statement and unit syntax may link against the lexer, type-syntax and expression-syntax certificate interfaces during parallel development;
its integrated whole-parser check runs after their implementations merge. The
same rule applies to later composition groups: an interface is not a completed
proof, and their final checks must use the actual implementations.

Lexer: [frontend-parse.md](feature-work/frontend-parse.md). A checked lexer over source bytes (`Solidity/Frontend/Checked/Lexer.lean`): every lexer rule of the pinned `SolidityLexer.g4` classified with a sample (`lexRules_classified`), maximal munch with modes, solc's scanner rules where they differ from the grammar, and the certificate proved for every accepted source: its pieces re-print it (`lex_reprint`), each token's range re-locates it (`lex_locate`), refusals are located (`lex_error_pos`); the string-escape decoder is proved against an inductive grammar (`strBody_sound`).

Type syntax: [frontend-parse.md](feature-work/frontend-parse.md). The token yield of S00's syntax under layouts (attribute orders, string fragments) as the grammar derivation; an untrusted fuel-structural parser to `Syn` checked against it (`parse_sound`, `parse_derives`, `parseType_derives`: translation validation); a canonical printer with round trips; recursive and mutual declaration references; every type and declaration constructor covered (`declCtors_covered`). Unambiguity and completeness of the parse are open.

Expression syntax: [frontend-parse.md](feature-work/frontend-parse.md). Expressions by solc's precedence climbing, the selected tree fixed by `Syn.prec` (levels and associativity of the grammar, refusal where the grammar and solc disagree); level lemmas for every binary constructor (`binary_levels`), every operator parsed (`every_operator`), every expression constructor covered (`exprCtors_covered`), `>>>`/`years` rejected precisely (`expr_out_of_profile`). Translation validated; unambiguity is open.

Statement and unit syntax: [frontend-parse.md](feature-work/frontend-parse.md). Whole-source parsing to `Syn .unit` from the lexer, type and expression parsers (`parse_sound`, translation validation; completeness and uniqueness open), syntax-level admission (`parseInProfile`), every one of S00's 112 constructors produced by an accepted program (`allCtors_covered`; in-profile ones by admitted programs, `profileCtors_covered`), the frontend's parse-stage checker (`parseChecker`, `checkUnits_sound`, `produce_accepted`), and the corpus regression over solc 0.8.38's 3542 syntax tests and the repository's `.sol` files (`scripts/parse-corpus.mjs`, baseline `tests/parse-corpus/baseline.json`: 3126 of 3208 expected-accepted tests accepted, 289 of 334 expected-refused refused, every disagreement with its reason; print/parse round trip without failure).

### Wave 2 — lowering and complete source semantics

| Area | Deliverable and completion evidence |
|---|---|
| Scalar expressions | Prove scalar expression lowering for every width/sign, enums, addresses, UDVTs, constants and conversions; exact checked/wrapping arithmetic and operand order. |
| Effectful expressions | Prove effectful expression lowering: short-circuit/conditional, tuple targets/captures, references, assignments and update expressions; include aliasing and mixed locations. |
| Aggregates | Prove aggregate/recursive type admission and lowering: arbitrary in-profile nesting, mappings, structs, arrays, bytes/strings and location conversions; preserve identity, copy/delete and lifetime semantics. Split by type constructor if necessary. |
| Control flow and modifiers | Prove control-flow and modifier lowering: every loop, break/continue/return, repeated placeholders and constructor/initializer composition; no unrolling limit as a source restriction. |
| Callables | Prove callable lowering: getters, receive/fallback within scope, internal/external function values, overloads, inherited/library functions and all parameter/result signatures. |
| ABI and exceptions | Prove ABI/calldata and exception lowering: nested dynamic/reference values, slices, custom errors, revert reasons and every in-profile panic/catch case; preserve payloads and decoding failures. |
| Source world | Complete ordinary source-world semantics/lowering for typed calls, callbacks, creation/try-new and linked libraries. Include payment entry, balance changes, rollback and source-order failures without bounded call expansion as a semantic restriction. |
| Transient, environment and composition | Prove source lowering for transient lifetime/reset/rollback, allowed environment inputs, cryptographic builtins and event argument effects; the formerly excluded observations follow X01–X07. Compose source-unit lowering coverage from the other wave-2 contracts. |

### Wave 3 — compiler values and persistent representation

| Area | Deliverable and completion evidence |
|---|---|
| Unified compiler interface | Unify core/memory compiler entry and state relations with typed pass certificates; compositional sequencing must support mixed programs instead of selecting a restrictive whole-program fragment. |
| Primitive values | Compile all primitive widths/signs, constants, casts, comparisons, bit operations and checked/wrapping arithmetic; prove machine value agreement and exceptional guards. |
| Expressions and stack discipline | Compile scalar/control expressions, captures and effect ordering with a proved stack/frame discipline; preserve short-circuit, tuples and conditional references. |
| Storage representation | Prove persistent storage representation for structs, all mapping keys, nested fixed/dynamic arrays and recursive paths; internal addressing and hash interpretation must respect the approved abstraction. |
| Storage access | Compile storage reads/writes and all lvalue update forms with alias/path commutation; preserve reference identity and live/dangling behavior under the selected source semantics. |
| Storage copies | Compile runtime-length aggregate storage copies across aliases, preserving mappings and clearing only the correct tails; prove traversal invariant, termination where applicable and rollback. |
| Storage allocation | Compile storage allocation/push/pop/delete and reuse for aggregate elements; replace current fragment length/liveness restrictions with semantic checks and proved representation preservation. |
| Environment and builtins | Compile permitted environment, balances, cryptographic builtins and source metadata; expose exact oracle assumptions and prove the target observation bridge, including argument effects of erased emits. |

### Wave 4 — compiler memory, flow and internal execution

| Area | Deliverable and completion evidence |
|---|---|
| Memory representation | Prove byte-addressed memory/frame/heap representation and separation, including nested/reference-containing structs and arrays; connect it to the actual target memory model. |
| Allocation | Compile allocation/default construction and allocator extension for all in-profile memory types. Emit and prove required allocation/size failures; remove unchecked capacity premises that hide in-profile behavior. |
| Memory paths | Compile memory paths, aliases, reference writes/rebinding, slices and deletion; prove identity and disjointness properties without a primitive-only restriction. |
| Location copies | Compile arbitrary in-profile storage↔memory↔calldata and memory↔memory copies, including dynamic/recursive aggregates; prove snapshot/alias semantics and runtime traversal. |
| Control flow and loops | Compile branches, blocks and unbounded loops with general bodies: pushes, payments, shrink, memory, break/continue/returns. Prove iteration/prefix simulation and termination/divergence correspondence under the resource abstraction. |
| Internal calls | Compile internal calls and internal function values using runtime frames/returns, including recursion and reference results; no finite inlining/call-depth cutoff in the final semantics. |
| Failures and revert data | Compile all revert/assert/require/custom-error/panic paths and return payloads; prove exact failure classes, bytes, local unwind and persistent/transient rollback. |
| Transient state | Compile transient state, transaction reset, sharing through self-calls/callbacks and rollback, mixed with persistent/memory operations; preserve distinct logical roots. |

### Wave 5 — ABI, world and executable bytecode

| Area | Deliverable and completion evidence |
|---|---|
| ABI input and dispatch | Compile ABI input decoding and runtime selector/receive/fallback dispatch for every in-profile entry signature; prove validation and decoding-failure behavior without dropping noncanonical accepted cases. |
| ABI output | Compile ABI output/error encoding and cross-call decoding for every in-profile aggregate signature; prove offsets, lengths, byte observations and catch dispatch. |
| External calls | Compile typed external/self calls, libraries and function values; prove world relation, arbitrary permitted callees, callbacks, static restrictions and reentrancy across runtime frames. |
| Payments | Compile payments/send/transfer, balance checks and failure propagation with a joint world/payment relation; discharge the current source-success/machine-revert asymmetry rather than exporting a one-way success-only substitute. |
| Creation and deployment | Compile constructor/initcode/runtime artifacts, inheritance initialization, deployment/new and try-new, address/world installation and linking; prove fresh instance identity and constructor rollback. |
| Assembly and encoding | Implement and prove instruction selection/expansion to actual EVM operations, stack manipulation, labels/jumps, assembly and byte encoding/decoding. Structured LOOP/relative jumps must have checked executable realizations. |
| EVM primitive bridge | Prove primitive instruction/byte-memory/storage/environment correspondence with the pinned EVM semantics. Discharge symbolic-slot, word-addressing, truncation and hash-model obstructions or identify an unresolved approved-premise obligation; unresolved means incomplete. |
| EVM call and transaction bridge | Prove EVM call/create/return/revert and transaction correspondence, including exact gas (X03) and finite/infinite traces; actual account execution replaces a payment-acceptance boolean where typed code is in scope. |

Hash premise: the approved per-run premises `CollisionFree` and `RegionsDisjoint` and their non-adaptive bounds (q²/2²⁵⁷ and about (q²L + qRL)/2²⁵⁶ for keccak) are proved in `Solidity/Hash/CollisionBound.lean`, and for adaptive runs (eager sampling, repeated queries, early stopping, regions) in `Solidity/Hash/Adaptive.lean` (random-oracle model; `q` counts every oracle query of the run and of whoever chose its inputs); bounded slot offsets are proved for the model's terms (`STy.locate_bounded`); only their tie to compiled code is open ([feature-work/hash-collision-bound.md](feature-work/hash-collision-bound.md)).

Hashed layout: `Solidity/Storage/HashedLayout.lean` models the storage layout as slot terms read through a hash parameter, proves offsets stay inside their regions for every access path (`STy.locate_bounded`) and that distinct bounded slot terms of one run denote distinct words under the region premise (`Loc.word_inj`, `located_word_inj`); `Solidity/Storage/HashedLayoutEvm.lean` relates the terms to `Evm.Slot` read-only; `Solidity/Storage/HashedKeccak.lean` instantiates the hash with keccak-256 over the injective ABI preimage encoding (`keccak_word_inj`) and `#guard`s solc's slot formula; `Solidity/Storage/HashedSeparation.lean` proves the struct, mapping and array separation statements (struct members, mapping keys, array elements and header occupy disjoint slot terms, and distinct words under the region premise); value representation (read/write agreement for structs, mappings and arrays), widths and packing, `string`/`bytes` keys and headers remain. The relation to `Evm/Layout.lean` and to compiled code remains part of storage composition ([feature-work/storage-hashed-layout.md](feature-work/storage-hashed-layout.md)).

**Assembler.** Byte encoding: the
Osaka instruction datatype, `decode_encode`, `encode_injective` and the
jump-destination theorems are proved in `Solidity/Backend/`. Assembler: the
assembler with labels, relocation, per-label push widths by a terminating
fixpoint and library placeholders, with `assemble_pushTag` (every resolved
jump reaches its label's `JUMPDEST`) and `link_patch`. Decoder agreement
(partial): generated `#guard` vectors against EthereumJS at Osaka and the
vendored EVMYulLean tables; a Bridge module running the vendored decoder
waits on a reachable Mathlib cache. Labels and loops preparation: structured
branch/loop expansion into labelled items with unique, defined labels and a
loop layout theorem; the expanded code's execution meaning remains open.
Handoffs per checkpoint are in
[backend-assembler.md](feature-work/backend-assembler.md).

### Wave 6 — whole pipeline, verification transfer and release

| Area | Deliverable and completion evidence |
|---|---|
| Frontend composition | Compose frontend acceptance/lowering proofs and prove every well-formed in-profile compilation unit reaches the backend. Close all unowned feature combinations and certificate holes from the obligation ledger. |
| Runtime theorem | Compose backend and EVM bridges into runtime source-to-bytecode correctness plus compiler coverage. Prove non-vacuity, observable failure preservation and matching progress/traces with no residual fragment predicates. |
| Deployment and transactions | Compose deployment and transaction-sequence correctness, reachable-state invariants and adversarial interaction quantification; connect runtime and creation artifacts rather than proving isolated function bodies only. |
| Calculus transfer | Complete soundness/coverage of affected calculus rules, box/diamond/callback/spec/loop machinery and specification transfer to the runtime, deployment and transaction theorems. Preserve SolKey correspondence, approved automation target and verdicts; proof-search incompleteness cannot restrict compiler coverage. |
| Differential testing | Complete generated differential testing across source combinations, pipeline/settings variants, deployment, ABI, calls and rollback, with shrinking and retained observations; tests supplement, never replace, the composition and calculus-transfer proofs. |
| SolKey re-pin | Re-pin SolKey and rerun strict correspondence, corpus and TestSuite proof gates; resolve actual discrepancies without weakening assertions or adding undocumented exclusions. |
| Proof reproduction | Reproduce the whole proof closure and axiom/trust audit on bounded 16 GiB validation VMs; verify caches against a clean build, executable artifacts and the public API. Split build targets into child VMs as needed; all must pass on the same revision. |
| Final audit | Independent final finder/skeptic audit of the profile ledger, compiler coverage, every theorem/premise and public claims; close all child groups and publish the final evidence. Missing proofs or resource-blocked gates prevent completion. |

## Proof work-package manifest

There are **118 proof work packages**: unsplit rows plus child rows
replacing split S/G parent milestones. These packages preserve the detailed
coverage/proof checklist; the VM assignment table below schedules them in
batches. Parent milestones are not additional work packages or VM launches.
Within a parent area, checkpoints run in listed order unless the ledger records proved
independence; S-parent dependencies are specified above. Composition waits for
all actual prerequisite proofs. The ledger refines any oversized checkpoint into
lemmas without changing its obligation or automatically adding a VM.

| Work package | Narrow artifact and proof |
|---|---|
| S03.01 — Structured statements | Implement independent block/branch/loop/break/continue/return transitions and local well-formedness lemmas. |
| S03.02 — Modifiers and constructors | Implement independent modifier placeholder/initializer/constructor transitions with pinned order. |
| S03.03 — Call semantics | Implement independent internal/external/callback/library call-frame transitions using source world/value definitions. |
| S03.04 — Statement composition | Compose statement/call semantics and finite-prefix/divergence judgments, with complete constructor checks and nontrivial controls. |
| S04.01 — State definitions | Implement independent storage/heap/calldata/recursive aggregate state definitions and identity/copy interfaces. |
| S04.02 — Values and observations | Implement source value/ABI/error/environment/cryptographic observation definitions under approved interpretations. |
| S04.03 — World definitions | Implement account/world/transaction configuration, persistent/transient state and frame/rollback relations. |
| S04.04 — Transaction semantics | After S03.04, compose independent deployment/transaction transitions, reset/rollback and observable trace projection. |
| Aggregates — Declaration graph | Certify recursive type graph admission, inline-layout ranks and typed graph-to-source correspondence. |
| Aggregates — Storage aggregates | Prove lowering for structs, mappings and fixed/dynamic storage paths against the source relation. |
| Aggregates — Memory aggregates | Prove lowering for nested/reference-valued memory construction, aliases and updates. |
| Aggregates — Calldata aggregates | Prove lowering for nested calldata, bytes/strings and reference-element slices. |
| Aggregates — Conversions and copies | Prove source location conversions, copy/delete and recursive-copy policy against the agreed semantics. |
| Aggregates — Aggregate composition | Compose these five certificates and close aggregate combinations in the ledger. |
| Source world — Typed source calls | Prove ordinary typed external/self call lowering and source-order failure/return transport. |
| Source world — Source callbacks | Prove callback/reentrancy lowering and arbitrary permitted environment execution. |
| Source world — Source creation | Prove new/try-new, constructor world installation and rollback lowering. |
| Source world — Source libraries | Prove linked library and function-value world-context lowering. |
| Source world — World composition | Compose the four lowering relations, including funded entry and nonzero-payment controls. |
| Unified interface — Slot interface | Freeze an abstract storage-slot interface (root, mapping-key and array-element images, offsets) under every compiler proof, so storage composition replaces the symbolic `Slot` behind it without changing its signatures. |
| Unified interface — State interface | Freeze the typed core/memory state relations (`Sim`, `StateRepr`, the allocator input) as one relation interface that every backend pass and the `decode` export use. |
| Unified interface — Statement interface | Freeze the statement-leaf outcome and pass-certificate signatures (`StmtOut`, the per-statement compile entry, `Cert` instances) that the compiler areas through creation extend by new cases only. |
| Unified interface — Unified entry | Unify the core/memory compiler entry on the frozen interfaces so mixed programs compose; restate T1/T12/T13/T15 without the unreachable payment disjunct. |
| Storage representation — Struct representation | Prove internal storage struct member representation, separation and widths. |
| Storage representation — Mapping representation | Prove representation for all in-profile mapping key types and nested mapping paths. |
| Storage representation — Array representation | Prove fixed/dynamic array headers, elements and nested array paths. |
| Storage representation — Recursive representation | Prove recursive graph paths and observation agreement under the source copy policy. |
| Storage representation — Storage composition | Compose storage representation families and approved hash/address premises without global injectivity. |
| Storage copies — Copy traversal | Implement runtime storage-copy traversal and prove its index/path invariant. |
| Storage copies — Clear and alias | Prove stale-tail clearing, preserved mapping leaves and overlapping-source behavior. |
| Storage copies — Copy composition | Compose runtime storage copy correctness, termination obligations and rollback. |
| Location copies — Storage to memory | Compile/prove deep storage-to-memory copying with fresh identity and dynamic lengths. |
| Location copies — Memory to storage | Compile/prove memory-to-storage copying with correct tail clearing and mapping treatment. |
| Location copies — Calldata copies | Compile/prove calldata-to-memory/storage copies and slices with exact bounds behavior. |
| Location copies — Memory copies | Compile/prove memory-to-memory alias versus deep-copy cases, including overlap. |
| Location copies — Recursive traversal | Prove generic typed traversal/copy obligations for recursive and nested graphs; reject no approved source shape. |
| Location copies — Copy composition | Compose the five location/traversal certificates and mixed-location regression witnesses. |
| Control flow — Structured flow | Compile/prove blocks, branches, break/continue and early return with frame preservation. |
| Control flow — General loops | Prove loop simulation for mixed heap/storage mutation, shrinking and iteration allocation. |
| Control flow — Effectful loop traces | Prove payment/call loops and finite-prefix/divergence correspondence using the internal-call and payment interfaces; final check follows payments. |
| Internal calls — Call frames | Implement/prove internal runtime argument, local, result and reference frame transport. |
| Internal calls — Recursive execution | Prove internal recursive call return/prefix simulation without inlining or depth admission limits. |
| Internal calls — Function dispatch | Compile/prove internal function values and full signature dispatch against the frame theorem. |
| External calls — Self calls | Compile/prove typed self-call execution with ABI and persistent/transient world sharing. |
| External calls — External calls | Compile/prove arbitrary permitted typed callees and return/exception world transport. |
| External calls — Callbacks | Prove reentrant callback execution and restored caller frames/invariants. |
| External calls — Libraries | Compile/prove linked caller-storage library execution and aggregate arguments/results. |
| External calls — External function values | Compile/prove runtime address/selector function values and all in-profile signatures/static restrictions. |
| External calls — Call composition | Compose call-mode proofs with rollback, ABI decoding and resource-indexed traces. |
| Creation — Constructor code | Compile/prove inheritance initializers and constructor execution, arguments and failures. |
| Creation — Creation artifacts | Assemble/prove initcode, installed runtime code, link references and instance identity. |
| Creation — Create execution | Prove new/try-new account installation, payments, fresh state and failed-creation rollback. |
| Assembly — Instruction selection | Prove scalar instruction expansion and target opcode selection. |
| Assembly — Stack lowering | Prove stack/frame manipulation expansion and instruction stack invariants. |
| Assembly — Labels and loops | Prove label layout, jump destinations, structured branch/LOOP expansion and backedges. |
| Assembly — Assembler | Implement/prove assembled instruction offsets, relocation and linked code layout. |
| Assembly — Byte encoding | Implement/prove opcode/immediate byte encoding and decoder agreement, including PUSH data. |
| Assembly — Assembly composition | Compose selection/stack/control/assembly/encoding certificates against executable bytes. |
| EVM bridge — Numeric EVM bridge | Prove opcode arithmetic, signedness, truncation and control primitive correspondence. |
| EVM bridge — Memory EVM bridge | Prove byte-addressed EVM memory and calldata access against compiler representation. |
| EVM bridge — Storage EVM bridge | Prove persistent/transient EVM storage accesses against symbolic compiler paths. |
| EVM bridge — Environment EVM bridge | Prove approved environment/metadata/balance instruction correspondence. |
| EVM bridge — Hash EVM bridge | Prove hash and cryptographic observation bridge under exactly approved interpretations; resolve address collisions without added injectivity assumptions. |
| EVM bridge — Machine composition | Compose primitive bridges against the pinned EVM transition relation with exact resource adequacy obligations. |
| Runtime theorem — Backend composition | Compose expression/statement/call/backend passes for every covered intrinsic constructor. |
| Runtime theorem — Runtime theorem | Compose byte encoding/EVM bridges with source lowering and prove runtime behavior correspondence. |
| Runtime theorem — Coverage and progress | Prove compiler coverage and non-vacuity, failure preservation and resource-indexed progress; no residual fragment admission restriction. |
| Deployment and transactions — Deployment theorem | Compose source-to-initcode/runtime installation correctness with constructor failure observations. |
| Deployment and transactions — Transactions theorem | Lift runtime/deployment simulation to reachable transaction sequences and adversarial interactions. |
| Calculus transfer — Rule soundness | Complete affected rule/soundness bridges for new source/target operations, preserving SolKey correspondence. |
| Calculus transfer — Specification transfer | Prove box/diamond/callback/loop/spec transfer through runtime/deployment/transaction theorems; keep approved search target unchanged. |
| Proof reproduction — Clean proof targets | Reproduce clean default/compiler/frontend proof targets under the measured 16 GiB VM cap. |
| Proof reproduction — Suite proof targets | Reproduce TestSuite/corpus and remaining kernel targets on the same revision under the cap. |
| Proof reproduction — Trust and closure | Audit axioms/trust inventories, joint public import closure, executable artifacts and clean-cache equivalence after the other validation leaves pass. |

Effectful loop traces are checked after payments, so wave 4 exports its loop interface and
completed structured flow and general loops first; the wave-5 barrier excludes that
deferred check and the check of transient sharing through self-calls and
callbacks; both remain mandatory before wave 6. Payments cannot assume
effectful loop traces: their payment relation must be proved independently of loop composition.

## VM assignments (revised 2026-10-29)

The allocation proposal uses measurements from three cloud batches. Each row is a **lane**: one 16 GiB VM
working through an ordered queue of checkpoints on one branch. A parent ID
includes all its child checkpoints. The rows cover all work packages exactly
once. Prerequisites are integrated revisions, not other lanes' unproved
interfaces.

### What the batches showed

- **Wave-0 batches** (`roadmap-w0-20261029`, `roadmap-w1-20261029`): 13 audit,
  specification and measurement assignments each took **15–60 minutes** of
  agent work, with one ~50-minute cold build.
- **First lanes** (`roadmap-l1-20261029`): five lanes sized for four to ten
  hours finished their whole queues in **about 1.5–3 hours** (fixed point
  1 h 25 min, assembler 1 h 30 min, hashing 1 h 45 min, source 2 h 25 min,
  precompiles about 3 h including a stalled turn), each with per-checkpoint
  finder/skeptic reviews. Measured cost: about $8–41 per lane.

These measurements put the estimated ten-hour checkpoint lists at about
three hours; the allocation estimate therefore requires roughly three times
as much work per lane.

### Sizing rules

- **Fill eight to ten hours.** A lane holds enough checkpoints for eight to
  ten hours of work, including validation — in practice three or four of the
  old roadmap groups, a whole dependency chain rather than one link of it.
  Every lane contains implementation checkpoints with kernel-checked proofs.
- **No lone audits.** An audit, specification or measurement never gets its
  own VM. It becomes the first checkpoint of the lane that consumes its
  result.
- **Keep going.** When a checkpoint is finished (gates pass, finder/skeptic
  reviews applied, pushed to the lane branch), the VM starts the next
  checkpoint in its queue on the same branch, reusing the build cache. It
  stops only when:
  - the queue and the backfill queue are empty;
  - every remaining item needs an unmerged prerequisite from another lane;
  - about ten hours are spent;
  - or a resource limit stops it.
- **Backfill before stopping.** A blocked or empty lane takes the next ready
  item from the [backfill queue](#backfill-queue) before it stops.
- **Seed, then build warm.** A lane seeds the Lake cache from the
  `lake-cache` release before its first build and after each merge of
  master ([contributing.md](contributing.md#build-cache-and-ci)); later
  checkpoints use per-file Lean server diagnostics and warm rebuilds.
- **Handoff per checkpoint.** Each checkpoint records its own handoff
  (revision, theorems, premises, checks, remaining obligations) in its
  feature document, so the coordinator can integrate a lane in parts.
- **Fewer, longer lanes.** Prefer one lane that runs a dependency chain end
  to end over several lanes that wait on each other; parallel lanes are for
  independent chains.

### Lanes

The recorded allocation has wave 0 complete apart from integration and
groups the remaining work into 14 lanes (V04–V17), each a dependency chain of
three or four groups. The partial results noted per row are required inputs
to each assignment.

| Lane | Checkpoints, in order | Starts after | Status (2026-10-29) |
|---|---|---|---|
| V00 | Profile and pins, interface specification | — | Integrated; the contract revision is in review. |
| V01 | Build measurement, restriction audit | V00 | Integrated. |
| V02 | Obligation ledger, frontend specification, EVM specification | V00, V01 | Integrated (with the Osaka re-pin). |
| V03 | Gates and controls, S00, S01, S04.01–S04.03 | V02 | Done; merges after the contract revision. |
| V04 | S02, S03, S04.04, S05 | V03 | Partial: semantics, controls, the contracts' `Lang` instance, uniqueness of meaning, elaborator, horizon independence and unfinished transactions' events done. Open: calldata structs and static/nested calldata arrays, `abi.decode` beyond the decoder's types, `new`, inline arrays, `try`, tuple declarations; `fallback` with parameters (now run), UDVT decoding (closed), getters of non-value types; Panic 0x41 outside the decoder, the stipend rule, sender funds; immutables assigned in a constructor (contracts fail to elaborate); progress, failure points, `SourceSpec`. Soundness ([source-soundness.md](feature-work/source-soundness.md)): integration with the static-typing checker done; preservation of the heap typing (location reads and writes; the memory invariant `MemOK` with the object-shape and bare-element conditions, kept by every location write, every `delete`, zeroing, copies from storage to memory and copies into storage, with progress of memory accesses under it) and gap-relative progress (the value fragment with `return (a, b)`, internal calls to modifier-free fragment bodies (for a statement-level call, with the frame derived for elaborated programs up to the override's return types and the dispatched declaration's membership in the unit, `hdec`; inside expressions and recursively, under `CallsOK`, now derived for actually elaborated complete function catalogues when the finite value-fragment admission check succeeds (`Solidity/Lowering/P9/FunctionCatalog.lean`); [checked program progress](feature-work/source-progress-checked.md) and [joint Hoare memory preservation](feature-work/source-preservation-allocations.md) retain the existing fragment, operation and frame boundaries), the stuck census, three typing gaps closed): partial; UDVT argument decoding and Panic 0x41 in the ABI decoder: partial; `Failures` and `SourceSpec`: not started. |
| V05 | Lexer, type syntax, expression syntax, statement and unit syntax | V04 | Partial: checked lexer and parser, translation-validated against their own transcriptions (`classify`, `Syn.yield`, `Syn.prec`); parse completeness and uniqueness open, so the frontend's `Checked.complete` and the contracts' `SourceSpec.Unambiguous` are not met; `-x++`, `~x++` and `a ? b : c = d`, which solc compiles, are refused by the expression parser. Round-trip backfill done. |
| V06 | Imports and resolution, static typing, inheritance and binding, admission | V05 | Fixed-point admission rules are prepared (`Solidity/Language/FixedPoint/Literals.lean`). Partial: resolution for file-level scopes (typing across units and `N.x` namespaces open); static typing decides S01's `Typed`/`WellFormed`, but the type-metadata trust is not yet removed and UDVT operators do not compose; `InheritanceOK` is stated over the checker's own helpers and accepts programs solc refuses (fallback/receive overrides, getters, modifier overriding); admission not started. Backfill item 5 (fixed-point mobile constants) done. |
| V07 | Scalar expressions, effectful expressions, aggregates, control flow and modifiers | V06 | — |
| V08 | Callables, ABI and exceptions, source world, transient/environment and composition | V07 | — |
| V09 | Unified compiler interface, primitive values, expressions and stack discipline, environment and builtins | V08 | The unified interface's foundation children come from the ledger; the precompile and stipend parts of environment and builtins are prepared (`Solidity/Precompiles/`, `Solidity/Stipend/Rule.lean`). |
| V10 | Storage representation, storage access, storage copies, storage allocation | V09 | Struct, mapping and array separation and the hashed layout are prepared (`Solidity/Storage/Hashed*.lean`); the representation halves, recursive representation and storage composition remain. |
| V11 | Memory representation, allocation, memory paths, location copies | V10 | — |
| V12 | Internal calls, structured flow, general loops, failures and revert data, transient state | V11 | — |
| V13 | ABI input and dispatch, ABI output, external calls | V12 | — |
| V14 | Payments, effectful loop traces, creation and deployment, assembly and encoding | V13 | Byte encoding, the assembler and the labels-and-loops expansion are prepared (`Solidity/Backend/`). |
| V15 | EVM primitive bridge, EVM call and transaction bridge | V14 | Needs the Mathlib cache hosts for its Bridge adapters (backfill). |
| V16 | Frontend composition, runtime theorem, deployment and transactions, calculus transfer | V15 | — |
| V17 | Differential testing, SolKey re-pin, proof reproduction, final audit | V16 | — |

The remaining dependencies (in the obligation ledger) make the lanes one chain: each
starts when the previous one is merged. Lanes run in parallel only through
backfill and prepare-against-interface work, never through a final check. The build measurements apply per lane: one cold build
of about an hour, then warm rebuilds of minutes; a lane whose edits touch a
low module such as `AST.lean` pays about an hour per full rebuild. The ledger's
shared-foundation child packages under the unified compiler interface are in the manifest. A lane
that still finishes early takes backfill items or the next ready lane's
first group, and the coordinator merges the lane in parts.

### Authorized extension: inline assembly (2026-10-31)

Inline assembly (Yul) is still refused by current admission. The human has
[authorized its implementation](solidity-scope.md#inline-assembly-decisions-2026-10-31)
in ten groups Y01–Y10 and five lanes VY1–VY5 (tier A, words only: VY1;
tier B, physical storage/memory/inputs: VY2–VY3; tier C, raw calls, creation
and logs: VY4–VY5). The plan is in [inline-assembly.md](feature-work/inline-assembly.md).
YQ1–YQ7 are approved; prerequisite gates still apply. V10 and V11 retain agreement obligations for VY2's storage and
memory layout definitions (Y04, Y05). Parallel VY preparation does not discharge
those obligations or establish implemented support.

### Authorized extension: full scope, optimizer and solc validation (2026-11-04)

The user withdrew all exclusions and asked for an optimizer and for proofs
about solc's output. [full-scope.md](feature-work/full-scope.md) plans groups
X01–X08, O01–O05 and T01–T08 in eleven lanes (VX1–VX5, VO1–VO2, VT1–VT4)
over four parallel waves: VX1, VO1 and VT1 are independent of the main
chain; the rest follow their integrated prerequisites. The wave-6 areas (V16, V17)
close only with X, O and T included.

### Authorized extension: trust and usability (2026-11-07)

The user asked that the finished repository be trustworthy although it is
large, and usable on real contracts.
[trust-usability.md](feature-work/trust-usability.md) plans groups A01–A06
(assurance) and U01–U08 (usability) in seven lanes (VA1–VA3, VU1–VU4) over
three waves. VA1, VA3 and VU1 can run in parallel with VX1, VO1 and VT1
with independent writes. It also sets a **priority**: A02, U01 and A05 first,
then the T lanes (solc validation, the result users deploy) and the U lanes
ahead of backfill. Scope is unchanged. Proof reproduction and the final audit close only with obligations 9
and 10 met.

### Backfill queue

The listed backfill items are independent of the lane order, subject to
their stated prerequisites and ownership. A lane takes them in this order when it is blocked or its queue
is empty, unless the item touches files an open Codex lane owns
(`Solidity/Evm/**`, the Bridge Widths files, TestSuite `Derived*`).

1. **Hash regions** — done (storage composition and hash-bridge preparation): the region predicate and its
   counting bound next to `Solidity.Hash.CollisionFree`, if the hash-bound
   task leaves it as a child obligation.
2. **Fixed-point reference semantics** (S01/S02 preparation): complete the
   fixed-point module of the fixed-point-semantics task for the second-round
   decisions and prove the remaining laws.
3. **Osaka residue** (EVM pin): the Bridge `TargetSchedule`, the hash-pinned
   Cancun AST fixtures and the core machine's fork, after the Codex
   evm-* lanes merge.
4. **Stale payment disjunct** (restriction R32, payment preparation): a statement-only
   change that drops the never-constructed `refused` case of `StmtOut`. It
   waits for the Codex memory/evm lanes, because it edits
   `Solidity/Evm/**`.
5. **Fixed-point mobile constants** — done (evidence: lane-static, 2026-10-29). (S01): encode the decision that a
   standalone fractional constant takes solc's mobile type with truncation,
   also as an ABI argument, in `Solidity/Language/FixedPoint/Literals.lean`
   (the merged model still refuses `abi.encode(0.1)` as solc does).
6. **Source cost rule for stipend payments** (S02 and payment
   preparation): define the compiler-independent rule and its examples.
7. **Bridge decoder agreement** (byte encoding): once the Lean
   environment allows the Mathlib cache hosts (`lakecache.blob.core.windows.net`,
   `mathlib4.lean-cache.cloud`), add a `Bridge/` adapter that runs the vendored
   EVMYulLean `decode`/`D_J` against `Solidity/Backend`; until then agreement
   rests on the generated vectors in `Solidity/Backend/EvmVectors.lean`.
   The same applies to the precompiles (lane decision, 2026-10-29): the Bridge
   adapter checks `Solidity/Precompiles/` against the vendored EVMYulLean gas
   rows and `IDENTITY` by proof; MODEXP and 0x0b–0x11/0x100 are B01 re-pin
   obligations; until then the record is the reading-based table in
   [precompiles.md](feature-work/precompiles.md).

## Done when

Completion requires **all** of the following on one integrated revision:

- Every approved in-profile source form and feature combination is accepted and
  compilable, with no implementation/proof gap disguised as an exclusion. Every
  `model` row is `present`; every `abstract` row is implemented under its stated,
  approved environment. An inventory status alone is not proof.
- The whole-pipeline composition exposes kernel-checked public source-to-executable-bytecode theorems,
  coverage proofs and nontrivial witnesses for the full profile, with only
  approved environment/resource/cryptographic premises. Parsing, resolution,
  lowering, assembly and the actual EVM bridge are included.
- No residual `inFrag`/memory-only/static-copy/signature/finite-fuel restriction
  narrows the public theorem. No premise assumes the source safety/correctness
  property being claimed, and success/failure observations cannot be erased.
- Every new rule is sound and the calculus transfer carries verified source specifications to
  compiled contract executions. Approved proof-search exclusions do not become
  compiler exclusions or excuses for missing preservation proofs.
- All integrated kernel/trust/build gates pass, the TestSuite has zero pending,
  and the upstream corpus has zero unexplained broken or blocked in-profile
  rows. Every manifest row is `model` or approved `abstract`; only
  invalid-upstream rows carry a ledger justification. Finite oracle agreement
  is never a theorem.
- The optimizer (O01–O05) is inside the public theorem, and `solc_validated`
  (T07) is kernel-checked with the T08 corpus run published.
- The trusted surface (A01) is published with its size and re-checked by an
  independent kernel (A04); U01's per-function budgets hold in both modes, and
  the modes agree; `docs/trust.md` is published.
- All child groups, review findings and scope questions are closed, with the
  revision, commands, theorem names, assumptions and measured resource costs
  published. A timeout or an unfinished proof keeps the roadmap open.

## Relationship to existing work

The 19 source/model, automation and test groups map to wave 0 (baseline/hooks), the source areas of waves 1–2 (source gaps), the compiler areas of waves 3–5 (backend
work), and calculus transfer, differential testing and the SolKey re-pin (rules, tests and SolKey). The final rerun belongs to
proof reproduction and the final audit and does not provide a weaker alternative completion condition.

The ten earlier cloud snapshots and the
[2026-10-28 integration](feature-work/cloud-integration-20261028.md) are inputs
to the initial audit, not evidence that the corresponding full-profile theorem
already exists. [compiler-verification.md](compiler-verification.md) records the
current fragment theorem; [assurance.md](assurance.md) records its trust and
representation premises; [solc-validation.md](solc-validation.md) distinguishes
external compiler tests from proofs.

## Historical baseline (2026-10-28)

Preserved evidence from the earlier coverage plan; not a fresh measurement of
the current checkout and not a completion verdict for this roadmap.

The retained baseline starts at `f4dee4a29c2e208b36db4a4161a4723c735cd775`.
All ten collected cloud snapshots are ancestors; unmerged work is excluded.
The combined 9,660-fixture report has **4,135 working, 196 broken, 5,329 blocked**.
Its 1,662 Lean-runtime fixtures have **657 working, 196 broken, 809 blocked**.
The 3,478 pinned-solc diagnostic agreements are reference evidence, not Lean
coverage. Every input, required source mode, completed observation and resource
block is retained in the [new evidence](../tests/upstream/baseline-20261028/README.md).
The immutable bulk report and 22 isolated follower reports remain separate.

The inventory currently has 212 rows: 13 present, 160 partial, one missing,
38 not applicable. The new diagnostic index provides reviewed boundaries for
76 partial rows and explicitly leaves 84 needing feature-specific attribution.
It does not promote statuses or infer completeness from absent fixtures. The
manifest/schema is unchanged; generated inventory files remain reproducible.

The cold `./run-lean.sh` attempt reached its initial 90-minute wall bound
(exit 124) at 546/685 default targets, with `FunctionTypes.lean` active.
Kernel cgroup peak was 8,195,923,968 bytes (7.633 GiB), with zero OOM events.
The default/TestSuite/frozen-sort combined gate remains blocked; warm timing
is unrun because cold completion is not established. Partial cold
artifacts and the restored original cache remain on this VM. This baseline
is diagnostic evidence, not a universal semantics or lowering-equivalence proof.

The [feature-attribution follow-up](../tests/upstream/baseline-20261028/attribution/README.md)
assesses all 84 IDs left unresolved by the original attribution: 59 have explicit
source/documented limits, and 25 retain feature-specific missing-evidence
questions. Ten rows link directly to exact fresh fixture/variant gaps. The
original 76/84 index remains historical evidence, and the supplement does not
claim universal semantic attribution or change any manifest status. The cold
stop and unrun warm measurement above remain unchanged.

The [bounded discriminator matrix](../tests/upstream/baseline-20261028/probes/README.md)
adds actual pinned-compiler/provenance/source-reader controls for those40 questions.
It preserves the original corpus and distinguishes source emission from native
typed admission/proofs/replay, which remain blocked after a single bounded API
refresh stopped124. No feature status or profile decision changed.

The [native diagnostic follow-up](../tests/upstream/baseline-20261028/native-cache/README.md)
establishes production typed-import/replay observations through the reusable
narrow adapter, without another build. The combined preflight evidence conflates it
with the stale proof-search branch. Named refusals and existing proof/model
limits remain separate from finite successful controls; the inventory is not
promoted. The precise remaining native capability is nonzero-payment entry
validation; the old cold stop and warm-unrun remain unchanged.

## Roadmap documentation review (2026-10-28)

Separate read-only finder and skeptic reviews, without the Lean server,
support the documented constraints: proof checkpoints within batched VM assignments, implementation ownership for independent source semantics,
acyclic within-wave dependencies, source-state definitions before semantics,
a proof requirement specific to implementation groups, and the explicit
resource-prefix theorem. The dated baseline remains historical evidence.

Documentation validation checks group IDs/counts, prerequisite references,
relative paths and heading anchors. The whole-repository `check-doc-paths.sh`
baseline reports 46 existing missing references in external/vendor citations
and archived generated validation records; these are separate from this
roadmap's Markdown links. This is a documentation change: no compiler or proof
has been implemented or newly verified by it, and no VM has been launched.
