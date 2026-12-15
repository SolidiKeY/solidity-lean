# Solidity scope and syntax subset

This audit classifies the Solidity language at **0.8.38**, the latest stable
release returned by GitHub on 2026-10-25. It pins
[`argotorg/solidity` at `1835d247de183f23e7b0e2bc4a50732af525b77c`](https://github.com/argotorg/solidity/tree/1835d247de183f23e7b0e2bc4a50732af525b77c).
The historical `ethereum/solidity` repository redirects to this repository.
This is a versioned language inventory and a scope contract, settled by the
[user decisions](#user-decisions-2026-10-29), with
an inspection assessment of existing implementation support. It does not
assert that every target feature already imports, executes, or proves correctly.

## Compiler completion target

The user-requested endpoint is a complete, optimizing compiler with
kernel-checked proofs for **every** feature: since the
[full-scope decision](#full-scope-decision-2026-11-04) there are no language
exclusions. The
[full compiler roadmap](coverage-plan.md) owns implementation groups, source
semantics, admission/lowering coverage, backend/EVM proofs and composition.
Existing `partial`/`missing` statuses, shape refusals and proof limits are work
to finish, not permission to narrow the target. No new exclusion or
assumption is introduced by scheduling a group.

## Full-scope decision (2026-11-04)

The user-requested target scope is everything, with an optimizer and with
proofs that solc's EVM output behaves like this semantics. This **withdraws all 30 exclusions**
confirmed by Profile Q1 and the refusals of YQ2 and YQ7 below. The implementation
scope and proposed decisions D1–D6
(compiler-dependent values read the compiled artifact, exact gas, solc's
physical layout, non-memory-safe assembly, the premises that stay, the
optimizer's correctness relation) and the parallel lanes are in
[full-scope.md](feature-work/full-scope.md). The manifest and `Unmodelled`
keep reporting actual admission until each group lands; a row still marked
`exclude` is open work, not a boundary.

## Artifacts and separate lists

| Artifact | Purpose |
|---|---|
| [Feature inventory](solidity-feature-inventory.md) | Every classified feature, its syntax, scope, current support, requirement/reason, and upstream/local evidence. |
| [Feature manifest](solidity-features.json) | Machine-readable authority for feature families, source pin, Git blob IDs and SHA-256 hashes of inspected upstream files. |
| [Upstream coverage ledger](solidity-upstream-inventory.json) | 783 source symbols mapped explicitly to feature families, including assembly features excluded as a group. |
| `Solidity/Language/Features.lean` | Generated, dependency-free Lean catalog (features, scope, requirement text), structured diagnostics and subset interface. |
| `Solidity/Language/FeatureInfo.lean` | Generated leaf: each feature's inspection record (`Feature.info`), the status lists and the consistency theorems. |
| `scripts/solidity-feature-audit.py` | Regeneration, metadata validation, source-drift and symbol-coverage checks. |

The Lean API (`Solidity.Language`): `Feature.all`, `Feature.scope`,
`Feature.requirement`; the scope lists `modelFeatures`, `abstractFeatures`,
`targetFeatures`; `requirements`; in `Language/FeatureInfo.lean`,
`Feature.info` and the status lists `presentFeatures`, `partialFeatures`,
`missingFeatures`;
`outsideScope : List Unmodelled` with `Unmodelled.reason`/`errorName`; and
`rejectedByUpstream`.

Each `FeatureInfo` stores category, source spelling, scope, current status,
required semantics, upstream source references, and local evidence paths.
`Scope.model` is intended source-level functional behavior;
`Scope.abstract` needs an explicit environment, oracle, or observation profile;
`Scope.exclude` is deliberately outside this profile;
`Scope.upstream` is removed/reserved/invalid syntax or upstream-incomplete
functionality. The last category must not be diagnosed as a Lean modeling gap.

The manifest's current statuses are `present`, `partial`, `missing`, and
`notApplicable`. Lean spells `partial` as `Current.limited`, because
`partial` is a Lean keyword. `present` records implementation evidence for a
narrow feature, not a solc-equivalence theorem. `partial` includes restricted
shapes, conditional entry assumptions, and incomplete proof automation.
Do not use either status as a universal admission rule. Scope and current
support are deliberately independent.

The existing importer's `Gap.excluded` also covers representation limits,
including recursive struct shapes. Those are in-scope implementation work in
this catalog. `Unmodelled` records the deliberate observation/profile boundary;
it is not a mechanical renaming of legacy importer statuses.

## User decisions (2026-10-29)

**User decision (2026-10-29):** the user's scope decisions on the open
questions of the [profile and pins](feature-work/roadmap-g00-scope.md#open-scope-questions),
the [interface specification](feature-work/roadmap-g01-interfaces.md#open-scope-questions)
and the [restriction audit](feature-work/roadmap-g04-restrictions.md#6-open-scope-questions).
A question label names its document: Profile (profile and pins), Interfaces
(interface specification), Restrictions (restriction audit), and in the second
round Ledger (obligation ledger), Frontend (frontend specification) and EVM
(EVM specification), each with that document's question number. The four Profile rows the
[feature manifest](solidity-features.json) cites keep the manifest's label,
which `scripts/solidity-feature-audit.py` matches in these tables.
These decisions close no proof obligation. The requirements below apply to
the pins, the manifest and the interface-specification statements.

| Question | Decision |
|---|---|
| G00 Q1 — the 30 recorded exclusions | Superseded by the [full-scope decision](#full-scope-decision-2026-11-04). Originally: all 30 confirmed as approved exclusions (for example assembly/Yul, gas, `delegatecall`, low-level calls, selfdestruct, salted creation, raw code, physical layout, logs, extra block/transaction fields). |
| G00 Q2 — premises of the 23 `abstract` rows | Approved: opaque hashes and `ecrecover`, and `msg`/`block`/`this`/balance values as universally quantified inputs. Not approved: `worldAssumptions` and the payment-acceptance boolean, which must be replaced or proposed again. The no-callback reading must become a proved special case (not yet proved; Interfaces Q4). The remaining abstract rows follow Interfaces Q4 and Q8. |
| Profile Q3 — EVM fork | Osaka, for the pinned semantics and the compiled bytecode. |
| Profile Q4 — settings | Revised in the second round below: solc's two pipelines only. The frozen profile is solc 0.8.38; 0.8.34 fixtures are SolKey compatibility checks only. |
| Profile Q5 — `creationCode`/`runtimeCode` | The bytes this compiler produces, read from the interface specification's whole-input `Artifact` table, which the source semantics takes as a parameter. |
| G00 Q6 — fixed-point types | Full fixed-point support, beyond the acceptance boundary of pinned solc. |
| Interfaces Q1 — source resources | Idealized source: unbounded fuel and recursion. |
| Interfaces Q2 — fixed EVM limits | Resource exhaustion is a failure the source allows (see the follow-up rows below), not an observation; internal calls keep their frames in memory, so recursion depth is bounded only by gas. The code-size limits (EIP-170, EIP-3860) are a recorded idealization: the theorem assumes any code size deploys. |
| Interfaces Q3 / Restrictions Q1 — hash collisions | A per-run premise that the preimages hashed by the execution prefix do not collide, plus a random-oracle lemma bounding the probability of a collision (about q²/2²⁵⁷ for q hashes). Global injectivity stays forbidden. |
| Interfaces Q4 — environment | History-dependent callee strategies with unbounded reentrancy; the no-callback reading (`transferSemantics`) is a special case, not a premise; address 0 having no code stays an assumption. Sender funds and precompile addresses: see the follow-up rows below. |
| Interfaces Q5 — observation | The full `Event` list with exact ABI and revert bytes, `Panic` codes included. |
| Interfaces Q6 — state transfer | The public theorem exports `decode : EvmWorld → Option IntrinsicWorld`. |
| Interfaces Q7 — gas and the environment | Over-approximation: callee answers range over all outcomes regardless of forwarded gas. |
| Interfaces Q8 — system boundary | The whole input, every contract and linked library, is the compiled system. |
| Restrictions Q2 — storage aliases after `pop`/`delete` | In profile, with solc's slot behaviour (compiled by the storage-access area). |
| Restrictions Q3 — payment acceptance | Any outcome: an untyped recipient may accept or refuse each payment, depending on history; typed recipients run their own code (the EVM call and transaction bridge). |
| Follow-up — nested-frame failures | Any external call frame may fail with a revert its caller sees, after which the caller continues: this covers the 1024 call-depth limit and our own code running out of forwarded gas inside a callback. |
| Follow-up — gas exhaustion | Any transaction may revert from gas exhaustion, and the session continues with the next one. |
| Follow-up — sender funds | `msg.value` is bounded by the sender's ledger balance; a transaction the sender cannot afford is invalid and never executes. |
| Follow-up — precompile addresses | Calls to the Osaka precompiles behave as their EVM definitions (the crypto ones through the approved fixed functions), never as environment code. |

Requirements of these decisions:

- **Contracts (interface specification).** Revise `Solidity/Roadmap/Contracts.lean`
  before the interface specification counts as frozen: a per-run hash premise and the `decode` export in
  `PublicCorrectness`, the `Artifact` table as a source-semantics parameter
  (with the gates-and-controls non-circularity whitelist explaining why a compiler-output
  parameter is not circular), code size dropped from the `EvmSpec`
  resources, and the "open question" wording removed.
- **Pins (profile, frontend and EVM specifications).** Re-pin the bridge (the hand-written vector scripts
  are re-pinned: [roadmap-g06-osaka.md](feature-work/roadmap-g06-osaka.md)) from
  Cancun to Osaka, modulo EIP-170/EIP-3860, EIP-7825 and the block gas limit
  as recorded; resolve the profile document's
  disagreements 5 (reference-EVM versions) and 6 (`validateSettings` rejects
  `libraries`, while Interfaces Q8 puts linked libraries in the system; settled
  below as an empty link map).
- **Manifest.** `fixedPoint` is still scoped `upstream`. Full support needs
  a manifest change, owners and a reference semantics beyond solc 0.8.38;
  the 174 in-profile count changes with it.
- **Resources in the contracts.** The follow-up rows replace "exhaustion
  ends a finite prefix" for gas and call depth: the interface specification's source semantics must
  let any external frame and any transaction fail, and `Lang.Res` must stop
  ending a session at gas exhaustion.
- **Readings.** Opaque hashes are a fixed parameter instantiated by keccak,
  not an environment input; `this` comes from deployment and the own
  balance follows the ledger. "solc's slot behaviour" for dangling aliases
  fixes the logical alias semantics, not solc's physical packing, which
  stays unobservable.

### Second round (2026-10-29)

**User decision (2026-10-29):** the user's decisions on the first-wave
batch questions (obligation ledger, frontend and EVM specifications, the hash
bound and the fixed-point design), including the revision to Profile Q4. The question texts are in those groups'
documents.

| Question | Decision |
|---|---|
| G00 Q4 (revised) / Frontend Q2 — settings | solc's two pipelines only: the legacy order with the pragma's ABI coder (v1 or v2), and the via-IR order with coder v2. The other six `EvalOrder` flag combinations are not in the profile. |
| EVM Q2 — Osaka gas caps | EIP-7825's per-transaction cap and the block gas limit are a recorded idealization, like EIP-170/EIP-3860; this refines "Follow-up — gas exhaustion" above, which still holds for a gas limit chosen too low. |
| EVM Q1 — forced ether | The environment may credit the system's balance (block beneficiary, a foreign `SELFDESTRUCT`, withdrawals) between transactions and during environment frames; the ledger records these credits and the source lets the own balance grow. |
| EVM Q3 — stipend payments to our own instances | A compiler-independent source cost rule decides which `receive`/fallback bodies fit the 2300-gas stipend; the source fails the payment otherwise, and the compiler is proved to fit every body the rule admits. The rule assumes cold (EIP-2929) access costs, and for a body it does not admit the compiled payment must fail too (compiler-enforced), so the two sides agree. This is a carve-out: gas stays an unobserved quantity (Profile Q1), and for these payments the rule, not "Follow-up — nested-frame failures", decides the outcome; Interfaces Q7 concerns environment callees only. |
| Hash regions | The per-run premise extends to hashed regions: no region of length at most L based at a hashed slot overlaps another such region or any root region, with a probability lemma of about q²·L/2²⁵⁶. |
| Ledger Q1 — shared compiler foundation | Shared-foundation child packages ahead of wave 3 (frozen slot, state and statement interfaces under the unified compiler interface); the work-package manifest and the VM table grow accordingly. |
| Frontend Q1 — library addresses | Only an empty link map is admitted: the session deploys and links every library itself; a pre-assigned map is refused. |
| Fixed point — `*` and `/` | The exact product or quotient, truncated. |
| Fixed point — implicit conversions | Only range-contained pairs; lossy pairs need an explicit conversion. |
| Fixed point — explicit conversions out of range | Wrap at run time; an out-of-range constant is a compile error. |
| Fixed point — rounding | Toward zero. |
| Fixed point — shifts | As solc: its type checker admits them but reaches an internal assertion, so no such program compiles; treated as rejected, which narrows Profile Q6. |
| Fixed point — unary minus on `ufixed` | Accepted as solc's type checker does: `Panic(0x11)` unless the operand is 0; wraps in `unchecked`. |
| Fixed point — `++`/`--` | Add or subtract the value 1. |
| Fixed point — explicit fixed/integer and `bytesM` conversions | Integers by value; `bytesM` by bit pattern. |
| Fixed point — fractional constant on the left (`0.5 * x`) | Refused, as solc's type checker does (lane decision, 2026-10-29). |
| Fixed point — standalone fractional constants | Take solc's mobile type with truncation, also as ABI arguments (where solc refuses `abi.encode(0.1)`) (lane decision, 2026-10-29). |

Requirements of the second round:

- **Contracts (interface specification).** Settings over the two pipelines only; the gas-cap
  idealization; environment credits in the ledger; the stipend rule; the
  hash-region premise next to the per-run hash premise in `PublicCorrectness`.
- **Frontend (frontend specification).** `validateSettings` admits only an empty link map; the
  session deploys and links libraries (resolves the profile document's disagreement 6).
- **Hash bound.** The region predicate and its counting bound.
- **Roadmap (obligation ledger).** The shared-foundation child packages under
  the unified compiler interface, added to
  the work-package manifest and the VM table.
- **Fixed point.** The reference semantics encode the answers above.

## What belongs in the model

The target includes lexical forms and compile-time values; file/import
resolution; contracts, interfaces, libraries, inheritance and overrides;
functions, constructors, modifiers and repeated placeholders; visibility,
mutability, constants, immutables and getters; structs, enums, value types,
using directives and operator aliases; all legal primitive/aggregate/function
types and data locations; expressions, assignments, conversions, allocation,
tuples, slices, control flow, loops, return, exceptions and argument effects.
The inventory separates ABI encoding/decoding, hashes, typed calls,
reentrancy, reference/copy behavior, storage updates and lifetime semantics.

Solidity arithmetic, bounds, type rules, reference identity and rollback
remain necessary even without an EVM. In particular:

- Track width and signedness at intermediate operations, including nested
  type positions. Fold rational constants exactly. Checked and unchecked
  modes differ locally; division by zero and invalid indexing still fail.
- Preserve short-circuit evaluation, ternary laziness, tuple captures,
  modifier continuations, and evaluation of every `require` argument.
  Record legacy/via-IR selection where the compiler permits different order.
- Distinguish logical storage references, fresh memory copies, memory aliases
  and immutable typed calldata views. Preserve mappings through deletion,
  array reuse and dangling-reference restrictions under the selected profile.
- Distinguish a callee revert from argument evaluation and return decoding
  failures in its caller. State exact panic/revert-byte coverage and what the
  calculus can observe, separately from what the interpreter computes.

**Transient values are an implementation task, not inherently an exclusion.**
A separate logical store can reset at transaction end, persist across
reentrant frames and roll back at failing calls. Physical transient slot
access and gas are X06 and X03 work. The current importer/interpreter has no
complete transient-store implementation; accepting its AST as ordinary
persistent state would be unsound.

Likewise `erc7201` can evaluate the namespace formula on runtime strings and
fold constant inputs without exposing physical storage. `type(C).name`, interface IDs, function selectors
and function addresses are source-level metadata. Internal functions and
statically resolved library functions can be lowered without machine code.
Static `type(C).creationCode` and `type(C).runtimeCode` constants are admitted
only with matching compiler/source/settings artifact inputs (to be replaced by
this compiler's artifact table, [Profile Q5](#user-decisions-2026-10-29)); they do not
provide deployed-account code observations or arbitrary bytecode execution
([artifact boundary](feature-work/source-admission.md)).
The typed contract-world API and restricted factory/library source commands
provide creation, creation catches and linked caller-storage execution
([supported fragments and limits](feature-work/contract-world.md)). General
world-aware `solc_import` statements remain missing. Salt-based deployment
is X05 work.

## What requires explicit abstraction

The environment supplies caller, payment, contract identity, balance and
timestamp; chain guarantees are premises (the list is
[semantic-gaps.md](semantic-gaps.md), "Chain facts, as premises"). Arbitrary typed external calls
need a call relation, typed responses, success/failure, payment rollback and
a stated callback interpretation. Linked external library calls additionally
need caller-storage execution context. Source `view` is not by itself a
proof about arbitrary external code.

Cryptographic operations need an explicit interpretation. Selectors can
collide; hashes and packed encodings cannot be assumed injective. Existing
Keccak implementation and opaque/externally interpreted cryptographic
functions must retain their actual trust boundaries.

Payment-only empty-data calls and `send`/`transfer` have existing abstractions.
Their use does not admit arbitrary byte-oriented calls or establish exact
gas/stipend behavior. A no-callback interpretation is today a selected premise,
not an EVM theorem; [Profile Q2](#user-decisions-2026-10-29) requires it to become
a proved special case. Resource fuel, bounded call expansion and mathematical
divergence are distinct from real EVM gas and stack exhaustion.

## Former exclusions, reopened (2026-11-04)

These families were outside the profile until the
[full-scope decision](#full-scope-decision-2026-11-04); each is now work owned
by a group in [full-scope.md](feature-work/full-scope.md). Until it lands,
admission still refuses it with the diagnostic below.

`Unmodelled` has finite constructors, including a typed `blockField` payload.
`BlockField` lists coinbase, difficulty, prevrandao, number, gaslimit, chainid,
basefee, blobbasefee and slotnum; timestamp is already modeled and cannot
accidentally be included in that constructor.

- General inline assembly/Yul, including memory-safe flags and every listed
  Yul opcode. The separately recognized whole-buffer revert idiom is an
  explicit exception, validated by shape and declaration identity.
  Reopened by VY1–VY5 and X07.
- `gasleft`, gas options, exact gas forwarding/stipends/refunds and real
  machine resource limits (X03).
- Raw `msg.data`/`msg.sig`, byte-oriented fallback dispatch/output, arbitrary
  low-level call/return bytes, `delegatecall` and low-level `staticcall`.
  Typed calldata slices and caught revert bytes are separate supported
  targets (X04).
- `selfdestruct`, `create2` salt/address rules, address code/codehash,
  arbitrary creation/runtime bytecode execution, physical storage/transient
  slots and packing,
  custom `layout at`, and raw memory addresses/layout (X05, X06).
- Observable logs, topics, event ordering and log gas (X07).
- The listed extra block fields, block/blob hashes, `tx.origin` and
  `tx.gasprice` (X02). `block.slotnum` is Amsterdam-gated; historical
  difficulty/prevrandao interpretation is fork-dependent.

Diagnostics are stable structured names such as `solidity.inlineAssembly`,
`solidity.rawCalldata`, and `solidity.blockField.number`, with the exact
one-line reason stored in the manifest and returned by `Unmodelled.reason`.
The Lean theorems `Unmodelled.excluded` and `Feature.exclusion_complete`
(`Language/FeatureInfo.lean`) prove that every diagnostic denotes an excluded feature and every excluded
feature has a diagnostic; X01 shrinks the type as the families land. `Feature.all_complete` proves the list enumerates
the feature type.

## A subset of actual Solidity syntax

The full syntax belongs to solc. Do not create a toy recursive tree and call
it a complete Solidity AST. The catalog instead supplies
`ProfileSyntax Syntax uses`, the ASTs whose used features are all
`inProfile` (`WithinProfile`).

The solc importer's admission scan (`Frontend/SolcJson/Admission.lean`,
`ScopeScan` in `Frontend/Source.lean`;
[feature-work/source-admission.md](feature-work/source-admission.md)) is that
extractor: a successful scan certifies its feature list is within the profile
(`ScopeScan.within`). It must traverse initializers, inherited bodies,
modifier bodies/arguments, callees, function-valued dispatch, ABI/error/event
arguments and call options. It must resolve builtin identities and respect
shadowing, rather than matching only names. Unknown nodes must fail closed.
Composite nodes need several features: `{value:...,gas:...}` includes both
`valueOption` and excluded `gasOption`; a byte-oriented fallback includes
excluded raw input/output even though a fallback declaration exists.

Extraction also depends on the declared observations. An `emit` uses
`emitStatement` and its argument features; a property that observes logs
additionally requires excluded `eventLog`. A verified canonical rethrow uses
`canonicalRethrow`; every other assembly block requires `inlineAssembly`.
The many-to-many coverage ledger cannot be used directly as this extractor.

Completeness of that extractor and lowering correctness are separate proof
obligations, not proved.

## Coverage, provenance and maintenance

The source audit crosses the ANTLR parser/lexer with the compiler's C++
parser, AST classes, token table, type categories, builtin function kinds,
global names and native members. It also reads the type/syntax checkers,
global-variable documentation and release changelog. Source SHA-256 hashes
and verified Git blob IDs in the manifest make the exact 19-file inspected
corpus reproducible.

The coverage ledger maps every extracted symbol (parser rules, lexer rules,
AST classes, tokens, type categories, builtins, globals, native members, Yul
builtins) to feature families. Symbols can map to several features; shared
punctuation is a coverage index, not an admission algorithm. Semantic
requirements are additionally enumerated by hand.

ANTLR and AST presence do not establish accepted Solidity: `>>>`, `years`,
`throw`, old aliases and reserved words remain represented in some tables.
Conversely modifier `_ ;` is recognized by the C++ parser despite its absence
from the ANTLR statement alternatives. Concrete modifier bodies must contain
at least one placeholder, and placeholders cannot appear inside `unchecked`;
conditional placeholders can still skip execution dynamically. Fixed-point syntax remains upstream
incomplete; [Profile Q6](#user-decisions-2026-10-29) asks for full support. The removed Generic Solidity prototype is not part of this audit's
mainstream language. Compiler CLI/JSON protocols, optimizer passes, SMTChecker,
debuggers, code generation, linking tools and metadata packaging are compiler
products, not additional executable Solidity syntax; their selected settings
remain relevant provenance where they affect accepted input or behavior.

This establishes explicit coverage of these pinned source surfaces and a
semantic checklist. It is not a mechanically proved completeness theorem
over all compiler behavior, historical versions or future language changes.

```sh
# Regenerate the Lean catalog and readable inventory after editing the manifest.
python3 scripts/solidity-feature-audit.py

# Check generated files, metadata, local evidence paths and classification IDs.
python3 scripts/solidity-feature-audit.py --check

# Also compare exact source hashes and every extracted symbol against a checkout.
python3 scripts/solidity-feature-audit.py --check --upstream /path/to/solidity

# Check the Lean definitions and metadata consistency theorems independently.
lake env lean Solidity/Language/Features.lean
lake env lean Solidity/Language/FeatureInfo.lean
```

An upstream hash/symbol change requires a new review and explicit ledger
updates; the checker never assigns newly discovered syntax a default scope.
The normal CI check verifies generated-file consistency without downloading
upstream sources.


## Inline assembly decisions (2026-10-31)

The human approval “Approve these choices for all five lanes” covers YQ1–YQ7.
These decisions authorize implementation; they do not establish admission
or discharge dependency gates.

- YQ1: tiers A–C through lanes VY1–VY5 are authorized.
- YQ2: refuse gas/msize/pc and own-code codesize/codecopy at admission.
- YQ3: allow nondeterministic allocation addresses satisfying documented
  layout; prove refinement and explicitly amend the interface specification's
  allocation contract.
- YQ4: preserve dirty high bits as solc does in each pipeline; record differences.
- YQ5: Yul calculus rules are Lean-only, marked in the rule map.
- YQ6: expose both Yul logs and Solidity emit as observations; amend the
  interface specification.
- YQ7: refuse non-memory-safe blocks; preserve the pre-existing canonical
  whole-buffer rethrow exception.

VY2 preparation is recorded in
[inline-assembly-vy2.md](feature-work/inline-assembly-vy2.md).
The current manifest reports actual admission. Reopening a row requires
reviewed implementation and evidence; compiler-dependent observations and
fork exclusions remain in force.
## Inline assembly decisions (2026-10-31)

The human's launch request reopens assembly through tiers A–C for lanes
VY1–VY5. The human approval covers this question:

> For all five assembly lanes, approve these proposed semantics: refuse gas/msize/pc and own-code inspection; allow nondeterministic valid allocation addresses with a refinement theorem; preserve dirty high bits as solc does in each pipeline; mark Yul calculus rules as Lean-only; expose both Yul logs and Solidity emit as observations; and refuse non-memory-safe assembly blocks? Your request covers reopening assembly through tiers A–C.

Exact human approval:

> Approve these choices for all five lanes

- YQ1: authorize tiers A–C through all five lanes.
- YQ2: keep gas/msize/pc and own-code codesize/codecopy refused at admission.
- YQ3: nondeterministic allocation addresses satisfying documented layout;
  prove refinement and amend the interface specification's contract explicitly.
- YQ4: preserve dirty high bits according to solc in each pipeline; record
  pipeline differences rather than silently cleaning or refusing them.
- YQ5: accept Lean-only Yul rules, explicitly marked in the rule map.
- YQ6: expose Yul logs and Solidity emit together as observations; amend the
  interface specification.
- YQ7: refuse non-memory-safe blocks. Preserve the existing canonical rethrow
  behavior as the documented pre-existing exception.

YQ2 and YQ7 are superseded by the
[full-scope decision](#full-scope-decision-2026-11-04) (X07, decisions D1 and
D4). These are implementation directions, not evidence of implemented support. The
current manifest continues to report actual admission; affected exclusion rows
are reopened only by reviewed implementation with its evidence and decision
reference. Dependency gates, ownership and validation still apply. The human's 2026-10-31
authorization permits inspection and serial integration of completed Codex
Cloud VM, worktree and branch work into `origin/master` after the existing
reviews and validation; the original launch request alone authorized neither
merging nor pushing this batch. Integration authorization establishes no assembly implementation
as complete.

VY5's [composition backfill](feature-work/inline-assembly-vy5.md)
changes no admission, observations, feature status, proof budget or prerequisite.

### VY5 human amendments relayed 2026-11-02

Resources (verbatim): **“Free disk + 4 GiB reserve”**. The human permits
removal of VY5-owned stopped containers/regenerable duplicate data; latest sealed
handoff and all commits remain preserved. RAM reserve is4GiB; hard12GiB cap and
no-swap remain. Disk headroom is assessed after cleanup, without single-MB holds.

Optimized-rethrow journal contract (verbatim): **“Per-pipeline”**. Implement a
reviewed pinned compiler-aware per-pipeline trace contract and validate fresh:
optimized viaIR omits reverted persistent99/8 stores; record the difference,
consistent with YQ4. This does not waive bytes/world/log/memory/rollback checks,
approve compiler-dependent source observations or prove interface-specification
or compiler adequacy.
Original strict report/validator and failed exits remain immutable. See
`tests/yul-composition/rethrow-trace-contract.json` and the VY5 lane handoff.
VY5-DISK1 is resolved by the resources decision above; no filesystem growth/migration requested.

### Per-pipeline continuation: LIB1 and unchecked-add (2026-11-02)

The human decision **“Per-pipeline”** above, as relayed, also answers
LIB1/library-viaIR-error-1834 and unchecked-add. Approved unchecked-add
expectations are legacy512 and viaIR0; LIB1 requires a reviewed per-pipeline
library-codegen contract and fresh validation. VY1 owns both implementations.
VY5 depends on their exact committed results, without duplicate ownership,
re-asked decisions, assumed package availability or a claim that these gates
passed. Committed producer evidence is required; the human choice is settled.
Earlier unanswered wording is superseded. Other original
decisions/gates remain unchanged.

## Automation lane decisions (2026-10-31)

The 2026-10-31 approval of the after-roadmap automation lanes has these exact
answers:

| ID | Exact human answer |
|---|---|
| AQ1 | "Yes, start both lanes" |
| AQ2 | "Yes, keep unrolling and warn" |

AQ1 authorizes VA1 and VA2. AQ2 keeps unrolling unannotated literal-bounded
loops and adds a warning naming the loop, with no new option. These answers
close no proof obligation and grant no broader scope. Decisions c, c-prime,
d, e3′ and e3″ remain in force: undecidable or unprovable
classes remain unknown; exact validity and hash premises remain unchanged.

## Automation lane approvals (2026-10-31)

The exact human approvals for batch `solidity-automation-20261031` are:

- AQ1 (start M7-next and the M8 leftovers): "Yes, start both lanes".
- AQ2 (keep literal-loop unrolling and warn): "Yes, keep unrolling and warn".

This authorizes VA1 AU01/AU02 and VA2 AU03/AU04 in isolated checkouts.
VA1 owns Decision theorem/coverage/residue, AU02 pipelines, Decision example
splits and M7-next documentation. It does not authorize AU05/AU06, compiler
work, publication, pushing or merging. Decisions c, c′, d, e3′ and e3″ and
the existing validity/hash premises remain unchanged. This approval record
is setup evidence, not an implementation or validation claim.


## VA1-Q1: human-authorized boundary revision (2026-11-01)

Original AU02 requirement, retained for provenance: unconditional
`Fml.Covered ⊆ Fml.inTarget` on program-free leaves. The retained kernel
counterexample is committed at `8bbd5606e55f6ceadcbe611c2475370466d88ae9`.

The approved boundary revision answers this question, asked in coordinator
session `01a19286`:

> VA1 kernel-checked a counterexample to the requested unconditional Covered implies inTarget inclusion. May it replace that false requirement with a precise certified boundary and retained counterexample, leaving both predicates unchanged? Independent work is already progressing.

Exact direct human answer:

> Authorize the certified boundary revision

QuestionItemId:
`["request_user_input_async","call_4a12e56cd98f422e8a2aec9a4282ef73",0]`.
Durable original-batch receipt on the coordinator host:
`decisions/20261101-approved-va1-decision/human-decision.json`.
The record rests on the direct human receipt; the coordinator-host path is
not claimed to be a local VM artifact.

This supersedes only the false unconditional inclusion obligation. The revised
obligation is a precisely stated, kernel-proved supported boundary, with explicit
quantifiers/signatures, inhabited positive and negative controls, public
proof/axiom reports, the exact supported class and what remains outside it.
Both `Covered` and `inTarget` definitions remain byte-for-byte unchanged.
The old inclusion is not presented as proved under a vacuous/circular or
stronger precondition. No semantic/default/test/refusal/profile/pin/observation
or budget change, new axiom or unfinished proof is authorized. Every other
AU01/AU02/backfill/full-validation obligation remains. Earlier decisions,
checkpoints, failures and seals are preserved; publication is not authorized.


### VA1-Q2 performance-only authorization

VA1-Q2, the human decision relayed verbatim on 2026-11-02: "VA1 splits it".

This resolves only VA1-Q2's ownership hold for a narrow performance-only split
of TypeExamples and necessary registrations. Statements, observations and all
proof/resource/test budgets must be preserved. It does not authorize a semantic
repair, changed expectations, new premise/exclusion, compiler-lane expansion,
push/merge/publication, or changes to the original full-goal requirements.
AQ1/AQ2 and the approved VA1-Q1 boundary revision remain as recorded above.
No VM/branch/goal identity is changed by this authorization.


### VA1 registry scheduling update — 2026-11-02

VA1 has sole writing ownership of Calculus files for AU01, then AU02. AU05
is additionally assigned after AU02, conditional
on verified integration of VA2 ae1a1d56 and rebasing onto master. The announced master
is a3205e6a1a1be1471fa0dc91688eca032d8acd85; fetch/ancestry/code verification is required.
AU05 must use actual master Hash code and copy-recovery's SS-CP5-HASHED typed premise.
AU03/AU04, the EVM primitive bridge's keccak hashed-layout item and SS-CP5-HASHED production are not reassigned. Before each new item,
fetch origin master and reuse actual ready deliveries. This records queue ownership,
not an exclusion, premise, profile or semantic change. AQ1/AQ2, Q1's certified-boundary
revision and VA1-Q2's exact “VA1 splits it” authorization remain as recorded above.
The announced987/1024 memory-loop visits and unchanged300s timing guard
must be preserved and revalidated when relevant.

### VA1 resource recovery (relayed 2026-11-03)

The human resource decision, relayed verbatim:

> Free disk + 4 GiB reserve

This authorizes the task-owned host-available admission/monitor reserve of
4 GiB and cleanup of owned regenerable data. The aggregate child cap remains
12 GiB, swap remains zero, and Lean remains serial with explicit `-j1` and
`LEAN_NUM_THREADS=1`. No semantic, premise, observation, proof, test or timeout
budget changes follow from this resource authorization. Existing AQ1/AQ2, Q1
and VA1-Q2 records remain unchanged. Both provided kernel interfaces denied cache
reclamation; the failure records are retained.
