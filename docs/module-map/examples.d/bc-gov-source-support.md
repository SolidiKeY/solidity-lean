
### Governance original-source support boundary

The governance model rows describe intrinsic models, not verification of the
complete original contracts. Complete original sources, metadata and full
executable models remain obligations (H1709/H1743). Unsupported original-source
behavior remains **UNKNOWN**, even where a reduced model has proved verdicts.

| Existing model | Complete-original obligation retained |
| --- | --- |
| `Examples/Benchmark/Governance/Multisig.lean` | Arbitrary owners, transaction payloads and original execution behavior; the fixed two-owner Ether/empty-calldata model is insufficient. |
| `Examples/Benchmark/Governance/Timelock.lean` | Roles, hashing, batches, predecessors and arbitrary calldata; explicit operation IDs and owner-only Ether transfers do not replace these behaviors. |
| `Examples/Benchmark/Governance/Voting.lean` | Full delegatedBallot, including delegation and proposal-name storage; direct voting does not discharge it. |
| `Examples/Benchmark/Governance/EnglishAuction.lean` | Original error and event behavior as well as refunds and final payout; model verdicts alone do not establish original-source support. |
| `Examples/Benchmark/Governance/DutchAuction.lean` | Original NFT interaction and sale behavior; the selfdestruct exclusion remains until explicitly approved. Substituted sold/winner state and transfers earn no full-original credit. |
| `Examples/Benchmark/Governance/Ownable.lean`, `Examples/Benchmark/Governance/Pausable.lean`, `Examples/Benchmark/Governance/Ownable2Step.lean` | Complete inherited OpenZeppelin contracts and original observations; flattening, substituted context and omitted events are not original-source verification. |
| `Examples/Benchmark/Governance/AccessControl.lean`, `Examples/Benchmark/Governance/GovernorCounting.lean` | Complete inherited OpenZeppelin behavior, including the original role/observation and Governor dependencies; simplified storage and entrypoints do not discharge it. |

These model paths identify coverage boundaries, not the hash-verified producer
inventory or a grant of producer ownership. H1735 permits registration only from
producer inventory SHA256
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`.
Exact disjoint producer ownership, a reviewed interface and explicitly approved
semantic/exclusion scope are prerequisites to implementation. This fragment
publishes no API and grants no implementation lease. H16 Source single-writer
ownership and H22 frozen Core ExtCall remain unchanged.

Typed ExtCall already exists. Empty-calldata grammar and dispatch through active
`C.funs` do not establish foreign/original payload support. Yul outcome tags,
model proofs and registration do not establish full-original coverage. Keep
source, intrinsic model, compiler endpoint, assembled bytes and external EVM
claims distinct, retaining forward and backward PassCorrect obligations.

In `Source/Resolve.lean`, `Env.resolve` recognizes builtin names without
checking `Status`; namespace-level admission does not admit every member.
The typed consumers in `Source/Infer.lean` also require admitted status,
a member or call type, and applicable context guards. Observation-local
status in `Frontend/Admission/RootObservations.lean` is separate from
callee-closure certification. Name recognition and feature labels therefore
do not establish whole-program acceptance or any compiler/EVM claim.

The target in `Goals/BenchmarkCorpus.lean` requires its own approved statement;
this documentation fragment neither supplies nor weakens that statement.
The statement drafting brief (H7310) is full-original correctness for complete
pinned contracts and import closures, faithful executable observations and every
retained original specification. Unsupported behavior prevents closure; sound
verdict reporting alone is insufficient. This brief is not a bound Lean statement
or approval to change interfaces, semantics or exclusions.
Project/review cards 2036/2045 remain open. No interface freeze, semantic change,
new exclusion or discharge of any existing obligation follows from this map.

#### Retained producer boundaries and approval dependencies

The H1735 inventory identified above is historical prerequisite evidence,
not a current lease or assignment record. Its old pending `plan-edit` action and
old governance lease must not be replayed as current instructions. The current
lease covers only this fragment; no goal-module edit is assigned here.
Registration alone supplies no coverage or completion credit for the originals.

Prerequisite reconciliation uses the existing native route and reuses registrations
for bounded, named Codex reviews/producers with exact disjoint scopes, including
`Goals/BenchmarkCorpus.lean` (H7326). This does not extend this fragment's lease.
Keep `benchmarkCorpus` Unstated and preserve its existing goal declaration and
difficulty until the separate semantic/interface/exact-theorem review authorizes
binding. A planner request or successful kick establishes neither allocation nor
permission to implement or bind a statement. Reconciliation preserves the complete
original obligations, UNKNOWN ledger and DutchAuction exclusion.

| Retained boundary | Existing producer paths requiring owner review | Required interface/approval boundary before implementation |
| --- | --- | --- |
| Original admission and termination/transfer | `Source/Resolve.lean`; `Syntax/Raw.lean`; `Syntax/Grammar.lean`; `Syntax/Scoped.lean`; `Syntax/Elab/Stmt.lean`; `Semantics/Run.lean` | Separate Source, syntax/elaboration, execution and corresponding calculus ownership must be made disjoint by the scheduler. Preserve the Source selfdestruct exclusion and H16/H22; review any proposed admission change and its complete termination/transfer observations before approval. A Yul outcome tag is insufficient. |
| Original payloads, foreign interfaces and APIs | `Syntax/Grammar.lean`; `Syntax/Elab/Stmt.lean`; `Semantics/Run.lean`, with Source admission reviewed by its single writer | Review the complete payload path and actual callee association, including arbitrary calldata and inherited APIs. Existing typed ExtCall, empty-calldata value calls and active-contract function lookup are not proof of foreign-interface support. No replacement interface is approved. |
| Snapshot/index/Boolean/payment model leaves | `Examples/Benchmark/Governance/Multisig.lean`; `Examples/Benchmark/Governance/EnglishAuction.lean`, with corresponding calculus/closer producers to be identified by their owners | Reuse existing generic interfaces and preserve full specifications, old-state snapshots, aliasing, recipient and failure-credit observations. The historical inventory identifies no exact disjoint calculus/closer file assignment; this map must not invent one. |

These rows overlap deliberately as dependency references, not proposed concurrent
write scopes. No current owner identity, child ID, published API or live
implementation writer is inferred from historical metadata. The native scheduler
must provide exact disjoint assignments and reviewed interface deliveries before
implementation; factory/decide retains administrative responsibility. Semantic
changes and exclusions still require explicit approval under H117. Frozen consumer
prompts, goals, scopes and leases are unchanged.

#### Retained model-obligation ledger

All five obligations from the historical inventory remain intact. The status
column describes the existing model declarations, not original-source execution,
compiler correctness, assembled bytes or external EVM validation.

| Obligation | Observation that must be preserved | Existing model declaration |
| --- | --- | --- |
| Multisig.submit | Fresh-ID mapping initialization at the old transaction count | `submit_obligation` remains UNKNOWN. |
| Multisig.confirm | Old/new Boolean flag, owner disjunction and old count | `confirm_obligation` remains UNKNOWN. |
| EnglishAuction.bid | Snapshot-dependent old-bidder refund key | `spec_bid` is already a theorem; the historical pending status is not current. |
| EnglishAuction.withdraw | Payment/oldNet and failure-credit restoration | `spec_withdraw` is already a theorem; retain its full specification. |
| EnglishAuction.auctionEnd | Symbolic recipient and oldNet | `spec_auctionEnd` is already a theorem; retain its full specification. |

The complete original-source support verdict for every family above remains
UNKNOWN. Neither these existing model theorems nor the historical count of
accepted model declarations discharges complete-original admission and execution.
Retain originals, their full import closure, explicit declarations and inherited
or generated obligations; flattened or reduced fixtures cannot replace them.

#### Model-leaf producer/consumer boundary

The model-leaves delivery declares the interfaces below separately from the
original model declarations in the ledger. These are delivered source declarations,
not an assertion that the modules are integrated or that their proofs have been
rechecked here. Paths are relative to `Solidity/`.

| Delivered producer declaration | Exact consumer and retained boundary |
| --- | --- |
| Theory/GovernanceLeaves/Snapshots.lean: `GovernanceLeaves.find_saved_snapshot_index` | Given numeric equality of current/captured indices and a successful `Storage.save`, obtains `after.find` at the captured index. The Multisig confirmations initialization and auction old-bidder refund checks instantiate it; successful writes remain hypotheses. |
| Same module: `mapping_same_value_reads` | Two observation-map writes of the same value preserve both reads, including aliased keys. The Multisig owner-flag component check adds no distinct-owner premise. This observation law alone is not the whole submit proof. |
| Same module: `restore_snapshot_observations` | Given the old read and successful clear/restore saves, concludes `restored.obs = before.obs`. The auction refund-restoration check consumes it; it does not assert storage representation equality or arbitrary callback rollback. |
| Same module: `pay_preserves_oldNet`, `pay_snapshot_debit` | Preserves the snapshot local; with `captured : σ.locV .oldNet snapshot = σ.net`, derives the exact recipient ledger debit, retaining the zero-debit self-payment branch. Withdraw and beneficiary-payment component checks instantiate it. Funding, recipient acceptance and callback success remain operational obligations. |
| Same module: `word_eq_getD` | Relates a primitive storage observation to its existing defaulted read. The private model consumer `write_preserves_same_read` combines it with successful-write and old-read premises, including aliasing; it does not turn a defaulted read into evidence that a storage entry exists. |
| Examples/Benchmark/Governance/ModelLeaves.lean: `ModelLeaves.submit_retained`, `ModelLeaves.confirm_retained` (under `Solidity.Examples.Benchmark.Governance`) | Declared conclusions are exactly `⊢ Multisig.submit_obligation` and `⊢ Multisig.confirm_obligation`. These consumers must retain every original premise; neither replaces the obligation definitions nor supplies an original Solidity execution bridge. |
| Same consumer module: auction specification examples | Consume `EnglishAuction.spec_bid`, `spec_withdraw` and `spec_auctionEnd` directly at `⊢ spec!{ bid }`, `⊢ spec!{ withdraw }` and `⊢ spec!{ auctionEnd }`. These are reuse of existing model proofs, not new full-original specifications. |

The reusable whole-obligation endpoints are the two `ModelLeaves` declarations,
not the private tactic helpers. `confirm_retained` invokes `closeSnapshotLeaf`,
which exposes the residuals and invokes the existing enrichment/read/finish
closers. `submit_retained` exposes residuals, normalizes direct reads, successful
writes and scalar index bounds, then uses the private
`write_preserves_same_read` with its two explicit premises. That helper consumes
`word_eq_getD`, `Storage.obs_write` and `CloseS.copyTo_word_ite`; it is not a new
public generic transport interface. The six component examples and three auction
specification examples are unnamed checks, not separately named proof exports.
A downstream consumer should use the exact retained public conclusions while
preserving their imported model definitions, rather than assuming that the six
generic leaves alone establish a whole function or importing private tactics.

Acceptance of this producer would discharge only the matching model proof
components. Complete-original admission, arbitrary foreign payload/callee
association, faithful state/log/return/failure observations, retained-specification
transport and the forward/backward compiler and external-execution obligations
still require their separate interfaces and proofs below. The generic observation
and payment leaves do not construct those interfaces. No proposed full-original
path is assigned to the model-leaves lane by this mapping.

#### Reconciled admission, observation and theorem interfaces

The sibling fragments `bc-gov-admission-review.md`,
`bc-gov-observation-review.md` and `bc-gov-contract-review.md` supply complementary requirements.
Their technical findings do not allocate implementation or approve a signature.
The theorem proposal is the governance component only; every other retained
corpus component remains required. Its proposed roles are not Lean declarations.

The joint boundary is complete retained source/import closure → actual admitted
and elaborated artifacts → faithful executable observations and clause-preserving
intrinsic derivations → compiler endpoint → assembled bytes → separately justified
external execution. Each arrow needs actual producer-output identity and its
own correctness connection. Recognized names, typed call nodes, selected models
and observation-local admission cannot replace any arrow.

Source lookup resolves the following potentially ambiguous joins:

* `Source/ExpressionTyping.lean`'s `extOverloads` and `Typed.extCall` require
  exactly one argument-compatible public/external overload; `extCallValue`
  additionally requires payable mutability and a uint256-compatible value.
  This is not a declaration-to-foreign-code association. `Source/Infer.lean`
  admission/context guards remain separate from `Source/Resolve.lean` recognition.
* `Syntax/Elab/Stmt.lean` dispatches through active `C.funs`;
  `Semantics/Run.lean`'s `ExtCall.keyT` uses receiver/name/primitive arguments.
  `ExtCall.keyT_mode_invocation` leaves that key unchanged when metadata changes.
  Static invocation consumers nevertheless use mode/site hypotheses. Neither
  erasing metadata nor treating it as complete invocation authentication is valid.
* `Syntax/Elab/Lower.lean`'s `extCallStmt` makes ordinary-call failure arms bare
  revert. Explicit catch/data paths are separate. `TRun.tryCall` uses an external
  response table for foreign calls, whereas its recognized self path runs the
  supplied body. Entry-state catch behavior and `TRun.seq` halt propagation do
  not prove transaction-wide foreign ledger/log/callback rollback.
* Payment acceptance in `State.canPay` includes a missing oracle entry when
  funded; a missing foreign-call entry in `TRun.tryCall` reverts. These distinct
  defaults must not be conflated into one external-world adequacy claim.
* `Roadmap/G49Final/PassCorrect.lean`'s `need_ok` uses source `Ready`
  (admissibility, Forward and Guard). Its `back` retains target Allowed,
  admissibility and Guard **without** an added backward Forward premise.
  Both directions, environment soundness/surjectivity and exact adjacent
  endpoints survive composition; the fold does not establish missing public
  correctness fields or original observation adequacy.

The retained seven roots/59 explicit records/13-file OpenZeppelin closure are
not the entire specification domain. Preserve the theorem packet's exhaustive
retained declaration table, inherited/generated obligations and all later
retained originals. Ownable2Step/GovernorCounting historical original bytes and
full closures remain UNVERIFIABLE where absent; their correctness obligations
remain UNKNOWN. The observation packet's Governor revert-bubbling requirement
is a retained requirement to authenticate against that delivery, not proof of
recovered Governor bytes. SimpleAuction is the selected EnglishAuction original;
BlindAuction is not its substitute. DutchAuction's IERC721.transferFrom identity
is distinct from the Timelock ERC721 receiver API. Imported Strings/Math library
bodies remain closure obligations without being misclassified as base contracts.

#### Source horizon observations required by governance consumers

`Correctness/Lowering/Total/ExecutionObservation/Exhaustion.lean` supplies a
concrete producer for the resource distinction in the execution-observation row
below. In its `ExecutionObservation.Exhaustion` namespace, `ExhaustedAt a e n`
is timeout at one Source evaluation horizon; `RefusedAt` is assumption refusal,
not that timeout. `OrdinaryAt` retains the whole non-timeout result and state,
including success, revert, panic-encoded revert and stuck. `classify` and
`ExhaustedAt.distinct` prevent conflating these outcomes.

For the same `AnnotationInputProposal.Input` and `Env`, `OrdinaryAt.stable`
and `OrdinaryAt.unique` relate completed horizons. `actual_eq_none_iff`
identifies absent horizon-independent `actual` precisely with `Unresolved`
(all horizons time out), not with a single exhausted run or a proved divergence.
`ordinaryAt_iff_actual` requires the chosen horizon to have completed;
`RefusedAt.actual_refusal` preserves refusal origin and states. A governance
consumer must identify the actual admitted program/environment and preserve
these distinctions when constructing its full observations; the laws do not
supply that admission or the missing ordered foreign-call/log correspondence.

The legacy `source_exhausted_iff` and `source_unresolved_iff` connect this
vocabulary to the unannotated lossless Source executor. They do not connect it
to intrinsic `THalt.exhausted` or prove Source-to-target correspondence.
Neither these laws nor their use in a future governance consumer discharges
`lowerLoopsCorrect`, either direction of the retained pass obligations, or the
full-original termination/exclusion requirements. No new owner or interface
approval follows from this reusable producer.

#### Exact specification-compilation output required for transport

`Calculus/SurfaceSpec.lean`'s `SpecPiecesContextV1 C name` records the selected
intrinsic declaration equation, a post context, compiled ensures, and
`legacy` posts equal to `invariants ++ ensures ++ frame`. These are typed
compilation facts, not an association with original Solidity bytes or clauses.
The record alone does not authenticate every invariant/frame, premise, update
or call component: use the actual `specPiecesWithContextV1` output equation,
with the same freshness context, when consuming those components separately.
`specPiecesWithContextV1` can refuse missing declarations, `skip`, unsupported
reference returns and other invalid inputs; a refusal cannot remove an original
obligation from the retained domain.

`Calculus/Spec.lean`'s `SpecModalContextV1` additionally records the successful
`SProg.chain`, output names/context, compiled post conjunction and box formula.
`specObligationWithContextV1` builds the closed implication from the actual
preconditions and body, inserting the resolved snapshot/payment update when
nonempty. A transport consumer must retain this output, including parameter
binders, old storage/ledger, payable booking, invariants and assignable frame;
a proof of the compiled ensures alone is not the whole obligation.

In particular, merely supplying a value of `SpecObligationContextV1 C name`
is insufficient: its `formula` field has no record-level equation tying it to
its `pieces` and `modal`. The required connection is the actual successful
producer equation `specObligationWithContextV1 C name = .ok context` (or a
proved equivalent), not an arbitrary record with plausible fields.
`specObligationWithContextV1_forget` then connects that output's formula to
`specObligation C name`; it does not authenticate a manually selected formula.
This is a consumer provenance requirement, not a change to the frozen record.

The proposed SpecTransportV2 consumer must therefore connect retained original
clause/declaration identity to that exact compilation output and to a derivation
of the same formula under the actual `Proves` contract, rule set and hypotheses.
Original-clause semantics and faithful execution correspondence are still needed
to transport validity in both required directions. None of the context records
or forget equations supplies that missing original-source correspondence.

#### Candidate disjoint delivery map (unallocated, unapproved)

All paths below are relative to `Solidity/`. New candidate paths are design
proposals, not existing exports, registrations, leases or owner assignments.
Candidate destinations are written as plain text, not citations to existing files.
They separate delivery surfaces; they do not establish that additive files alone
can implement missing language/semantic support. Existing producer files above
remain dependencies under their existing ownership. Any required change to
Source must use its H16 single writer; any frozen-v1 change needs a separate
scope decision. R11's possible additive v2 route does not approve these designs.

| Missing obligation | Required producer → consumer interface | Exact candidate new delivery paths |
| --- | --- | --- |
| Complete original identity, imports and nonempty original specification domain, including the two missing historical families | Retained bytes/declaration identities/full resolved closure and clause identities → admission, transport and every family proof. Missing historical evidence remains UNVERIFIABLE; unresolved identities cannot be deleted from the domain. | Interfaces/Governance/InventoryV2.lean |
| Complete admission and actual produced artifacts | Exact closure → successful parser/resolver/elaborator output equations for every declaration/reachable body, modifiers, inheritance, getters, libraries and receive/fallback; delivered to call association, transport and passes. Review against existing Resolve/Infer/ExpressionTyping and Raw/Grammar/Scoped/Elab, not a feature-label certificate. | Frontend/Governance/AdmissionV2.lean |
| Arbitrary payload, foreign API and invocation association | Actual admitted/elaborated output plus resolved receiver/code/ABI → target/value/calldata/return/error and invocation association consumed by observations and source-to-intrinsic correctness. Preserve all frozen ExtCall fields and consumers; empty calldata is only a control. | Frontend/Governance/CallAssociationV2.lean |
| Faithful execution and termination observations | Original and actual executable semantics over all allowed states/sequences/resources → full storage/heap/aliasing, account/credit, ordered call/callback/log, return/error/panic and code/termination observations, including correct commit/rollback boundaries. Consumed by specification transport and both pass directions. Preserve selfdestruct exclusion; no terminal substitution is proposed. | Semantics/Governance/ObservationsV2.lean |
| Original clause identity and faithful proof reuse | Exact original clauses and actual intrinsic obligations plus observation correspondence → bidirectional clause translation and transport of kernel derivations to original validity. Preserve modality, old state, frame, invariants, failure and recipient guards; consume `SpecPiecesContextV1`/`Proves` only at their actual boundaries. | Calculus/Governance/SpecTransportV2.lean |
| Full multisig and timelock proofs | Inventory/admission/call/observation/transport deliveries → every original declaration/specification, arbitrary owners/data, roles/hash/batches/predecessors, ordering and rollback. Existing model proofs require transport; live model-leaf obligations are not reassigned. | Examples/Benchmark/GovernanceOriginal/Multisig.lean; Examples/Benchmark/GovernanceOriginal/Timelock.lean |
| Full delegated ballot and both auctions | Same deliveries → complete delegation/names/queries; auction errors/events/refund/final payout; original NFT/refund/termination behavior. Existing selfdestruct exclusion leaves DutchAuction full-original closure blocked, not narrowed. | Examples/Benchmark/GovernanceOriginal/DelegatedBallot.lean; Examples/Benchmark/GovernanceOriginal/EnglishAuction.lean; Examples/Benchmark/GovernanceOriginal/DutchAuction.lean |
| Complete inherited OpenZeppelin specifications and dependencies | Exact inheritance/import/library/interface identity and observations → original APIs, modifiers, context, role/event/error and Governor lifecycle/snapshot/weight obligations. Include all retained closure declarations, overloads and generated obligations, not only model entrypoints. | Examples/Benchmark/GovernanceOriginal/Ownable.lean; Examples/Benchmark/GovernanceOriginal/Pausable.lean; Examples/Benchmark/GovernanceOriginal/AccessControl.lean; Examples/Benchmark/GovernanceOriginal/Ownable2Step.lean; Examples/Benchmark/GovernanceOriginal/GovernorCounting.lean; Examples/Benchmark/GovernanceOriginal/ImportClosure.lean |
| Source/intrinsic/compiler/assembly pass correctness | Actual artifact identities and approved full-observation endpoints → both directions of each `PassCorrect`, with unchanged guards/resources and environment laws; consumed by the proposed conjunction. No arbitrary witness program or projected outcome tag. | Roadmap/G49Final/GovernancePassesV2.lean |
| Authentic compiler, assembled-byte and external execution boundary | Exact pinned settings/artifacts/deployed bytes and approved execution/trust correspondence → separate compiler and external-EVM boundary facts. Consume `Interfaces/FrontendExecution.lean` and `FrontendValidation.lean` at their distinct boundaries. Tests certify only their runs. | Interfaces/Governance/ExternalExecutionV2.lean |
| Governance conjunction and eventual whole-corpus binding | All preceding constructed conclusions, original validity and intrinsic derivations for every retained specification → the theorem packet's exact proposed governance conjunction, then composition with every other original corpus obligation. | Examples/Goals/GovernanceOriginalV2.lean for a proposed governance consumer; existing `Goals/BenchmarkCorpus.lean` and `Examples/Goals/BenchmarkCorpus.lean` remain separate binding/pin dependencies, read-only here. |

These candidate files are pairwise distinct; dependency arrows do not grant
concurrent writes to shared existing producers. The recorded live `bc-gov-model-leaves` assignment retains its model-leaf
proof work; references to the original model paths are dependencies, not an
assertion of its exact current file leases. Its recorded plan scope (not a
claim that the delivery files have landed) is
Theory/GovernanceLeaves/**, Examples/Benchmark/Governance/ModelLeaves.lean
and the repository-relative fragment
`docs/module-map/examples.d/bc-gov-model-leaves.md`. The recorded
`implementation_owner = null` does not erase that live assignment or identify
a full-original implementation owner. This parent neither duplicates that
work nor assumes that its completion supplies full-original proofs. The three packet identities identify review deliveries,
not implementation owners. The parent owns this documentation reconciliation
and retains composition/approval/acceptance obligations, not the proposed files.
No named implementation owner for these new paths follows from the packets.
Actual allocation must be reconciled by the native scheduler against current
leases using the existing registrations, not guessed from filenames or history.

Cards 2036/2045 must separately resolve the concrete inventory/specification
and observation types, producer equations, semantic/foreign-call/termination
contracts, both pass interfaces and exact full-original theorem statement.
Administrative allocation cannot supply that approval. Every existential
artifact, admission, fidelity and proof component in the proposed conjunction
is a conclusion to construct, never a premise restricting the claim to an
accepted subset. No new exclusion, convenient observer, empty clause domain,
no-reentry premise or success-only theorem may close a gap. Until these actual
deliveries and approvals exist, the candidate map is actionable review input,
not approved support: benchmarkCorpus stays Unstated, originals stay UNKNOWN,
and the complete original acceptance obligations remain with this parent.

#### Full-observation composition beside the frozen roadmap

`Roadmap/Contracts.lean` fixes `Outcome` as success/revert bytes and `Event`
as deploy, call, create, answer, tx, reenter, reentered and credit. It has no
receipt-log constructor. Its `SessionEnv` supplies history-dependent requests,
callee strategy, opening balances and code-existence queries; these fields do
not themselves execute a foreign world. `EvmSpec.worlds` exposes abstract
transaction-boundary worlds and balances, not a proof of original storage,
heap, receipt logs or rollback correspondence. `G49Final.Behaviour` and
`PassCorrect` use this fixed Event/Outcome pair. Thus even a certificate at
these exact endpoints does not alone establish the richer observations required
by the original governance specifications.

The old Contracts header describes logs as excluded. This does not grant this
lane an exclusion: `docs/solidity-scope.md` records that the earlier G00
exclusions were reopened by the full-scope decision, and the complete-original
governance requirement expressly retains events. Conversely, that general
reopening does not remove this assignment's retained DutchAuction selfdestruct
exclusion. Preserve the frozen roadmap source/EVM separation, pin and resource
contracts; selecting a different fork or making EVM tests define source validity
is not an unresolved choice delegated to this fragment.

`Yul/World/Observations.lean` already supplies the additive YQ6 carrier:
`Log` records emitter, 0–4 ordered topics and data; `Observation` retains an
old event or a full log. `emit_yul_agree`, `ObservationAgreement` and the
`rollbackTrace` laws are reuse candidates, not missing definitions.
`rollback_events` retains interactions; `rollback_logs` keeps the supplied
caller prefix and removes failed-suffix logs, with nested/enclosing laws.
The adapter still owes the **actual** frame-entry prefix/suffix association.
`ObservationAgreement` is conditional on its supplied relation; it does not
construct total actual-execution correspondence or the missing governance
state, resource-prefix and both-direction pass/specification transport.
Neither proposal below authorizes a duplicate event/log carrier or restates
these existing laws for individual contracts.

H8206 selects A below as the detailed-design target beside the unchanged
roadmap interfaces. B is retained for comparison, not as a pending selection
or a disproved approach. The concrete semantic laws and signatures still require
owner review through cards 2036/2045; these descriptions are not Lean exports.

| Proposal | Producer/consumer shape and required laws |
| --- | --- |
| A — additive rich observation type | Carry session events, ordered logs and required state/rollback observations together in a versioned richer observation/pass interface beside frozen v1. Inputs identify retained artifacts, actual source/intrinsic/compiler/byte executions, shared environment, resource prefix and call/frame occurrence. Prove full-observation refinement plus a compatibility projection supplying the unchanged v1 certificates. Family-spec transport consumes the richer laws, not merely their projection. Projection must preserve prefix/terminal structure and frozen observations; it cannot erase the separate full-observation obligations or introduce a backward Forward premise. No frozen v1 constructor or statement changes. |
| B — synchronized observation pair | Pair the frozen trace with a separate log/state journal indexed to the same actual executions, shared environment, frame boundaries and resource prefixes. Prove refinement of the complete pair, synchronization laws and compatibility with frozen consumers. Family-spec transport consumes the joined relation, not two unrelated existential witnesses. Retain both directions with their exact existing resource/guard conditions; success-only laws, a freely selected journal or a frozen certificate alone are insufficient. |

Both routes require concrete owner-reviewed observation types, actual
execution associations and proofs for receipt-log topics/data/order and the
correct frame/transaction commit and rollback boundaries. Logs in a reverted
frame or transaction do not survive into its committed receipt. For example,
original SimpleAuction.auctionEnd's AuctionEnded log rolls back when its
uncaught transfer fails. Logs in a surviving caller frame are not erased merely
because a child call failed. Retaining an internal execution witness does not
make a reverted log a committed event.
Neither route may define an observer just to equate outputs, encode logs as
fictitious calls, choose a favorable external response table, narrow the
original execution domain or assume away callbacks, resource failures, aliases
or recipient guards. All exact original clauses, pass obligations, fixed pins
and separate external-execution trust requirements survive; a projected v1
certificate cannot close the proposed full-original conjunction. Selecting a
drafting route alone neither approves its eventual semantic laws nor binds
`benchmarkCorpus`.

#### Additive v2 review draft: actual-execution obligations

Selected design target under H8206: develop A using the existing YQ6
observation carrier for mixed event/log ordering and its ordered rollback laws.
R11 (H314, narrowed H1392) supplies the additive-v2 permission; H8206 supplies
the representation selection. Neither supplies the missing semantic-law proofs,
interface approval, implementation lease or exact-theorem adoption. Every v1
body and statement remains unchanged; B is retained only as design history.

The proposed consumer unit is one rich observation of one actual execution at
one observation point, not separate existential event, log and state witnesses.
The following describes its required contents, not a frozen structure definition:

| Part of the single observation | Required relationship inside the value |
| --- | --- |
| Execution and observation-point identity | Retained artifact identities, environment, resource horizon and call/frame occurrence identify the same producer execution for every component. Source and target identities are related by actual pass endpoints, not assumed equal across languages. |
| Ordered interaction/log view | One mixed `Yul.World.Observation` sequence retains the order needed by the observer at that point. Event and committed-log lists are derived views, never independent data whose equality is used to reconstruct interleaving. |
| State and frame facts | Storage/heap/aliasing, account/credit, code and journal facts refer to cuts of that same execution and its actual frame boundaries. Their association with the ordered view must be proved; recording a state snapshot alongside a trace does not prove it. |
| Visibility and rollback witness | Distinguish pending frame journal entries from committed receipt observations. An enclosing failure removes the appropriate logs from the receipt view while preserving already observed interactions and surviving caller effects. The mutable journal is not declared to be a monotone frozen `Prefix.events` list. |
| Outcome and resource facts | Preserve returns, raw failures and endpoint-specific outcome distinctions, plus the Source horizon/refusal/unresolved distinctions above. No success-only restriction or termination decision is obtained from carrying these fields. |

A full refinement must relate these contents together at corresponding actual
observation points, using the required state/return relations and ordered trace
laws. Its v1 compatibility projection must recover the same execution's frozen
observation and satisfy the existing prefix/terminal laws. Deriving that
projection alone is insufficient: original-clause consumers use the full rich
relation and the actual specification-compilation output. Ordered observation
values from YQ6 supply a reusable component, not the state association, resource
consistency or original emit encoding proofs. Concrete visibility choices and
relations remain owner-reviewed obligations, not premises silently accepted by
this outline. The existing candidate producer/consumer paths and all required
forward/backward obligations remain unchanged.

Each row below is a required producer conclusion for the corresponding consumer,
not an assumed predicate that makes a chosen pair of outputs agree. The candidate
ObservationsV2/SpecTransportV2/GovernancePassesV2 destinations above remain
unallocated proposals; existing modules are reuse references, not write grants.

| Required law | Actual inputs, output and consumer obligation |
| --- | --- |
| Produced execution identity | For each retained source/import closure and actual admitted artifact, identify the reached source/intrinsic/target executions, shared environment, resource prefix and call/frame occurrence. Supply actual producer-output equations and endpoint identities. The rich observer and state witness must refer to these executions, not independently chosen witnesses or an accepted subset. |
| Existing trace compatibility | Reuse `Yul.World.Observation` and `interactionEvents`; establish that the rich trace projects to the **same execution's** frozen trace. Prove prefix/terminal compatibility at the approved observation points. `ObservationAgreement.exact_observations` is conditional on a supplied relation and does not establish these producer facts or both pass directions. |
| Actual frame association and log encoding | Produce emitter/indexed topics/data including anonymous-event encoding from each original emit, and identify actual caller-prefix/callee-suffix boundaries before using `rollbackTrace` laws. Preserve complete ordered interactions/logs, nested and enclosing rollback and static restrictions; never infer interleaving from separate unordered event/log collections. |
| State and journal association | Tie persistent/transient storage, heap/aliases, accounts/credits, code/termination and frame journals to those same executions and boundaries. Reuse an existing consumer's complete representation where applicable. `Yul/World/PendingCoupling.lean`'s `WorldLogAt` already lists entry/final representation, actual producer Step, execution, returndata and trace obligations; it supplies no instance and no complete governance correspondence. Preserve its raw-halt/returndata and coarse target-revert endpoint distinctions. |
| Resource-prefix adequacy | Construct full observations for every allowed execution/resource prefix and prove the required consistency. The existing list rollback laws do not prove a monotone raw trace: a later enclosing revert removes logs that were not irrevocably committed. Do not equate that mutable journal with `Prefix.events` or silently drop required observations to obtain prefix consistency. Concrete visibility/commit representation and its correspondence remain review obligations. |
| Full pass and specification transport | Supply full-observation forward and backward laws with unchanged environment soundness/surjectivity, admissibility and guards; retain the exact v1 asymmetry with no backward Forward premise. Establish the rich state/log facts beyond the compatibility projection. Consumers transport every original clause at its original observation point, preserving old state, frame, modality, failure and recipient guards, then conjoin the separate compiler/assembly/external-execution requirements. |

These laws expose what a concrete v2 signature must demand from producers and
supply to consumers; they do not define new predicates, certify original
executions, settle visibility semantics or authorize an interface freeze.

#### Representation counterexamples required by the observation draft

The following are algebraic checks on existing carriers, not new Lean exports,
reachable governance executions, a counterexample to a proved theorem or a
selection of new observation semantics. They make two producer obligations
concrete without rebuilding the retained inventory or changing any source.

For any `Roadmap.Event` value `e` and `Yul.World.Log` value `l`, let
`u = [Observation.event e, Observation.log l]` and
`v = [Observation.log l, Observation.event e]`. Unfolding the existing
`interactionEvents` and `committedLogs` in `Yul/World/Observations.lean` gives:

```text
interactionEvents u = [e] = interactionEvents v
committedLogs u     = [l] = committedLogs v
u != v
```

The last inequality follows from the different head constructors
(`event_ne_log`). Therefore even two separately ordered projection lists do not
recover their joint interleaving. This does not refute proposal B: its required
execution/frame/resource indices and synchronization must carry enough
information to recover the full order. `WorldLogAt.events` is not a substitute
for `WorldLogAt.observations`; a producer cannot discharge the latter merely by
proving equality of the two projections. A reachable-domain reconstruction
argument would have to prove losslessness for every allowed original execution,
not assume away the executions it cannot reconstruct.

For the pending frame journal `j = [Observation.log l, Observation.event e]`,
the existing definition yields `rollbackTrace [] j = [Observation.event e]`.
The nonempty list `j` is not a prefix of that singleton. Consequently, encoding
these two journals directly as successive `Prefix.events` with `final = none`
violates the first conjunct of `Roadmap.Prefix.Le`, irrespective of its terminal
clause. This is a failure of that proposed encoding, not evidence that these
journals are already prefixes of an implemented original observer. Receipt-log
visibility, the actual frame boundary and resource-prefix correspondence must
be supplied before the generic `Prefixes.Consistent` contract can be applied.
Neither weakening `Prefix.Le` nor discarding required observations is authorized.

Existing `Yul/World/WorldChecks.lean` exports `no_log_erasure`,
`mixed_rollback_exact`, `mixed_negative`, `nested_trace_law_control`,
`successful_prefix_law_control`, `committed_enclosing_law_control` and
`window_trace_negative_controls`. Reuse these ordered trace controls rather
than claim new governance coverage from them: their trace-transformer facts do
not provide an actual reachable source/target invocation or an emit encoder.
The actual-execution, full-state, prefix and specification laws above still
require producer deliveries and independent review; neither example permits
changing a frozen interface, adding a premise or closing an original verdict.

| Module | Its examples |
|---|---|
