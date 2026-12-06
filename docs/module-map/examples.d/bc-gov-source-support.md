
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

| Module | Its examples |
|---|---|
