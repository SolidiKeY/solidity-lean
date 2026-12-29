
### Complete-original governance theorem contract — review proposal

This packet is **unfrozen and unapproved**. It proposes a theorem contract for
review through existing cards 2036/2045; it neither registers a new review
nor binds a theorem. `Solidity.Goals.benchmarkCorpus` remains `Unstated`, with its
example guard unchanged. Complete pinned originals and their full import
closures, every retained original specification and faithful executable
observations remain the subject. Unsupported components remain **UNKNOWN**.
The DutchAuction selfdestruct exclusion is unchanged.

The parent retains reconciliation with admission and observation findings and
all implementation, ownership, approval and acceptance obligations not assigned
to this packet. No producer lease, interface freeze or semantic selection follows
from this proposal. Reduced models, flattened contracts, omitted events, outcome
tags and sampled controls cannot discharge complete-original correctness.

#### Proposed statement and interface obligations

The proposed *governance component* of the eventual corpus theorem is the
following mathematical statement. Names in this display are proposed interface
roles, **not existing Lean declarations**, definitions or approved premises.
The parent must conjoin the other retained corpus components; this component
cannot replace the entire `benchmarkCorpus` goal.

```text
GovernanceOriginalCorrect :=
  ExactRetainedInventory(R, ProducerInventory) ∧
  ∀ c ∈ R,
    ∃ a : ProducedArtifacts(c),
      ProducedFromExactClosure(c, a) ∧
      CompleteAdmission(c, a) ∧
      ExactSpecTranslation(c, a) ∧
      FaithfulExecutableObservations(c, a) ∧
      (∀ s ∈ RetainedSpecifications(c), OriginalValid(c, s)) ∧
      (∀ s ∈ RetainedSpecifications(c), IntrinsicDerivation(a, translate(s))) ∧
      SourceToIntrinsicPassCorrect(c, a) ∧
      IntrinsicToCompilerEndpointPassCorrect(a) ∧
      EndpointToAssembledBytesPassCorrect(a) ∧
      ExactExternalExecutionBoundary(c, a)
```

This is a proposed exact conjunction, with the following required meanings for
its still-missing interfaces. Its existential artifacts and all producer,
admission, fidelity and proof facts are **conclusions to construct**, not
hypotheses permitting an empty accepted subset. `R` is the union of the historical roots/import closures and all later retained
governance originals/import closures, including Ownable2Step and
GovernorCountingSimple. Unresolved identities remain delivery obligations,
not removable members. It is not the set of contracts a checker accepts.
An unsupported member prevents closure. No implication of the form
“if accepted, then correct” may substitute for this conjunction.

* `ExactRetainedInventory` fixes original source bytes, versions, original
  declaration identities and full transitive import resolution, including
  inherited/generated APIs. It retains all specifications, modifiers,
  invariants, frames, old-state references, success/failure conditions and
  previously stated premises. The 59 explicit records are a lower bound, not
  the complete specification domain. Missing original natural specifications
  must be produced and reviewed; an empty specification list is not acceptable.
* `ProducedFromExactClosure` ties successful source parsing, resolution,
  elaboration, lowering, compiler endpoint, byte assembly and deployment to
  these same bytes and compilation settings. It supplies actual output
  equations and artifact identities at every edge. No hand-written model,
  arbitrary witness program or substituted external runtime qualifies.
* `CompleteAdmission` covers every retained declaration and reachable body,
  including inherited resolution, constructors, modifiers, getters, callbacks,
  receive/fallback behavior and library dependencies. It cannot infer admission
  from recognizing a name, a feature label, an observation-local status, or a
  successful unrelated sample. Retained exclusions are not erased: they leave
  this proposed full-original conjunction unproved.
* `OriginalValid(c,s)` quantifies over **all** original states, arguments,
  transaction sequences, callers, values, timestamps, external-call environments
  and resources allowed by the unchanged specification and semantic contract.
  For each such execution satisfying the original precondition, the original
  postcondition, invariant and frame obligations hold at their original
  observation points, with the original modality and termination requirements.
  Failure behavior is covered even where a success postcondition is conditional.
  No two-owner, direct-vote, empty-calldata, no-reentry or success-only premise
  is introduced. Resource exhaustion is not silently equated with success.
* `ExactSpecTranslation` identifies each original clause and its translated
  intrinsic obligation in both directions. `IntrinsicDerivation` requires an
  actual kernel-checked derivation of each such unchanged obligation; a Boolean
  verdict, missing obligation definition or proof of a projected clause is not
  a derivation. Faithful transport is required before an existing model proof
  contributes to `OriginalValid`.
* `FaithfulExecutableObservations` relates original execution to actual
  executable source and intrinsic semantics over every allowed execution and
  consistent resource prefix. Observations retain result and revert bytes,
  panic distinctions, storage and heap effects/aliasing, account balances and
  credits, call targets/value/calldata/returndata and callback order, emitted
  event topics/data/order, code existence and termination. Commit and rollback
  boundaries matter. No observer chosen merely to equate two outputs qualifies.
* Each `PassCorrect` component preserves **both** forward execution and backward
  observation obligations, environment soundness/surjectivity, admissibility,
  resource bounds and hash/other guards. Adjacent endpoints must be identical,
  with proved representation relations for the full observations. Existing
  `Allowed`, `Forward` and `Guard` conditions remain visible; obligations to
  establish them for the originals cannot be hidden in a new premise.
* `ExactExternalExecutionBoundary` separately records authentic pinned compiler
  and external EVM execution inputs/outputs, version/fork and resource settings,
  linking observations to the very assembled bytes. External test runs are
  evidence about those runs, not a universal proof. A universal external-EVM
  claim requires its own approved semantic correspondence and trust boundary;
  that boundary is currently UNKNOWN, not supplied by tests or this proposal.

The exact concrete types for original execution, faithful observation,
clause identity and authentic external execution need owner-reviewed deliveries.
This display is explicit about the required logical shape but is not an
elaborated Lean signature. Filling these roles, choosing semantics or binding
an exact Lean theorem requires the existing 2036/2045 review and parent
reconciliation. It must not be done by assigning convenient predicates to the
names above. The standard fresh proof limits and all existing trust/resource
limits remain unchanged; no `sorry`, new axiom, `native_decide` or increased
`maxHeartbeats` is proposed.

#### Retained originals and declaration-to-obligation mapping

`ProducerInventory` above is the retained producer inventory; its SHA256
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`
points to private evidence commit
`d919fb9ba95a59e0cf14384fda1d472b2e26d148`, directory
`evidence/plan-bc-benchmark-corpus-1126/bc-governance/bc-governance-report-4`.
Its `full-source-obligations.json` retains seven source records, 59 explicit
function/declaration records and a 13-file OpenZeppelin import closure. These
identities define coverage obligations, not current leases or proof credit.
The historical pending registration action and model proof counts are not
current instructions or verdicts. Detailed source/hash evidence stays private.
Missing historical material is UNVERIFIABLE and nonblocking for
this review, while the corresponding correctness obligation remains UNKNOWN.

All rows below require every conjunction component above. Original declaration
names are listed exhaustively for the seven retained records, grouped only to
make the missing interface/proof requirements readable. Candidate names use
prefix `Solidity.Examples.Benchmark.Governance.` followed by the model family;
**none discharges a full-original row today**.

| Original and all retained declarations | Required specification and executable observations | Existing candidate; missing producer/interface/proof |
| --- | --- | --- |
| Multisig: `constructor`, `receive`, `submitTransaction`, `confirmTransaction`, `executeTransaction`, `revokeConfirmation`, `getOwners`, `getTransactionCount`, `getTransaction` | Arbitrary valid owner lists and threshold; fresh transaction IDs; exact stored destination/value/payload and getters; owner authorization, one confirmation per owner, count/flag updates, revoke and threshold execution; deposits/events, external call success/failure, rollback and execution marking/order. | `Multisig.spec_constructor`, `spec_revoke`, `spec_execute` prove only the two-owner Ether model. `Multisig.submit_obligation` and `confirm_obligation` remain UNKNOWN (old count/fresh mapping index; old/new Boolean flag and owner disjunction). Need full arrays/structs/payload producer, foreign-call identity/dispatch and observation transport; getter/receive/event and arbitrary-owner proofs are absent here. |
| TimelockController: `constructor`, `receive`, `supportsInterface`, `isOperation`, `isOperationPending`, `isOperationReady`, `isOperationDone`, `getTimestamp`, `getMinDelay`, `hashOperation`, `hashOperationBatch` | Exact role initialization, administration, receiver/API responses; operation identity derived from ABI-encoded target(s), value(s), data, predecessor and salt; timestamp sentinel/state predicates and delay queries. | `Timelock.spec_constructor` covers the owner-only model initialization, not roles or imports. Need original bytes32/hash/ABI producers and predicates, complete role inheritance and views; no original declaration proof supplied. |
| TimelockController: `schedule`, `scheduleBatch`, `_schedule`, `cancel`, `execute`, `executeBatch`, `_execute`, `_beforeCall`, `_afterCall`, `updateDelay`, `onERC721Received`, `onERC1155Received`, `onERC1155BatchReceived` | Proposer/canceller/executor and open-role checks; minimum delay, batch lengths/order, predecessor readiness, call payload/value and callback/reentry effects, completion sentinel and rollback; scheduling/execution/cancellation/delay events, self-authorized delay update and receiver selectors. | `Timelock.spec_schedule`, `spec_cancel`, `spec_execute` prove explicit-ID owner-only Ether operations. Need full batch/hash/payload/admission and execution producer, inherited access rules and ordered call/event/failure proofs. The four model theorems do not discharge the 24 original declarations. |
| delegatedBallot (`Ballot`): `constructor`, `giveRightToVote`, `delegate`, `vote`, `winningProposal`, `winnerName` | Proposal-name storage and constructor loop, chairperson rights, voter weight and vote/delegate fields; transitive delegation, cycle/self checks, already-voted delegate tally or weight accumulation; weighted votes, proposal bounds, winning scan/ties and name return. | `Voting.spec_constructor`, `spec_giveRightToVote`, `spec_vote` prove the direct-vote variant. Need original structs/arrays/names, delegation traversal and complete queries, corresponding frames/old state and termination/observation proofs. |
| EnglishAuction (`SimpleAuction`): `constructor`, `bid`, `withdraw`, `auctionEnd` | Original time/value guards and error payloads; highest-bid replacement and old-bidder refund credit; send failure restores credit, success pays old credit; final payout once to beneficiary, exact ordered events and rollback. | `EnglishAuction.spec_constructor`, `spec_bid`, `spec_withdraw`, `spec_auctionEnd` are model theorems. Preserve full snapshot-dependent refund, oldNet/payment/failure-restoration and symbolic-recipient specifications. Need original error/event observations and faithful source transport; the historical pending status of the latter three model obligations is obsolete. |
| DutchAuction plus its `IERC721` interface: `transferFrom`, `constructor`, `getPrice`, `buy` | Immutable NFT/seller/token parameters, seven-day duration and discount floor, time-dependent price and expiry; actual NFT transfer with original caller/receiver/token, excess refund, seller funds and final code/termination behavior, including failed calls and rollback. | `DutchAuction.spec_constructor`, `spec_getPrice`; `buy_obligation` remains UNKNOWN. Need full external NFT interface and nonlinear refund proof. The sold/winner replacement and explicit price transfer do not model selfdestruct. Existing selfdestruct exclusion is unchanged and prevents full-original closure. |
| Ownable: `constructor`, `owner`, `_checkOwner`, `renounceOwnership`, `transferOwnership`, `_transferOwnership` | Context-derived sender, onlyOwner modifier and original error strings, zero-address checks, exact ownership mutation/event and inherited virtual dispatch; arbitrary allowed derived callers. | `Ownable.spec_constructor`, `spec_owner`, `spec_renounceOwnership`, `spec_transferOwnership`; `Ownable2Step.spec__transferOwnership` concerns its own flattened override only. Need original Context/inheritance/modifier/event producer and internal-function specifications/transport. |
| Pausable: `constructor`, `paused`, `_requireNotPaused`, `_requirePaused`, `_pause`, `_unpause` | Internal visibility, virtual calls, both pause modifiers and original errors; pause state, Context sender, Paused/Unpaused events and derived-contract call behavior. | `Pausable.spec_constructor`, `spec_paused`, `spec_pause`, `spec_unpause` prove the exposed model state machine. Need original internal API/modifier/Context/events and inherited execution proofs; public model methods cannot substitute for internal originals. |

Source identities are OpenZeppelin Contracts v4.9.6 for Ownable, Pausable and
TimelockController; Solidity v0.8.26 documentation for Ballot and SimpleAuction;
Cyfrin solidity-by-example revision
`5bcdca0239409d7336a07b66a6fca8d0bcc710e6` for multisig and DutchAuction.
The retained EnglishAuction RST selects **SimpleAuction**, not its separate
BlindAuction example. This preserves the existing selection, not a new exclusion.
The interface `transferFrom` is one of the four DutchAuction declaration records;
it must not disappear from the 59-record accounting.

#### Import closure and additional inherited OpenZeppelin obligations

The retained 13-file closure is listed below relative to OpenZeppelin v4.9.6
`contracts/`. Overloads are distinct by source declaration identity (line
numbers disambiguate the historical ledger), not collapsed by method name.
Duplicated root files in the closure retain the root obligations above.
For every row, original specifications and faithful executable observations
remain UNKNOWN; a library signature or interface-only record requires both
its specification and linkage to the actual resolved implementation/callee.

| Retained closure file | Declarations and obligations retained; candidate boundary |
| --- | --- |
| `access/AccessControl.sol` | `supportsInterface`, `hasRole`, `_checkRole` (97 and 108), `getRoleAdmin`, `grantRole`, `revokeRole`, `renounceRole`, `_setupRole`, `_setRoleAdmin`, `_grantRole`, `_revokeRole`; RoleData membership/admin storage, DEFAULT_ADMIN_ROLE, modifiers, formatted account/role errors, conditional RoleGranted/RoleRevoked and RoleAdminChanged events, ERC165 and Context. `AccessControl.spec_constructor`, `spec_hasRole`, `spec_getRoleAdmin` are reduced-model candidates; `grantRole_obligation`, `revokeRole_obligation`, `renounceRole_obligation` retain two-key frame gaps. The original abstract contract has no modeled deployer-grant constructor: do not transfer that model premise. |
| `access/IAccessControl.sol` | `hasRole`, `getRoleAdmin`, `grantRole`, `revokeRole`, `renounceRole` plus declared events and exact interface identities. Need linkage/specification correspondence to AccessControl, not duplicate proof credit. |
| `access/Ownable.sol` | All six original declarations above, constructor chain, onlyOwner, Context and OwnershipTransferred. Same bytes as retained root; all inheritance obligations survive deduplication. |
| `governance/TimelockController.sol` | All 24 original declarations above and inherited AccessControl/ERC165/receiver APIs, including constants/getters. Same root bytes, not a second simplified timelock. |
| `security/Pausable.sol` | All six original declarations above and modifiers, errors and events. Same root bytes. |
| `token/ERC1155/IERC1155Receiver.sol` | `onERC1155Received`, `onERC1155BatchReceived`, inherited IERC165; exact operator/from/id(s)/value(s)/data and required selectors. Need complete callback payload and result observation. |
| `token/ERC721/IERC721Receiver.sol` | `onERC721Received`; exact operator/from/tokenId/data and selector. This receiver is distinct from DutchAuction IERC721 transferFrom; neither proves NFT ownership transfer. |
| `utils/Context.sol` | `_msgSender`, `_msgData`, `_contextSuffixLength`; preserve virtual overrides and actual message context. Substitution with msg.sender or empty data needs proof, not an assumption. |
| `utils/Strings.sol` | `toString` (19,44), `toHexString` (51,60,75), `equal`; exact signed/unsigned/address encodings, width/padding, failure strings and byte comparison. Need original library translation and proofs; no matching governance declaration. |
| `utils/introspection/ERC165.sol`, `utils/introspection/IERC165.sol` | Each has `supportsInterface` with its distinct implementation/interface identity; preserve inherited overrides, interface IDs and return observations. No complete governance candidate. |
| `utils/math/Math.sol` | `max`, `min`, `average`, `ceilDiv`, `mulDiv` (55,139), `sqrt` (152,188), `log2` (199,241), `log10` (252,290), `log256` (303,333); retain all rounding modes, arithmetic/assembly paths and overflow/division errors. Need full admitted library body proofs and observation transport, not scalar examples. |
| `utils/math/SignedMath.sol` | `max`, `min`, `average`, `abs`; signed extremes and original unchecked arithmetic. Need original typed producer and faithful arithmetic/observation proofs. |

The ledger is not permission to stop at those files. Inherited/generated
obligations include constructors and ordering, modifier placeholder behavior,
state initializers, public variable/constant getters, overrides and super/C3
resolution, events/errors, receive/fallback dispatch, ABI boundaries and any
transitively resolved library or foreign-interface requirements.

Two further existing model families retain full-original obligations beyond
that historical seven-root/13-file ledger:

| Family | Retained original obligation and existing candidates |
| --- | --- |
| OpenZeppelin v4.9.6 Ownable2Step | `pendingOwner`, `transferOwnership`, `_transferOwnership`, `acceptOwnership`, OwnershipTransferStarted, and the complete inherited Ownable/Context closure (including constructor, owner, checks and renunciation). `Ownable2Step.spec__transferOwnership`, `spec_constructor`, `spec_owner`, `spec_pendingOwner`, `spec_transferOwnership`, `spec_acceptOwnership`, `spec_renounceOwnership` prove only the flattened model. Need original override, pending-clear/order, authorization and both ownership-event observations. |
| OpenZeppelin v4.9.6 GovernorCountingSimple | `COUNTING_MODE`, `hasVoted`, `proposalVotes`, `_quorumReached`, `_voteSucceeded`, `_countVote`, VoteType/ProposalVote storage, and the full Governor/import closure: proposal lifecycle and snapshots, quorum/weight sources, all inherited public/internal/overloaded APIs, signature voting, execution/cancellation, receiver support and vote/proposal events. `GovernorCounting.spec_hasVoted`, `spec_quorumReached`, `spec_voteSucceeded`, `spec_castVote` prove only the simplified storage/tally model. Need full retained dependency identity, concrete extension composition, complete source producer and original natural specifications; model quorumVotes and votingPower cannot replace snapshot quorum and the original supplied weight/params. |

The `ProducerInventory` ledger does not enumerate original bytes or full import closures for
these last two families. Their historical complete inventory is UNVERIFIABLE
from that ledger; source citations in the existing model modules do not supply
it. The parent must retain/reconcile every additional original declaration and
closure before binding. This is a missing inventory/interface delivery, not a
new exclusion and not a reason to block this proposal. Neither the 59 count nor
the listed Governor APIs is asserted to exhaust those extensions.

#### Concrete proof reuse and remaining delivery requirements

`Solidity.Benchmark.corpus_verdicts`, named by the goal attribute, is not a
currently declared Lean theorem in this checkout. The target and its pin in
`Goals/BenchmarkCorpus.lean` and `Examples/Goals/BenchmarkCorpus.lean` explicitly
remain unstated. Existing corpus declarations do not fill that binding:

| Existing declaration/interface | Possible contribution and exact limit |
| --- | --- |
| `Solidity.Proves.sound`, `Proves.fmlValid`, `Proves.valid` | Interpret actual intrinsic sequent/spec derivations. Original-clause identity and faithful execution transport must be proved separately. |
| `Solidity.SpecPiecesContextV1`, `specPiecesWithContextV1` in `Calculus/SurfaceSpec.lean` | Same-computation declaration, ensures and posts equations can retain clause provenance; posts include invariants, ensures and frame. No complete-original parser/import-closure correctness follows. |
| `Solidity.Decide.decideGoal_sound`, `decideGoal_refutes` | Sound goal-local hash-premised validity (`Fml.ValidH`) or certified typed-state refutation of `holdsH`, not an unrestricted original-contract validity theorem. Unknown results must stay UNKNOWN. |
| `Solidity.Corpus.runs_of_run`, `diamond_of_runOk`, `runs_of_proved`, `diamond_of_proved`, `box_of_proved` | Typed execution/transport facts; imported proofs concern no-parameter obligations at initial storage with their wt/pre conditions. `Corpus.Diamond` admits exhaustion under decision 15; it is not universal normal termination. `Corpus.outcome` tags omit required observations. |
| `Solidity.Roadmap.G49Final.PassCorrect`, `PassCorrect.trans`, `PassList.fold`, `public_end_to_end` | Reuse both directions and environment/resource guards on identical full-observation endpoints. They compose supplied certificates, not missing original producers; the semantic fold alone does not establish all PublicCorrectness fields. |
| `Solidity.Interfaces.FrontendExecution` / `FrontendValidation` contracts | Separate authenticated external compiler execution from structural decoding/validation. Merely choosing metadata predicates that accept an input does not establish authentic execution or compiler semantics. |

Required deliveries remain: exact source/closure and clause identities;
complete successful admission and produced artifacts; reviewed full-observation
interfaces with original external-call associations; proofs for all retained
specifications and each forward/backward pass; assembly/byte identity and a
separate external execution trust argument. Source single-writer ownership, frozen
Core ExtCall, explicit approval of semantic changes and exclusions, current model-leaf
ownership, and the other review fragments are unchanged. Typed ExtCall already
exists; the gaps are faithful payload/interface production and linkage, not
blanket absence of external calls. Name recognition in `Source/Resolve.lean`
is distinct from admitted/type/context checks in `Source/Infer.lean` and from
observation-local status in `Frontend/Admission/RootObservations.lean`.

The audits `docs/audits/proof-coverage.md`,
the theorem-premises audit in `docs/audits/semantic-fidelity-tools/`,
`docs/audits/frontend-interfaces.md`, and `docs/audits/direction.md`
motivate keeping source,
intrinsic model, compiler endpoint, assembled bytes and external EVM claims
separate. Historical audit findings carry their stated revision boundaries;
they are not fresh kernel/runtime validation or automatic current defects.
The parent reviews this proposed conjunction together with admission and
observation findings on cards 2036/2045, reconciles exact disjoint owners and
approved interfaces, and retains every unassigned implementation and acceptance
obligation. Packet acceptance alone cannot close `benchmarkCorpus`.
