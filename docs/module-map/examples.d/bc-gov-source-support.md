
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

The target in `Goals/BenchmarkCorpus.lean` requires its own approved statement;
this documentation fragment neither supplies nor weakens that statement.
Project/review cards 2036/2045 remain open. No interface freeze, semantic change,
new exclusion or discharge of any existing obligation follows from this map.
