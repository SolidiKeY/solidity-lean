
### Governance execution observation contract

This review supplements `bc-gov-source-support.md`;
it does not bind `Goals/BenchmarkCorpus.lean`, approve an interface, change the frozen Core ExtCall,
or discharge complete-original verification. All original-source verdicts remain
**UNKNOWN**. The parent retains admission, exact-theorem composition, ownership
and acceptance; the separate model-leaves lane retains its proofs. The
retained producer inventory hash is
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`;
the recovered inventory matches this hash. Any missing historical bytes are **UNVERIFIABLE**, nonblocking evidence, not a new
inventory, lease or exclusion.

#### Existing producers and consumers

Paths below are relative to `Solidity/`. These are existing signatures and
behavior, not proposed replacement APIs.

| Producer → consumer | Actual observation boundary |
| --- | --- |
| `Syntax/Scoped.lean`: `ExtCall (C : Contract) (Γ : Ctx)` has `addr : Simple C Γ .uint`, `fn : Name`, `args : List (ExtArg C Γ)`, `mode : CallMode`, `invocation : InvocationId`. `Semantics/Run.lean`: `ExtCall.keyT (σ : State C Γ) (c : ExtCall C Γ) : ExtKey`. | `ExtKey` contains evaluated address, function name and typed primitive `CallValue` arguments (bool/uint/int); it is not raw ABI calldata. `ExtCall.keyT_mode_invocation` proves that replacing both metadata fields leaves the key equal. Repeated equal calls therefore share an oracle entry; invocation-sensitive outcomes are not established. |
| `Syntax/Elab/Stmt.lean`: `extDispatchWith` and `callValueWith` → `extCallStmt` / typed `Stmt.tryCall`. | External function values split address and selector; candidates come from active `C.funs` and matching external type, with `#selector` fallback. Member dispatch looks up the named declaration in `C.funs`. This is not a foreign address-to-code/import-closure installation proof. |
| `Semantics/Run.lean`: `TRun.tryCall ... (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool) : TStep C Γ Γ`. | Address zero reverts. A recognized self-address with `self = true` runs the supplied body using `TRun.call`; otherwise `lookupBy (call.keyT σ) σ.tx.ext` supplies `ExtResult`. The oracle does not execute foreign storage, callbacks or logs. |
| `Semantics.lean`: `ExtResult.ok (data : List Word)`, `.error (reason : List UInt8)`, `.panic (code : Word)`, `.other (data : List UInt8)` → `Binders.decodeT {H : HTy} : {ρ : Ctx} → Binders ρ → List Word → TRes (TEnv C H ρ × List Word)`. | Success binds primitive returns; insufficient/ill-typed words revert, and `tryCall` ignores the returned remainder. Missing oracle entry reverts. Error/panic/other select distinct continuations. This is not arbitrary original returndata decoding. |
| `TRun.call (args : Args C Γ ps) (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (body : TStep C (rs ++ ps) Γf) : TStep C Γ Γ'`; `TStep C Γ Γ' = (σ : State C Γ) → TRes (Out C σ.H Γ')`. | Successful self-body state/heap growth and typed returns propagate while caller locals are restored. Failed self calls enter catch continuations at entry `σ`; revert data selects Error/Panic/other, panic uses `selfPanicCode`, exhaustion/divergence escape. `TRun.seq` propagates a halt without a successful `Out`; this is not independently a complete transaction/world rollback theorem. |
| `TRun.catchBytes ... (self : Bool) (σ : State C Γ) : TRes (List UInt8)` → `TRun.catchData ... (kind : CatchKind) ... : TStep C Γ Γ`. | Self-call data is obtained by rerunning the supplied body from entry; foreign data comes from the same oracle. `CatchKind.decode` distinguishes reason/raw bytes and bounds their length. Preserve these distinctions when connecting original errors; generic model `require` does not prove original custom-error bytes. |
| `sendKey (addr amt : PrimTy.uint.Denote) : ExtKey`; `State.canPay ... : Bool`; `State.pay ... : State C Γ` → `sendT ... : Out C σ.H Γ`, `TRun.send` and `TRun.transfer`. | Payment key is address, empty function name, and amount. Funding plus oracle acceptance controls payment (absent entry accepts); rejection returns false for send or reverts for transfer. Success debits self balance and subtracts from recipient `net`; self-payment needs funding but leaves both unchanged. No foreign ledger/storage or event trace is returned. |

`Syntax/Elab/Lower.lean` exports
`extCallStmt (r : RawExpr) (g : String) (as : List RawExpr)
(rs : List String) (res : Option (Var × PrimTy)) : ElabM RawStmt`:
ordinary calls generate bare revert in all three failure clauses, discarding
Error/Panic/other bytes rather than bubbling them. Explicit try/catch is a
separate path. `Syntax/Elab/Arms.lean` constructs ordinary calls with
`.call`/`.unknown`; narrow returns require a resolved syntactic self frame,
with source return arity/type compatibility and decode guards. Primitive
`Binders.decodeT` alone is not source-width/ABI adequacy.

`elabValueCallWith` uses the payment path for empty calldata, with a special
recognized-self `receive` body when available. It does not establish arbitrary
`bytes` payloads. Existing metadata producers must not be erased: e.g.
`Frontend/SolcJson/TryPanicCallMetadata.lean` exports
`originalCall : ExtCall C CallerCtx` and proves static mode/site 79 for its
retained source. This does not authenticate every governance invocation.
`Semantics/StaticInvocation.lean` separately exports `Exec`,
`Frame (mode : CallMode) (entry : State C Γ) (result : Outcome)
(visible : State C Γ) : Prop`, `Frame.storage` and `Frame.rollback`.
Their premises supply operational frames; they do not automatically connect
`TRun.tryCall` or original governance code to those frames. Static storage
preservation alone is not ledger/balance preservation (`Exec.credit`).
`Semantics/Callback.lean` also supplies `ExecS (J : StateInv C)` and
`State.havoc` for callback-sensitive execution under invariant premises;
deterministic `Run` and a model theorem do not silently discharge these premises.

#### Model exports and retained original obligations

In `Examples/Benchmark/Governance/Multisig.lean`, the namespace exports
`Multisig : Contract`, `spec_constructor`, `spec_revoke`, `spec_execute`, each
of type `⊢ spec!{ entrypoint }`, and the unproved `submit_obligation :=
spec!{ submit }`, `confirm_obligation := spec!{ confirm }`. The latter two remain
UNKNOWN. These `spec!` exports are conditional box obligations with their
range/layout/msg.value/invariant/requires premises and snapshot/payment setup
(`Calculus/SurfaceSpec.lean`), not unconditional successful completion. Constructor obligations instead start
from empty storage and assume neither layout nor invariant.
Submission must initialize mappings at the old count for both owners;
confirmation must retain the old/new Boolean flag, owner disjunction, aliases
and old count. Execution proves the model's old/new executed flag and threshold,
not the original transaction's arbitrary payload, callee effects or events.

`EnglishAuction.lean` exports `EnglishAuction : Contract` and
`spec_constructor`, `spec_bid`, `spec_withdraw`, `spec_auctionEnd :
⊢ spec!{ entrypoint }`. Bid preserves the old bidder's refund-key snapshot.
Withdrawal distinguishes true/zero credit from false/restored credit and keeps
`msg.sender != this` on its old-net payment equation; auctionEnd keeps
`beneficiary != this` on its payout equation. These proved model clauses do not
supply original error/event observations or justify removing recipient guards.

| Complete original family | Observation obligations still requiring a connection |
| --- | --- |
| MultiSigWallet | Arbitrary owner array and membership, transaction struct array and stored bytes, target/value/data association, confirmation/revocation and execution ordering, low-level success/failure and rollback (returndata is ignored; failure requires `tx failed`), receive/Deposit balance observations, getters and every original event. ExecuteTransaction follows the success check. The two-owner empty-calldata model is a control only. |
| TimelockController | Complete inherited role checks and role administration, operation hashing (including calldata), single/batch target-value-payload correspondence, salt/predecessor/delay/readiness/done state, callback/reentry ordering, call failure/rollback, return/error bytes and all scheduling/execution/cancellation/role/delay events. Preserve per-index CallExecuted, post-call readiness recheck, self-only updateDelay and receiver/interface selectors. Low-level returndata is discarded; failure requires `TimelockController: underlying transaction reverted`. Explicit model IDs and owner-only transfers do not substitute. |
| delegatedBallot | Delegation chains, cycle/self checks, delegated weights and already-voted branches, proposal-name storage, winning proposal/winner-name returns, authorization and revert observations; direct-voting model proofs do not discharge delegation. |
| SimpleAuction (EnglishAuction model) | Original time/ended guards and custom-error selectors/arguments, old-bidder credit accumulation, withdrawal false/restoration and true/payment results, beneficiary transfer failure with rollback of ended, HighestBidIncreased/AuctionEnded logs and their ordering (AuctionEnded precedes transfer and must roll back on failure). Retain AuctionAlreadyEnded(), BidNotHighEnough(highestBid), AuctionNotYetEnded(), AuctionEndAlreadyCalled(). Model require branches and omitted events are not observational equivalence. |
| DutchAuction | Original NFT ownership/approval/transfer interaction, price/refund and terminal effects; the existing selfdestruct exclusion is retained pending explicit approval. A substituted sold/winner state is not full-original credit. |
| Ownable, Pausable, Ownable2Step, AccessControl, GovernorCounting | Complete inherited OpenZeppelin import closures, context/caller association, internal and generated APIs, errors, events and transitions, role/interface and Governor dependencies. Governor._execute passes returndata to Address.verifyCallResult (including revert bubbling), unlike multisig/timelock low-level data discard; preserve proposal execution state and log rollback. Flattened fixtures and substituted context are insufficient. |

Every row retains the complete pinned original, metadata, import closure and
all original specifications; no unlisted member is excluded. Proposed joins
between source admission, typed calls, operational frames, model specifications
and compiler observations remain **unapproved and unfrozen**. Needed obligations
are faithful payload/return encoding, actual callee/code association, ordered
invocation and callback effects, complete storage/ledger/log observations and
failure rollback at the correct frame boundary. Preserve both directions of
PassCorrect and keep source, intrinsic model, compiler endpoint, assembled bytes
and external EVM evidence separate. Existing audits `docs/options.md` O1/O8,
`docs/semantic-gaps.md`, `docs/audits/proof-coverage.md` F5 and
the semantics-diffs audit in `docs/audits/semantic-fidelity-tools/` identify boundaries,
not governance execution proofs.

| Module | Its examples |
|---|---|
