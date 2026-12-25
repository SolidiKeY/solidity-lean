
### Complete-original governance admission review

This packet extends the retained governance original-source support boundary;
it supplies no implementation, approval or complete-original verification credit.
Every original-source verdict remains **UNKNOWN**. Single-writer Source ownership, the
frozen Core ExtCall, the DutchAuction selfdestruct exclusion and the live model-leaves
scope remain unchanged. The parent must compose admission with the independent
observation and theorem packets and retain all remaining acceptance obligations.
The canonical `Solidity.Goals.benchmarkCorpus` remains read-only and Unstated;
this review does not bind its statement.

Reuse the retained `docs/module-map/examples.d/bc-gov-source-support.md` and
the retained producer inventory, whose retained bytes match SHA256
`51519b19fd43a19e6b193624056596e8865320e0fac8df098e99e244fbf8f877`.
This is prerequisite evidence, not a rebuilt inventory or a replay of its old
lease/plan-edit instructions. Its five model obligations and the support
fragment's complete-original ledger remain intact.

#### Retained originals and their call sites

The retained report-4 packet at private evidence commit
`d919fb9ba95a59e0cf14384fda1d472b2e26d148` supplies seven primary source files,
59 primary explicit declaration records and a 13-file OpenZeppelin v4.9.6
import closure. All 20 source-file entries match the existing ledger's hashes and retained
checksum manifest; every relative OpenZeppelin import resolves within that closure.
This checks retained bytes, not upstream execution or a newly rebuilt inventory.
The original declaration ledger, including inherited/generated obligations,
is preserved. Detailed source anchors and provenance stay in private evidence.

| Retained original | Concrete admission requirement (original verdict UNKNOWN in every row) |
| --- | --- |
| MultiSigWallet | `submitTransaction(address,uint256,bytes memory)` stores arbitrary data; `executeTransaction(uint256)` sets executed before `transaction.to.call{value: transaction.value}(transaction.data)` and requires success. Empty-calldata send cannot replace this payload or its failure/rollback behavior. Arbitrary owner arrays, confirmations, revocation, getters and events remain obligations. |
| TimelockController | `execute(address,uint256,bytes calldata,bytes32,bytes32)` and batch execution reach `_execute(address,uint256,bytes calldata)` and `target.call{value:value}(data)`. Hashes, roles, predecessors, batches, post-call readiness, self-only delay changes and receiver interfaces remain required; explicit model IDs or owner-only transfers are insufficient. |
| DutchAuction | `buy() external payable` invokes `IERC721.transferFrom(address,address,uint256) external`, refunds with payable-address transfer, then `selfdestruct(seller)`. The interface's declaration is not active-contract callee association. The selfdestruct exclusion is preserved; sold/winner state or seller transfer is no substitute. |
| SimpleAuction (the selected EnglishAuction source) | `withdraw() external returns (bool)` uses payable(msg.sender).send(amount), restores pendingReturns on failure and returns false; `auctionEnd() external` marks ended, emits, then transfers highestBid to beneficiary. Typed scalar payment admission does not prove complete errors/events/callback/rollback observations. The separate BlindAuction example in the retained RST is not the selected contract. |
| Ballot (delegated voting) | `delegate(address) external` follows delegation chains with cycle guards and storage aliases; `winnerName() external view returns (bytes32)` calls winningProposal and reads stored proposal names. There is no low-level payment call to replace; omitting delegation, names or failure paths still fails complete-original coverage. |
| Ownable, Pausable and AccessControl | Retained inheritance and import closure include Context, IAccessControl, ERC165/IERC165, Strings and Math/SignedMath; Timelock also imports ERC721/ERC1155 receiver interfaces. Context._msgData() returns msg.data, explicitly excluded by Source member status; Strings/Math retain assembly bodies. Ownable.transferOwnership(address) changes ownership, not Ether balances. Modifiers, role administration, errors/events and inherited APIs must survive admission and elaboration. A flattened owner/storage model is insufficient. |

Ownable2Step and GovernorCounting original files and their complete import
closures are absent from this retained packet: their historical original
artifacts are **UNVERIFIABLE**, not reconstructed from local Lean/DSL fixtures
or fetched current replacements. Their support-fragment obligations remain
UNKNOWN. The 13-file closure does not certify these additional families.

#### Existing admission boundaries

Paths below are relative to `Solidity/`. These are distinct producers, not a
single certified source-to-model pipeline.

| Producer and existing declaration | Accepted/refused boundary |
| --- | --- |
| `Source/Resolve.lean`, `Env.resolve (E : Env) (locals : List String) (scope : Option String) (x : String) : Option Denot` | Locals, declarations, then builtin name recognition; no status check. `Builtin.status` excludes selfdestruct. `addressMemberStatus` excludes call/delegatecall/staticcall; the value option label does not admit a payload call. |
| `Source/Infer.lean`, `tryMagic`, `Typed.inferN`; `Source/ExpressionTyping.lean`, `Builtin.callTy` | Magic members require admitted member status, member type and context guards (including msg.value). Named builtin calls require admitted status and a successful call type. No selfdestruct call type is provided. Namespace recognition does not admit all namespace members. |
| `Source/ExpressionTyping.lean`, `Typed.transfer`, `Typed.send`; `Source/Infer.lean`, member-call arm | A payable-address receiver and one argument implicitly convertible to uint256 yield empty tuple / Boolean respectively. Nonpayable receiver, wrong arity/type or other address calls refuse. |
| `Source/ExpressionTyping.lean`, `Typed.extCall`, `Typed.extCallValue`, `extOverloads`, `Decl.fnSig` | Contract receiver, typed arguments, exactly one argument-compatible public/external overload and a signature yield `STy.ret rs`. The value variant additionally requires implicit uint256 value and payable mutability, with exactly the single named value option. This is typing, not foreign callee-closure certification. |
| `Syntax/Grammar.lean`, `expandStmt`; `Syntax/Raw.lean`, `RawStmt.send (T : Option RawTy) (x r a : RawExpr) (full : Bool)` | The special `(ok,) = r.call{value:a}("")` and Boolean-declaration forms produce send with full=true. Nonempty literal calldata is explicitly refused. The node has no payload field; bare discarded send is not read. |
| `Syntax/Scoped.lean`, `Stmt.transfer (r a : Val C Γ .uint) : Stmt C Γ Γ`, `Stmt.send (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) (full : Bool) : Stmt C Γ Γ` | Intrinsic payment operands are uint values, distinct from Source payable-address typing. `Syntax/Elab/Arms.lean` checks operands and the Boolean send destination. |
| `Syntax/Elab/Stmt.lean`, `callValueWith`, `elabValueCallWith` | External member dispatch looks up the function in active `C.funs` and requires primitive returns; missing function refuses. Empty-calldata self-receive specialization creates a receive call with no arguments, otherwise send with full=true (a model flag, not a physical-gas theorem). Neither path establishes arbitrary original payload or foreign API association. |

`Syntax/Scoped.lean` already defines `ExtCall (C : Contract) (Γ : Ctx)` with
`addr : Simple C Γ .uint`, `fn : Name`, `args : List (ExtArg C Γ)`,
`mode : CallMode`, and `invocation : InvocationId`. Its existence is not an
original payload producer law. The frozen oracle key ignores mode/invocation
(`StaticInvocation.inheritCall_key` in `Semantics/StaticInvocation.lean`),
but additive consumers already read them: `StaticInvocation.inheritCall`
propagates static mode, and `ExecS.static_tryOk_of_storage_frame` in
`Calculus/StaticInvocation.lean` requires mode and invocation-site hypotheses.
These conditional intrinsic frame/transport declarations do not authenticate
an original call site or establish payload/ABI association. No replacement
or extension is authorized here.
Raw/scoped require, assert, revert and revert-data paths are not selfdestruct.
`Stmt.assumeFalse` is explicitly non-source assumed-away execution and cannot
replace original termination.

`Source/ExpressionTyping.lean`, `Builtin.callTy` accepts require/assert of
one Boolean, require of Boolean plus stringy reason, and revert of zero
arguments or one stringy reason, returning `Option.some (.tuple [])`;
other shapes fall through to none. In `Syntax/Raw.lean`, `RawStmt.require`
and `RawStmt.assert` take `RawExpr`, `revert` has no argument and
`ret (e : Option RawExpr)` is lowered away during function inlining.
In `Syntax/Scoped.lean`, `Stmt.require`/`assert` take `Val C Γ .bool`
and return `Stmt C Γ Γ`; `revert` has that result without an operand,
while `revertData (d : List (RevPart C Γ))` carries encoded data.
`Syntax/Elab/Arms.lean`'s assertion, literal-message and custom-error branches retain
encoded panic/error data conditionally on selfFrame/retainFailureData;
outside that context they can reduce to plain failure. The separate revertReason
and revertRaw paths retain memory/literal byte data; this is not a blanket
claim that every reason is erased. Existing data-bearing
constructors therefore do not establish original error-observation preservation.
`Semantics/Run.lean` defines `TRes α := Except THalt α`, with THalt cases
revert, panic, diverge, exhausted and revertWith bytes. `THalt.data` returns
bytes only for revertWith. Exhaustion, divergence, revert and successful
return must not be relabelled as successful selfdestruct termination.

`Semantics/Run.lean` also defines `TRun.transfer (r a : Val C Γ .uint) :
TStep C Γ Γ` and `TRun.send (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) :
TStep C Γ Γ`. Both evaluate receiver then amount. `State.canPay` checks
funding and the send-key entry of the transaction's external response table
(absent entry or an ok response accepts when funded);
transfer refusal reverts, while `sendT` on refusal leaves balance/net unchanged and
sets the Boolean false. `ExtCall.keyT` constructs a typed receiver/name/argument
key, not original calldata bytes. These executable model definitions do not
prove physical gas, external-world response adequacy or original callback behavior.

#### Unapproved producer requirements

The audit `docs/audits/prior-art-lowering.md` (actual-output association/F3) requires association with the actual successful
producer output, including state/freshness and failure, rather than a selected
intrinsic program. The audit `docs/audits/frontend-interfaces.md` (CallChecks and Faithful) separates declaration-table
checks from authentic compiler execution and complete source resolution. The
machine-semantics audit in `docs/audits/semantic-fidelity-tools/` (Calls and
Terminal snapshots/journals) retains gas/depth, real callee reachability,
payment rollback and terminal-observation adequacy as external obligations.
These audits supply review criteria, not laws for these governance originals.

Required signatures and laws remain open: complete pinned source/import-closure
to admitted declarations; admitted Source to actual elaborated output; actual
foreign receiver/callee and inherited ABI association; arbitrary payload and
return/error bytes; payment failure, rollback and callback observations; and
original termination/continuation observations. Their inputs, observations,
quantifiers and forward/backward PassCorrect obligations require owner review.
No signature, premise, semantic choice or exclusion is selected or frozen here.
Missing historical artifacts are **UNVERIFIABLE**, never reconstructed.

Required signature questions for the parent/owners (proposal content remains
unapproved; routing responses below supply no implementation authorization):

- **GOV-SIG-1** [Source/ExpressionTyping Typed.extCall; Syntax/Elab/Stmt callValueWith;
  Source single-writer ownership; frozen Core ExtCall]: Which next-step review route establishes actual foreign-callee,
  import-closure and arbitrary-payload association while preserving frozen
  ExtCall and every original verdict UNKNOWN? **A:** commission owners to
  propose an association law over existing producers, with no implementation
  or semantic approval. **B:** defer that signature proposal and keep
  complete-original admission blocked.
- **GOV-SIG-2** [Syntax/Elab/Arms failure-data context; Semantics/Run THalt;
  DutchAuction exclusion]: Which next-step review route establishes transfer
  failure/rollback/callback and termination observations for complete originals?
  **A:** commission the separately owned observation/theorem packets to propose
  exact law inputs, outputs and forward/backward obligations, preserving the
  selfdestruct exclusion and all original verdicts UNKNOWN. **B:** defer those
  signature proposals and retain the original-observation gap.

The GOV-SIG-1 response applies R11: an additive
versioned v2 may be considered beside frozen v1, preserving every v1 body and
statement, with owner review and normal gates; changing v1 still requires a
question. This procedural route does not select or approve a signature,
semantic law, premise or exclusion. No v2 is defined by this packet.
The GOV-SIG-2 response selects A through the existing separately
owned bc-gov-observation-review and bc-gov-contract-review packets, without
duplicate work. Their proposals still need separate approval; this supplies
no semantics, signature, premise or implementation approval and preserves
original UNKNOWN verdicts and the DutchAuction exclusion.
Neither routing response changes this lane's scope. These dependencies do not transfer the parent's ownership.

| Module | Its examples |
|---|---|
