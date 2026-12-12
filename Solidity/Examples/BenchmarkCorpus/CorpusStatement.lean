import Solidity.Examples.BenchmarkCorpus.CorpusCensus
import Solidity.Examples.BenchmarkCorpus.Refutations.HashForEther
import Solidity.Examples.BenchmarkCorpus.Refutations.IntegerOverflowMinimal
import Solidity.Examples.BenchmarkCorpus.Refutations.MultiOwnedVulnerable
import Solidity.Examples.BenchmarkCorpus.Refutations.TimeLock
import Solidity.Examples.BenchmarkCorpus.Refutations.WalletRefundNoSub
import Solidity.Examples.Benchmark.Patterns.CircuitBreaker
import Solidity.Examples.Benchmark.Patterns.CommitReveal
import Solidity.Examples.Benchmark.Patterns.Mutex
import Solidity.Examples.Benchmark.Patterns.RateLimiter
import Solidity.Examples.Benchmark.Patterns.StateMachine
import Solidity.Examples.Benchmark.Patterns.TwoStepOwnership
import Solidity.Examples.Benchmark.Patterns.Withdrawal
import Solidity.Examples.Benchmark.Purchase
import Solidity.Examples.Benchmark.SimpleStorage
import Solidity.Examples.Benchmark.SolcVerify.CaseAnalysisSimple
import Solidity.Examples.Benchmark.SolcVerify.DoWhile
import Solidity.Examples.Benchmark.SolcVerify.LoopInvar
import Solidity.Examples.Benchmark.SolcVerify.OldExpr
import Solidity.Examples.Benchmark.SolcVerify.OverflowSpec
import Solidity.Examples.Benchmark.SolcVerify.Simple
import Solidity.Examples.Benchmark.SolcVerify.Storage
import Solidity.Examples.Benchmark.SolcVerify.StructMapping
import Solidity.Examples.Benchmark.SolkeyBench.AccessRestriction
import Solidity.Examples.Benchmark.SolkeyBench.Fund
import Solidity.Examples.Benchmark.SolkeyBench.SendContract
import Solidity.Examples.Benchmark.SolkeyBench.SendingEther
import Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction
import Solidity.Examples.Benchmark.SolkeyBench.Todos
import Solidity.Examples.Benchmark.SolkeyBench.WithdrawalContract
import Solidity.Examples.Benchmark.SolkeyData.ArrayRemoveByShifting
import Solidity.Examples.Benchmark.SolkeyData.ArrayRemoveByShiftingOpen
import Solidity.Examples.Benchmark.SolkeyData.ArrayReplaceFromEnd
import Solidity.Examples.Benchmark.SolkeyData.Enum
import Solidity.Examples.Benchmark.SolkeyData.IterableMapping
import Solidity.Examples.Benchmark.SolkeyData.NestedMapping
import Solidity.Examples.Benchmark.SolkeyGames.EtherGame
import Solidity.Examples.Benchmark.SolkeyGames.EtherStore
import Solidity.Examples.Benchmark.SolkeyGames.KingOfEther
import Solidity.Examples.Benchmark.SolkeyGames.SendEther
import Solidity.Examples.Benchmark.SolkeyMisc.Account
import Solidity.Examples.Benchmark.SolkeyMisc.DocsBallot
import Solidity.Examples.Benchmark.SolkeyMisc.FunctionModifier
import Solidity.Examples.Benchmark.SolkeyMisc.TimeLock
import Solidity.Examples.Benchmark.SolkeyMisc.WETH9
import Solidity.Examples.Benchmark.SolkeyOz.OZCounters
import Solidity.Examples.Benchmark.SolkeyOz.OZMath
import Solidity.Examples.Benchmark.SolkeyOz.OZNonces
import Solidity.Examples.Benchmark.SolkeyOz.OZOwnable2Step
import Solidity.Examples.Benchmark.SolkeyOz.OZPausable
import Solidity.Examples.Benchmark.SolkeyOz.OZReentrancyGuard
import Solidity.Examples.Benchmark.SolkeyOz.SolmateOwned
import Solidity.Examples.Benchmark.Swc.HashForEther
import Solidity.Examples.Benchmark.Swc.HashForEtherFixed
import Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimal
import Solidity.Examples.Benchmark.Swc.IntegerOverflowMinimalFixed
import Solidity.Examples.Benchmark.Swc.MultiOwnedFixed
import Solidity.Examples.Benchmark.Swc.MultiOwnedVulnerable
import Solidity.Examples.Benchmark.Swc.WalletOk
import Solidity.Examples.Benchmark.Swc.WalletRefundNoSub
import Solidity.Examples.Benchmark.Syntax
import Solidity.Examples.Benchmark.TokenExtensions.AllowanceDelta
import Solidity.Examples.Benchmark.TokenExtensions.Burnable
import Solidity.Examples.Benchmark.TokenExtensions.CappedSupply
import Solidity.Examples.Benchmark.TokenExtensions.FeeOnTransfer
import Solidity.Examples.Benchmark.TokenExtensions.RoleMint
import Solidity.Examples.Benchmark.TokenExtensions.VestingWallet
import Solidity.Examples.Benchmark.Tokens.ERC1155
import Solidity.Examples.Benchmark.Tokens.ERC1155Supply
import Solidity.Examples.Benchmark.Tokens.ERC20
import Solidity.Examples.Benchmark.Tokens.ERC20Burnable
import Solidity.Examples.Benchmark.Tokens.ERC20Capped
import Solidity.Examples.Benchmark.Tokens.ERC20Pausable
import Solidity.Examples.Benchmark.Tokens.ERC721
import Solidity.Examples.Benchmark.Tokens.ERC721Burnable
import Solidity.Examples.Benchmark.Tokens.HardhatToken
import Solidity.Examples.Benchmark.Tokens.SolmateERC20

/-! # Candidate statement for `Solidity.Goals.benchmarkCorpus` (draft, unfrozen)

The plan goal `benchmarkCorpus` (`bc-benchmark-corpus`) is still `Unstated`.  This module
proposes one candidate, **corpus verdict closure**, for the separate semantic, interface and
exact-theorem review H7326 requires before binding; it binds nothing and no module imports it
(only the generated root `SolidityExamples.lean`).  Per H9259 the census is split across two
merges: `census1` (with the types, the `md%` notation and `bench_close`) lives in
`Examples/BenchmarkCorpus/CorpusCensus.lean`, `census2` here.  The review chose this shape (H9268):
closure over the proved and refuted verdicts plus the census partition, saying nothing about how
verdicts may change later.

**Census.** `census` has one entry per corpus module under `Solidity.Examples.Benchmark`
and, for every specified function of a corpus contract, its recorded verdict.  A function is
specified when it has a `requires`/`ensures`/`assignable` clause (`specifiedFns`) or when its
module states its obligation `spec[C]{f}` (solc-verify's in-body annotations, contract
invariants).  `f ✓ t` is proved by the theorem `t` (`spec_f` when `t` is omitted), `f ✗ t`
refuted by the theorem `t`, `f ⁇ o` unknown, with `o` the corpus definition of `spec[C]{f}`
where one exists (checked by `rfl` when the entry elaborates).  A module whose fragment row
(`docs/module-map/examples.d/bc-*.md`) records an unknown carries that row verbatim: it records
the stuck goal and the missing closer or rule, also for unknowns that are no `spec[C]{f}` (the
natural-number targets of `Algorithms`, `SignedAbs`'s `abs`, round trips and supply sums).  `Coin`
has no row (its docstring is quoted), and `RoleMint`'s row gives no verdict for `getRoleAdmin`
(appended to the row).  The root `Purchase`, `EtherWallet` and `ERC20` and `ModifierOverride`'s
`f1`–`f4` state solkey's clauses as prose or hand-written `dl` theorems, not as clauses of the
contract: they have no `spec[C]{f}` and no entry.  The proved statement is `⊢ spec[C]{f}`
and the refuted one `¬ ⊢ spec[C]{f}`, elaborated from the contract `C` itself: the obligation
solkey synthesizes, never restated or weakened.  Verdicts concern the modelled contracts only.

**Candidate.** `CorpusVerdictsClosed`: every proved and every refuted entry holds at exactly that
type.  `corpusVerdictsClosed` proves it by citing each named theorem (`bench_close` checks the
theorem's type against the entry).  `#bench_census` fails unless the census modules are exactly
the imported corpus modules and, for every corpus contract, the census lists each function at
most once, every function with clauses, and every function whose obligation a declaration of its
module states: proved, refuted and unknown partition the specified functions.  A refutation by an
unnamed run `example` is no `¬ ⊢ spec[C]{f}` theorem; a refuted entry names its theorem
(`WrappedEther`'s two, `TimeLock.withdraw`, `HashForEther._sendWinnings`,
`IntegerOverflowMinimal.run`, `MultiOwnedVulnerable.newOwner` and `WalletRefundNoSub.refund`
certify the counterexample state of their runs as `f_refuted`).
Coverage and partition are checked by `#bench_census` when this module builds, not stated by the
Prop: binding the candidate must freeze `census` together with the check.  The governance UNKNOWN ledger and the DutchAuction exclusion stay as recorded (`unknownLedger`, below). -/


namespace Solidity.Examples.Benchmark.CorpusStatement

open Lean Elab Term Meta Command Solidity CorpusCensus
open scoped Solidity.Scoped

/-- The census, part two: the corpus modules from `Patterns` on, as recorded. -/
def census2 : List Entry := [
  md% Patterns.CircuitBreaker { CircuitBreaker: [constructor ✓, toggleContractActive ✓, deposit ✓, withdraw ✓] },
  md% Patterns.CommitReveal "Solidity by Example SecuredFindThisHash commit-reveal: constructor and commitSolution proved, getMySolution's guard proved, its returns unspecified (an unnamed tuple cannot be named by a clause); revealSolution retained as unknown (heartbeat exhaustion on string hashes and payment branches)." {
  SecuredFindThisHash: [constructor ✓, commitSolution ✓, getMySolution ✓, revealSolution ⁇ revealSolution_obligation] },
  md% Patterns.Mutex { EtherStore: [deposit ✓, withdraw ✓, getBalance ✓] },
  md% Patterns.RateLimiter "ConsenSys per-period withdrawal limit, timestamp periods: constructor proved; withdraw retained as unknown (repeated-save normalization with the ledger debit)." {
  RateLimiter: [constructor ✓, withdraw ⁇ withdraw_obligation] },
  md% Patterns.StateMachine "Solidity docs StateMachine with timed transitions: forward-only stage clauses for g, h, i proved; bid and reveal retained as unknown (read-after-save stage arithmetic missing in the leaf closer)." {
  StateMachine: [bid ⁇ bid_obligation, reveal ⁇ reveal_obligation, g ✓, h ✓, i ✓] }, md% Patterns.TwoStepOwnership {
  Unitroller: [constructor ✓, _setPendingAdmin ✓, _acceptAdmin ✓] },
  md% Patterns.Withdrawal "Solidity docs WithdrawalContract pull payments: constructor and withdraw proved; becomeRichest retained as unknown (quantified mapping-save leaf against the snapshot)." {
  WithdrawalContract: [constructor ✓, becomeRichest ⁇ becomeRichest_obligation, withdraw ✓] }, md% Purchase { },
  md% SimpleStorage { SimpleStorage: [set ✓, get ✓] }, md% SolcVerify.CaseAnalysisSimple {
  CaseAnalysisSimple: [correct ✓ correct_spec, wrongdefault ✗ wrongdefault_refuted] },
  md% SolcVerify.DoWhile "solc-verify `do … while` invariants; all four unknown (invariant not inductive, or needs an inferred bound)." {
  DoWhile: [f1 ⁇ f1_target, f2 ⁇ f2_target, f3 ⁇ f3_target, f4 ⁇ f4_target] },
  md% SolcVerify.LoopInvar "solc-verify loop invariants with `assert`; two proved, two refuted (`sol_refute`), `forLoop` unknown." {
  LoopInvar: [correct ✓ correct_spec, cannotProveWithoutInvariant ✓ cannotProveWithoutInvariant_spec,
  doesNotHoldOnEntry ✗ doesNotHoldOnEntry_refuted, isNotMaintainedByLoop ✗ isNotMaintainedByLoop_refuted,
  forLoop ⁇ forLoop_target] }, md% SolcVerify.OldExpr { OldExpr: [changeOwnerCorrect ✓ changeOwnerCorrect_spec,
  changeOwnerIncorrect ✗ changeOwnerIncorrect_refuted, increment ✓ increment_spec, constructor ✓ constructor_spec] },
  md% SolcVerify.OverflowSpec { Overflow: [inc ✓ inc_spec, set ✗ set_refuted] }, md% SolcVerify.Simple {
  Simple: [constructor ✓ constructor_spec, add ✓ add_spec, add_incorrect ✗ add_incorrect_refuted,
  add_incorrect_2 ✓ add_incorrect_2_spec] }, md% SolcVerify.Storage { Storage: [changeOwner ✓ changeOwner_spec,
  set ✓ set_spec, update ✓ update_spec, clear ✓ clear_spec, constructor ✓ constructor_spec] },
  md% SolcVerify.StructMapping { C: [f ✓ f_spec] },
  md% SolkeyBench.AccessRestriction "solkey 50a1469 `benchmark/AccessRestriction.sol`, modifiers inlined: `changeOwner` proved. `disown` proved by `LeafExport.AccessRestriction.disown_proved` (owner = 0 after `delAt` (delete), exported to a plain goal). `forceOwnerChange` unknown: `x & 0 == 1` branch not refuted (bitwise-and closer missing) and refund needs the pay ledger rule." {
  AccessRestriction: [changeOwner ✓, disown ✓ Solidity.Examples.Benchmark.LeafExport.AccessRestriction.disown_proved, forceOwnerChange ⁇ forceOwnerChange_obligation] },
  md% SolkeyBench.Fund "solkey 50a1469 `benchmark/Fund.sol`: `withdraw` unknown: cleared share, oldNet debit and mapping frame after save/pay; mapping-frame closure and pay ledger rule missing." {
  Fund: [withdraw ⁇ withdraw_obligation] },
  md% SolkeyBench.SendContract "solkey 50a1469 `benchmark/SendContract.sol`: constructor proved. `becomeRichest` unknown: net debit of the old richest after `pay`; pay ledger rule missing." {
  SendContract: [constructor ✓, becomeRichest ⁇ becomeRichest_obligation] },
  md% SolkeyBench.SendingEther "solkey 50a1469 `benchmark/SendingEther.sol` (`SendEther` only): `sendViaTransfer`, `sendViaSend`, `sendViaCall` unknown: net clauses after `pay(_to, msg.value)`; pay ledger rule missing." {
  SendEther: [sendViaTransfer ⁇ sendViaTransfer_obligation, sendViaSend ⁇ sendViaSend_obligation,
  sendViaCall ⁇ sendViaCall_obligation] },
  md% SolkeyBench.SimpleAuction "solkey 50a1469 `benchmark/SimpleAuction.sol` (solkey variant; distinct from Governance/EnglishAuction): constructor proved. `bid`, `withdraw` unknown: mapping/snapshot closure (and pay for withdraw). `auctionEnd` unknown: pay ledger rule missing." {
  SimpleAuction: [constructor ✓, bid ⁇ bid_obligation, withdraw ⁇ withdraw_obligation,
  auctionEnd ⁇ auctionEnd_obligation] }, md% SolkeyBench.Todos { Todos: [toggleCompleted ✓] },
  md% SolkeyBench.WithdrawalContract "solkey 50a1469 `benchmark/WithdrawalContract.sol`: constructor proved. `becomeRichest` unknown: credit to old richest and mapping frame; `withdraw` unknown: as Fund." {
  WithdrawalContract: [constructor ✓, becomeRichest ⁇ becomeRichest_obligation, withdraw ⁇ withdraw_obligation] },
  md% SolkeyData.ArrayRemoveByShifting "solkey real-world shift-remove with its bounds clause and concrete `test`; both unknown at the loop leaves." {
  ArrayRemoveByShifting: [remove ⁇ removeTarget, test ⁇ testTarget] },
  md% SolkeyData.ArrayRemoveByShiftingOpen "solkey's open variant: full shift specification, unknown (the invariant cannot read the entry state)." {
  ArrayRemoveByShifting: [remove ⁇ removeTarget] },
  md% SolkeyData.ArrayReplaceFromEnd "Swap-with-last removal; length clause and `test` proved, element clauses unknown past `delAt`." {
  ArrayReplaceFromEnd: [remove ⁇ removeTarget, test ✓] }, md% SolkeyData.Enum { Enum: [get ✓, set ✓, cancel ✓,
  reset ✓] },
  md% SolkeyData.IterableMapping "Struct-of-array-and-mappings with three class invariants; every clause by hand, obligations unknown." {
  IterableMapping: [setInMapping ⁇ setInMappingTarget, getFromMap ⁇ getFromMapTarget,
  getKeyAtIndex ⁇ getKeyAtIndexTarget, sizeOfMapping ⁇ sizeOfMappingTarget,
  removeFromMapping ⁇ removeFromMappingTarget] },
  md% SolkeyData.NestedMapping "solkey real-world clauses with the two-key frame; `get` proved, frame cases by hand." {
  NestedMapping: [get ✓, set ⁇ setTarget, remove ⁇ removeTarget] }, md% SolkeyGames.EtherGame { EtherGame: [deposit ✓,
  claimReward ✗ claimReward_refuted] },
  md% SolkeyGames.EtherStore "solkey's re-entrancy victim with the invariant `balances[a] == net(a)`: `deposit` unknown (the quantified invariant after the save and the booking is left to the closer). `withdraw` refuted (`¬ ⊢`, kernel-checked) at a self-call state that satisfies the invariant: the credit is zeroed while the ledger entry stays. The callback re-entrancy is not stated (default payment semantics)." {
  EtherStore: [deposit ⁇ deposit_obligation, withdraw ✗ withdraw_refuted] }, md% SolkeyGames.KingOfEther {
  KingOfEther: [claimThrone ✓, withdraw ✗ withdraw_refuted] }, md% SolkeyGames.SendEther {
  SendEther: [sendViaTransfer ✗ sendViaTransfer_refuted, sendViaSend ✗ sendViaSend_refuted,
  sendViaCall ✗ sendViaCall_refuted] }, md% SolkeyMisc.Account { Account: [deposit ✓, withdraw ✓] },
  md% SolkeyMisc.DocsBallot "solkey real-world `DocsBallot` (Solidity docs delegated Ballot): `giveRightToVote`, `vote` proved. `delegate`, `winningProposal`, `winnerName` unknown: loop leaves print with `‹…›` escapes; closer gaps for struct-member saves under quantifiers and `∃` witnesses." {
  DocsBallot: [giveRightToVote ✓, delegate ⁇ delegate_obligation, vote ✓, winningProposal ⁇ winningProposal_obligation,
  winnerName ⁇ winnerName_obligation] }, md% SolkeyMisc.FunctionModifier { FunctionModifier: [constructor ✓,
  changeOwner ✓, decrement ✓] },
  md% SolkeyMisc.TimeLock "solkey real-world `TimeLock` (0.8 overflow port): `deposit`, `increaseLockTime` proved. `withdraw` refuted by a kernel run: a self-withdrawal books no net debit." {
  TimeLock: [deposit ✓, increaseLockTime ✓, withdraw ✗ withdraw_refuted] },
  md% SolkeyMisc.WETH9 "solkey real-world `WETH9` (canonical WETH, 0.8 port): `deposit`, `approve` proved. `withdraw` unknown: the contract's own `transfer` shadows `address.transfer` in the front end. `transferFrom` unknown: closer exhausts heartbeats on consecutive mapping saves." {
  WETH9: [deposit ✓, withdraw ⁇, approve ✓, transferFrom ⁇ transferFrom_obligation] }, md% SolkeyOz.OZCounters {
  OZCounters: [current ✓, increment ✓, decrement ✓, reset ✓] },
  md% SolkeyOz.OZMath "solkey's OpenZeppelin `Math` port: `tryAdd`, `max`, `min` proved; `trySub`, `tryMul`, `tryDiv`, `tryMod`, `average`, `ceilDiv` unknown, each with its stuck leaf and missing closer law." {
  OZMath: [tryAdd ✓, trySub ⁇ trySub_obligation, tryMul ⁇ tryMul_obligation, max ✓, min ✓, tryDiv ⁇ tryDiv_obligation,
  tryMod ⁇ tryMod_obligation, average ⁇ average_obligation, ceilDiv ⁇ ceilDiv_obligation] },
  md% SolkeyOz.OZNonces "solkey's OpenZeppelin `Nonces` port: `nonces`, `useNonce` proved; `useCheckedNonce` unknown (wrapping add with a Boolean `!=` binding)." {
  OZNonces: [nonces ✓, useNonce ✓, useCheckedNonce ⁇ useCheckedNonce_obligation] }, md% SolkeyOz.OZOwnable2Step {
  OZOwnable2Step: [constructor ✓, owner ✓, renounceOwnership ✓, pendingOwner ✓, transferOwnership ✓,
  acceptOwnership ✓] }, md% SolkeyOz.OZPausable { OZPausable: [constructor ✓, paused ✓, normalProcess ✓,
  drasticMeasure ✓, pause ✓, unpause ✓] }, md% SolkeyOz.OZReentrancyGuard { OZReentrancyGuard: [callback ✓,
  countLocalRecursive ✓, guardedCheckEntered ✓, unguardedCheckNotEntered ✓, constructor ✓] },
  md% SolkeyOz.SolmateOwned { SolmateOwned: [constructor ✓, setOwner ✓] },
  md% Swc.HashForEther "SWC-100 `visibility_not_set.sol`, default visibility written `public`: `_sendWinnings` (pays only a winner, `uint32(msg.sender) == 0`) refuted by a run paying account 1. `withdrawWinnings` proved." {
  HashForEther: [_sendWinnings ✗ _sendWinnings_refuted, withdrawWinnings ✓] }, md% Swc.HashForEtherFixed {
  HashForEther: [withdrawWinnings ✓] },
  md% Swc.IntegerOverflowMinimal "SWC-101 `integer_overflow_minimal.sol` (registry 1b62270), 0.4 wrapping `-=` as `unchecked`: `run` (`count == \\old(count) - input`) refuted by a kernel-checked run from `count = 1` wrapping to 2^256-1." {
  IntegerOverflowMinimal: [run ✗ run_refuted] }, md% Swc.IntegerOverflowMinimalFixed {
  IntegerOverflowMinimal: [run ✓] }, md% Swc.MultiOwnedFixed { MultiOwnable: [constructor ✓, newOwner ✓,
  deleteOwner ✓] },
  md% Swc.MultiOwnedVulnerable "SWC-105 `multiowned_vulnerable.sol`, `onlyOwner` missing on `newOwner`: `newOwner` (only an owner adds owners) refuted by a run where a non-owner makes itself owner. Constructor and `deleteOwner` proved." {
  MultiOwnable: [constructor ✓, newOwner ✗ newOwner_refuted, deleteOwner ✓] },
  md% Swc.WalletOk "SWC-105 `wallet_01_ok.sol`: constructor, `withdraw`, `refund`, `migrateTo` proved. `deposit` proved by `LeafExport.WalletOk.deposit_proved` (its one leaf exported to a plain goal and closed by `omega`)." {
  Wallet: [constructor ✓, deposit ✓ Solidity.Examples.Benchmark.LeafExport.WalletOk.deposit_proved, withdraw ✓, refund ✓, migrateTo ✓] },
  md% Swc.WalletRefundNoSub "SWC-105 `wallet_02_refund_nosub.sol`: `refund` (`balances[msg.sender] == 0`) refuted by a run that pays and keeps the credit. Constructor, `withdraw`, `migrateTo` proved. `deposit` proved by `LeafExport.WalletRefundNoSub.deposit_proved` (as in WalletOk)." {
  Wallet: [constructor ✓, deposit ✓ Solidity.Examples.Benchmark.LeafExport.WalletRefundNoSub.deposit_proved, withdraw ✓, refund ✗ refund_refuted, migrateTo ✓] },
  md% Syntax { },
  md% TokenExtensions.AllowanceDelta "Pinned OpenZeppelin 4.9.6 `increaseAllowance`/`decreaseAllowance` with `allowance`/`_approve`. Getter and `_approve` proved. `increaseAllowance`: unknown as one obligation (disjunctive two-key frame), every clause proved as a component. `decreaseAllowance`: unknown at guarded unchecked subtraction; frames proved." {
  AllowanceDelta: [allowance ✓ allowance_obligation, _approve ✓ approve_obligation,
  increaseAllowance ⁇ increaseAllowance_obligation, decreaseAllowance ⁇ decreaseAllowance_obligation] },
  md% TokenExtensions.Burnable "Pinned OpenZeppelin 5.0.2 `ERC20Burnable` over the `_update` hub. `_approve` proved. `_spendAllowance`, `_burn`, `burn`, `burnFrom`: unknown at guarded unchecked subtractions; burn frame and infinite allowance proved." {
  ERC20Burnable: [_approve ✓ approve_obligation, _spendAllowance ⁇ spendAllowance_obligation,
  _burn ⁇ burnCore_obligation, burn ⁇ burn_obligation, burnFrom ⁇ burnFrom_obligation] },
  md% TokenExtensions.CappedSupply "Pinned OpenZeppelin 5.0.2 `ERC20Capped` (post-`_update` cap check). Constructor and `cap` proved. `_update`, `_mint`: unknown (cap bound beside unchecked saves, wrapped credit); mint supply and frame proved." {
  ERC20Capped: [constructor ✓ constructor_obligation, cap ✓ cap_obligation, _update ⁇ update_obligation,
  _mint ⁇ mint_obligation] },
  md% TokenExtensions.FeeOnTransfer "Pinned weird-erc20 `TransferFeeToken` (fee credited to the `balanceOf[address(0)]` sink). Constructor proved. `transferFrom`, `transfer`: unknown at the three-slot balance-sum leaf; exact src/dst/sink effects, supply, frame and allowance spend proved as components." {
  TransferFeeToken: [constructor ✓ constructor_obligation, transferFrom ⁇ transferFrom_obligation,
  transfer ⁇ transfer_obligation] },
  md% TokenExtensions.RoleMint "Pinned OpenZeppelin 4.9.6 `ERC20PresetMinterPauser.mint` with AccessControl roles. `hasRole`, `_grantRole`, `grantRole` proved. `_mint` proved by `LeafExport.RoleMint.mint_proved` (the unchecked credit, exported to a plain goal). `mint`: unknown at the unchecked balance credit; role guard, supply and frame proved. `getRoleAdmin`: no verdict recorded (no theorem or obligation names it)." {
  RoleMint: [hasRole ✓ hasRole_obligation, getRoleAdmin ⁇, _grantRole ✓ grantRoleCore_obligation,
  grantRole ✓ grantRole_obligation, _mint ✓ Solidity.Examples.Benchmark.LeafExport.RoleMint.mint_proved, mint ⁇ mint_obligation] },
  md% TokenExtensions.VestingWallet "Pinned OpenZeppelin 5.0.2 `VestingWallet` ether release. Constructor and `end` proved. `_vestingSchedule`: unknown (ternary, nonlinear bound), before-start clause proved. `release`: unknown at the payment update." {
  VestingWallet: [constructor ✓ constructor_obligation, end_ ✓ end_obligation,
  _vestingSchedule ⁇ vestingSchedule_obligation, release ⁇ release_obligation] },
  md% Tokens.ERC1155 "Pinned OpenZeppelin 5.0.2 callback-free `_update` core. `balanceOf`, `isApprovedForAll` proved. `_setApprovalForAll`, `setApprovalForAll`: unknown two-key frames. `_update`: unknown memory length lower bound, quantified snapshot frame and filtered prefix-sum invariant/update laws (duplicates, self-transfer and zero-address cases retained)." {
  ERC1155: [balanceOf ✓ balance_obligation, isApprovedForAll ✓ approved_obligation,
  _setApprovalForAll ⁇ setCore_obligation, setApprovalForAll ⁇ set_obligation, _update ⁇ batchFrame_obligation] },
  md% Tokens.ERC1155Supply "Pinned OpenZeppelin 4.9.6 per-id supply tracking. `totalSupply`, `exists` proved; `_beforeTokenTransfer` unknown at memory-array length bound, absent-id loop frame and the inexpressible filtered-sum effect." {
  ERC1155Supply: [totalSupply ✓ totalSupply_obligation, «exists» ✓ exists_obligation,
  _beforeTokenTransfer ⁇ hook_obligation] },
  md% Tokens.ERC20 "Pinned Solidity by Example ERC20. Full `transfer`, `_mint`, `_burn`, `mint`, `burn` clauses/frames proved. `approve` proved by `LeafExport.ERC20.approve_proved` (the guarded two-key allowance frame, exported to a plain goal). `transferFrom`: unknown guarded two-key allowance frame. Supply equals finite-support balance sum: unknown sum syntax/update laws; approve normal-termination diamond proved; six other no-overflow diamonds unknown at checked-update definedness/range propagation." {
  ERC20: [transfer ✓ transfer_obligation, approve ✓ Solidity.Examples.Benchmark.LeafExport.ERC20.approve_proved,
  transferFrom ⁇ transferFrom_obligation,
  _mint ✓ mintCore_obligation, _burn ✓ burnCore_obligation, mint ✓ mint_obligation, burn ✓ burn_obligation] },
  md% Tokens.ERC20Burnable "Pinned OpenZeppelin 4.9.6 burn/burnFrom, finite/infinite allowance spending and base burn; exact unchecked supply-underflow case retained. All four full obligations unknown at guarded two-key frames and wrapped-subtraction piecewise normalization; infinite-allowance component proved separately." {
  ERC20Burnable: [_spendAllowance ⁇ allowance_obligation, _burn ⁇ burnCore_obligation, burn ⁇ burn_obligation,
  burnFrom ⁇ burnFrom_obligation] },
  md% Tokens.ERC20Capped "Pinned OpenZeppelin 4.9.6 cap constructor/getter and inlined capped base mint; exact unchecked balance-addition cases retained. Constructor and cap getter proved; full mint unknown at wrapped-add piecewise normalization/frame closure. Cap-bound component proved separately; no reachable supply-sum premise assumed." {
  ERC20Capped: [constructor ✓ constructor_obligation, cap ✓ cap_obligation, _mint ⁇ mint_obligation] },
  md% Tokens.ERC20Pausable "Pinned OpenZeppelin 4.9.6 pausable transfer, flattened. Constructor, `paused`, both guards, `_pause`, `_unpause` and the transfer hook proved; `_transfer`, `transfer` unknown at unchecked word effects; no-transfer-while-paused component proved separately." {
  ERC20Pausable: [constructor ✓ constructor_obligation, paused ✓ paused_obligation,
  _requireNotPaused ✓ requireNotPaused_obligation, _requirePaused ✓ requirePaused_obligation, _pause ✓ pause_obligation,
  _unpause ✓ unpause_obligation, _beforeTokenTransfer ✓ hook_obligation, _transfer ⁇ transferCore_obligation,
  transfer ⁇ transfer_obligation] },
  md% Tokens.ERC721 "Pinned Solidity by Example non-safe ERC721 core. `ownerOf`, `balanceOf`, `approve`, `getApproved`, `transferFrom`, `_mint`, `_burn` proved, including unique owner slot, transfer approval clearing and frames. `setApprovalForAll`: unknown two-key frame; `_isApprovedOrOwner`: unknown short-circuit Boolean equivalence. Aggregate owner-count invariant and safe receiver callbacks unproved." {
  ERC721: [ownerOf ✓ ownerOf_obligation, balanceOf ✓ balanceOf_obligation, setApprovalForAll ⁇ operator_obligation,
  approve ✓ approve_obligation, getApproved ✓ getApproved_obligation, _isApprovedOrOwner ⁇ authorized_obligation,
  transferFrom ✓ transfer_obligation, _mint ✓ mint_obligation, _burn ✓ burn_obligation] },
  md% Tokens.ERC721Burnable "Pinned OpenZeppelin 4.9.6 authorized NFT burn with owner/approval deletion, former-owner count and full frame; unchecked zero-count case retained. Full burn obligation unknown at guarded wrapped-subtraction/old-owner normalization; owner/approval-clearing component proved separately." {
  ERC721Burnable: [burn ⁇ burn_obligation] },
  md% Tokens.HardhatToken "Pinned Hardhat tutorial Token. Constructor, `transfer` (funds guard, exact debit/credit, self-transfer, frame) and `balanceOf` proved. Supply sum and its two-account conservation corollary unknown." {
  HardhatToken: [constructor ✓ constructor_obligation, transfer ✓ transfer_obligation,
  balanceOf ✓ balanceOf_obligation] },
  md% Tokens.SolmateERC20 "Pinned Solmate ERC20 (checked debit, unchecked credit, infinite-allowance shortcut). All five full obligations unknown at guarded two-key frames and wrapped-add/sub piecewise normalization; approve result/written slot proved separately." {
  SolmateERC20: [approve ⁇ approve_obligation, transfer ⁇ transfer_obligation, transferFrom ⁇ transferFrom_obligation,
  _mint ⁇ mint_obligation, _burn ⁇ burn_obligation] }
]

/-- The census of the benchmark corpus, by module. -/
def census : List Entry := census1 ++ census2

/-- **Candidate statement (corpus verdict closure).** Every proved and every refuted census
entry holds at its exact type. -/
def CorpusVerdictsClosed : Prop := AllHold Entry.Holds census1 ∧ AllHold Entry.Holds census2

/-- The candidate holds over the landed corpus: each conjunct is the named corpus theorem. -/
theorem corpusVerdictsClosed : CorpusVerdictsClosed := ⟨census1Closed, by bench_close⟩

/-! ## The census check -/

/-- The census entries of the contract constant `c`, empty when it is not listed. -/
def censusSpecs (c : Lean.Name) : List CorpusCensus.Spec :=
  census.flatMap fun e => e.contracts.flatMap fun u => if u.name == c then u.specs else []

/-- The census lists each function of `C` (constant `c`) at most once, every function with
clauses, and otherwise only functions of `C` whose verdict names a corpus declaration. -/
def contractOk (C : Contract) (c : Lean.Name) : Bool :=
  let fns := (censusSpecs c).map (·.fn)
  fns.eraseDups.length == fns.length && (specifiedFns C).all fns.contains &&
    (censusSpecs c).all fun s => (allFns C).contains s.fn &&
      ((specifiedFns C).contains s.fn || !(s.verdict matches .unknown none))

/-- Fails when a declaration of the modules `mods` (`c`'s and the imported `Solidity.Examples`
modules importing it, such as `GovernanceLeaves.ModelLeaves`) states the
obligation of a function of `c` that the census omits (a theorem of type `⊢ spec[c]{f}` or
`¬ ⊢ spec[c]{f}`, or a definition equal to `spec[c]{f}`), or proves or refutes one it records as
unknown. A function whose obligation does not elaborate has no such declaration. -/
def obligationCheck (c : Lean.Name) (fns : List String) (mods : List Lean.Name) :
    TermElabM Unit := do
  let env ← getEnv
  let decls := mods.flatMap fun m => (env.getModuleIdx? m).toList.flatMap fun j =>
    env.header.moduleData[j.toNat]!.constNames.toList.filterMap fun n => match env.find? n with
      | some (.thmInfo t) =>
        if t.type.isAppOf ``Proves || t.type.isAppOfArity ``Not 1 then some (n, t.type, true) else none
      | some (.defnInfo d) => if d.type.isAppOf ``Fml then some (n, d.value, false) else none
      | _ => none
  for f in fns do
    let listed := (censusSpecs c).find? (·.fn == f)
    if listed.any fun s => !(s.verdict matches .unknown _) then continue
    let (cid, fid) := (mkCIdent c, mkIdent (.mkSimple f))
    let saved ← getThe Core.State
    let r ← try
        let φ ← elabTerm (← `(spec[$cid]{ $fid })) none
        let p ← elabTerm (← `(⊢ spec[$cid]{ $fid })) none
        synthesizeSyntheticMVarsNoPostponing
        pure (some (← instantiateMVars φ, ← instantiateMVars p))
      catch _ => pure none
    let failed := (← getThe Core.State).messages.toList.length != saved.messages.toList.length
    modifyThe Core.State fun s => { s with messages := saved.messages }
    let some (φ, p) := r | continue
    if failed then continue
    for (n, e, isThm) in decls do
      -- unfold the corpus's obligation definitions, then compare up to instances
      let e ← deltaExpand e fun d => decls.any fun (d', _, isThm') => d == d' && !isThm'
      let eq a b := withTransparency .instances <| isDefEq a b
      if (← eq e p) || (← eq e (mkNot p)) || (listed.isNone && !isThm && (← eq e φ)) then
        throwError "{c}: {n} states the obligation of `{f}`, which the census {
        if listed.isNone then "omits" else "records as unknown"}"

/-- `a` and `b` hold the same elements, each once. -/
def sameOnce (a b : List Lean.Name) : Bool :=
  a.length == b.length && a.eraseDups.length == a.length && a.all b.contains

/-- The recorded verdict kind of `f` in the contract `c`. -/
def verdictOf (c : Lean.Name) (f : String) : String :=
  match (census.flatMap (·.contracts)).find? (·.name == c) |>.bind (·.specs.find? (·.fn == f)) with
  | some s => s.verdict.kind | none => "absent"

/-- Counts of modules, proved, refuted and unknown entries. -/
def censusCounts : Nat × Nat × Nat × Nat :=
  let vs := census.flatMap fun e => e.contracts.flatMap fun u => u.specs.map (·.verdict.kind)
  (census.length, vs.count "proved", vs.count "refuted", vs.count "unknown")

/-- Fails unless the census modules are exactly the imported corpus modules, each census contract
is a contract constant of its module, every corpus contract passes `contractOk` and
`obligationCheck`, and `corpusVerdictsClosed` rests on the standard axioms only. -/
elab "#bench_census" : command => do
  let env ← getEnv
  let corpus := env.header.moduleNames.toList.filter fun m =>
    (`Solidity.Examples.Benchmark).isPrefixOf m && m != `Solidity.Examples.BenchmarkCorpus.CorpusCensus
  elabCommand (← `(#guard sameOnce (census.map (·.module)) $(quote corpus)))
  let mut pairs : List (Lean.Name × Lean.Name) := []
  let mut fns : Array Term := #[]
  for m in corpus do
    let some i := env.getModuleIdx? m | throwError "no module {m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      if (env.find? c).any (·.type == .const ``Contract []) then
        pairs := (m, c) :: pairs
        elabCommand (← `(#guard contractOk $(mkCIdent c) $(quote c)))
        let mods := env.header.moduleNames.toList.filter fun k => k == m ||
          (`Solidity.Examples).isPrefixOf k && ((env.getModuleIdx? k).any fun j =>
            env.header.moduleData[j.toNat]!.imports.any (·.module == m))
        fns := fns.push (← `(($(quote c), allFns $(mkCIdent c), $(quote mods))))
  elabCommand (← `(#eval ([$fns,*] : List (Lean.Name × List String × List Lean.Name)).forM
    fun (c, fs, ms) => obligationCheck c fs ms))
  elabCommand (← `(#guard census.all fun e => e.contracts.all fun u =>
    ($(quote pairs) : List (Lean.Name × Lean.Name)).contains (e.module, u.name)))
  let axs ← liftCoreM <| collectAxioms ``corpusVerdictsClosed
  unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "corpusVerdictsClosed uses {axs}"


#bench_census

#guard censusCounts == (158, 285, 19, 138)

/-! ## The governance UNKNOWN ledger and the DutchAuction exclusion, as recorded

`docs/module-map/examples.d/bc-gov-source-support.md`, "Retained model-obligation ledger" and the
DutchAuction row; the verdicts above concern the governance models only. -/

/-- The retained model-obligation ledger: obligation, observation to preserve, model status.
Its Multisig rows predate `ModelLeaves.submit_retained` and `confirm_retained`, which the same
fragment names the whole-obligation endpoints (`⊢ Multisig.submit_obligation`,
`⊢ Multisig.confirm_obligation`): the census records those two as proved by them. -/
def unknownLedger : List (String × String × String) := [
  ("Multisig.submit", "Fresh-ID mapping initialization at the old transaction count",
    "`submit_obligation` remains UNKNOWN."),
  ("Multisig.confirm", "Old/new Boolean flag, owner disjunction and old count",
    "`confirm_obligation` remains UNKNOWN."),
  ("EnglishAuction.bid", "Snapshot-dependent old-bidder refund key",
    "`spec_bid` is already a theorem; the historical pending status is not current."),
  ("EnglishAuction.withdraw", "Payment/oldNet and failure-credit restoration",
    "`spec_withdraw` is already a theorem; retain its full specification."),
  ("EnglishAuction.auctionEnd", "Symbolic recipient and oldNet",
    "`spec_auctionEnd` is already a theorem; retain its full specification.")]

/-- The original-source verdict for the governance families. -/
def originalSourceVerdict : String :=
  "The complete original-source support verdict for every family above remains UNKNOWN. Neither \
  these existing model theorems nor the historical count of accepted model declarations \
  discharges complete-original admission and execution. Retain originals, their full import \
  closure, explicit declarations and inherited or generated obligations; flattened or reduced \
  fixtures cannot replace them."

/-- The DutchAuction exclusion. -/
def dutchAuctionExclusion : String :=
  "Original NFT interaction and sale behavior; the selfdestruct exclusion remains until \
  explicitly approved. Substituted sold/winner state and transfers earn no full-original credit."

open Solidity.Examples.Benchmark.Governance in
#guard [verdictOf ``Multisig.Multisig "submit", verdictOf ``Multisig.Multisig "confirm",
  verdictOf ``EnglishAuction.EnglishAuction "bid", verdictOf ``EnglishAuction.EnglishAuction "withdraw",
  verdictOf ``EnglishAuction.EnglishAuction "auctionEnd", verdictOf ``DutchAuction.DutchAuction "buy"]
  == ["proved", "proved", "proved", "proved", "proved", "unknown"]

end Solidity.Examples.Benchmark.CorpusStatement
