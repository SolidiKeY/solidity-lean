import Solidity.Examples.Benchmark.Algorithms.BinarySearch
import Solidity.Examples.Benchmark.Algorithms.Division
import Solidity.Examples.Benchmark.Algorithms.FastExponentiation
import Solidity.Examples.Benchmark.Algorithms.Fibonacci
import Solidity.Examples.Benchmark.Algorithms.FindIndex
import Solidity.Examples.Benchmark.Algorithms.Gcd
import Solidity.Examples.Benchmark.Algorithms.InsertionSort
import Solidity.Examples.Benchmark.Algorithms.LeafKit
import Solidity.Examples.Benchmark.Algorithms.LinearSearch
import Solidity.Examples.Benchmark.Algorithms.Maximum
import Solidity.Examples.Benchmark.Algorithms.Reverse
import Solidity.Examples.Benchmark.Algorithms.Sum
import Solidity.Examples.Benchmark.Bytes.ByteAt
import Solidity.Examples.Benchmark.Bytes.Bytes32Cast
import Solidity.Examples.Benchmark.Bytes.ConcatLength
import Solidity.Examples.Benchmark.Bytes.EncodePackedLength
import Solidity.Examples.Benchmark.Bytes.HexDigit
import Solidity.Examples.Benchmark.Bytes.SliceCopy
import Solidity.Examples.Benchmark.Bytes.StringEquality
import Solidity.Examples.Benchmark.Coin
import Solidity.Examples.Benchmark.Counter
import Solidity.Examples.Benchmark.DataStructures.BitMap
import Solidity.Examples.Benchmark.DataStructures.EnumerableSet
import Solidity.Examples.Benchmark.DataStructures.LinkedList
import Solidity.Examples.Benchmark.DataStructures.Queue
import Solidity.Examples.Benchmark.DataStructures.RingBuffer
import Solidity.Examples.Benchmark.DataStructures.Stack
import Solidity.Examples.Benchmark.Defi.ConstantProduct
import Solidity.Examples.Benchmark.Defi.ERC4626
import Solidity.Examples.Benchmark.Defi.Escrow
import Solidity.Examples.Benchmark.Defi.FixedRateVault
import Solidity.Examples.Benchmark.Defi.PaymentSplitter
import Solidity.Examples.Benchmark.Defi.RefundEscrow
import Solidity.Examples.Benchmark.Defi.StakingPool
import Solidity.Examples.Benchmark.Defi.StakingRewards
import Solidity.Examples.Benchmark.Defi.UniswapV2Library
import Solidity.Examples.Benchmark.Defi.VestingWallet
import Solidity.Examples.Benchmark.Defi.WrappedEther
import Solidity.Examples.BenchmarkCorpus.Refutations.WrappedEther
import Solidity.Examples.Benchmark.ERC20
import Solidity.Examples.Benchmark.EtherWallet
import Solidity.Examples.Benchmark.FixedPoint.BondingCurve
import Solidity.Examples.Benchmark.FixedPoint.FeeSplit
import Solidity.Examples.Benchmark.FixedPoint.LinearInterest
import Solidity.Examples.Benchmark.FixedPoint.RayMath
import Solidity.Examples.Benchmark.FixedPoint.Vesting
import Solidity.Examples.Benchmark.FixedPoint.WadMath
import Solidity.Examples.Benchmark.Governance.AccessControl
import Solidity.Examples.Benchmark.Governance.DutchAuction
import Solidity.Examples.Benchmark.Governance.EnglishAuction
import Solidity.Examples.Benchmark.Governance.GovernorCounting
import Solidity.Examples.GovernanceLeaves.ModelLeaves
import Solidity.Examples.Benchmark.Governance.Multisig
import Solidity.Examples.Benchmark.Governance.Ownable
import Solidity.Examples.Benchmark.Governance.Ownable2Step
import Solidity.Examples.Benchmark.Governance.Pausable
import Solidity.Examples.Benchmark.Governance.Timelock
import Solidity.Examples.Benchmark.Governance.Voting
import Solidity.Examples.Benchmark.Inheritance.AbstractHook
import Solidity.Examples.Benchmark.Inheritance.ConstructorArgs
import Solidity.Examples.Benchmark.Inheritance.ConstructorOrder
import Solidity.Examples.Benchmark.Inheritance.ExplicitBase
import Solidity.Examples.Benchmark.Inheritance.ModifierOrder
import Solidity.Examples.Benchmark.Inheritance.ModifierOverride
import Solidity.Examples.Benchmark.Inheritance.ModifierStacking
import Solidity.Examples.Benchmark.Inheritance.SuperInConstructor
import Solidity.Examples.Benchmark.Inheritance.UsingFor
import Solidity.Examples.Benchmark.LeafExport.AccessRestriction
import Solidity.Examples.Benchmark.LeafExport.ERC20
import Solidity.Examples.Benchmark.LeafExport.RoleMint
import Solidity.Examples.Benchmark.LeafExport.WalletOk
import Solidity.Examples.Benchmark.LeafExport.WalletRefundNoSub
import Solidity.Examples.Benchmark.Mapping
import Solidity.Examples.Benchmark.MathLib.Average
import Solidity.Examples.Benchmark.MathLib.CeilDiv
import Solidity.Examples.Benchmark.MathLib.Log2
import Solidity.Examples.Benchmark.MathLib.MinMax
import Solidity.Examples.Benchmark.MathLib.MulDiv64
import Solidity.Examples.Benchmark.MathLib.Saturating
import Solidity.Examples.Benchmark.MathLib.SignedAbs
import Solidity.Examples.Benchmark.MathLib.Sqrt
import Solidity.Examples.Benchmark.MemoryAlgorithms.ArrayEquals
import Solidity.Examples.Benchmark.MemoryAlgorithms.BubbleSort
import Solidity.Examples.Benchmark.MemoryAlgorithms.CountOccurrences
import Solidity.Examples.Benchmark.MemoryAlgorithms.Dedupe
import Solidity.Examples.Benchmark.MemoryAlgorithms.IsSorted
import Solidity.Examples.Benchmark.MemoryAlgorithms.PairSum
import Solidity.Examples.Benchmark.MemoryAlgorithms.PrefixSums
import Solidity.Examples.Benchmark.MemoryAlgorithms.Rotate

/-! # Benchmark corpus census, part one (draft, unfrozen)

The verdict census behind the draft candidate for `Solidity.Goals.benchmarkCorpus`
(the module `Solidity.Examples.BenchmarkCorpus.CorpusStatement`, the second merge of H9259's split,
states it and checks the whole census; H7326 review pending).  This module holds the census's types, its entry
notation `md%`, the closer `bench_close`, and the entries of the modules before `Patterns`, with
`census1Closed`: every proved and refuted entry among them holds at its type.  It binds nothing,
and no module but the generated root and the statement module imports it.

An entry `md% M "row" { C: [f ✓ t, g ✗ u, h ⁇ o] }` lists, for the corpus module
`Solidity.Examples.Benchmark.M` and its contract `C`, each specified function with its verdict:
`f ✓ t` proved by the theorem `t` (`spec_f` when omitted), elaborated as `⊢ spec[C]{f}`; `g ✗ u`
refuted by the theorem `u`, as `¬ ⊢ spec[C]{g}`; `h ⁇ o` unknown, `o` the corpus definition of
`spec[C]{h}` where one exists (checked by `rfl`).  `"row"` describes remaining gaps. It draws on the module-map fragments
(`docs/module-map/examples.d/bc-*.md`) and reflects verdicts recorded in the census. -/

namespace Solidity.Examples.Benchmark.CorpusCensus

open Lean Elab Term Meta Solidity
open scoped Solidity.Scoped

inductive Verdict where
  /-- `stmt` is `⊢ spec[C]{f}`; `thm` names the corpus theorem of that type. -/
  | proved (stmt : Prop) (thm : Lean.Name)
  /-- `stmt` is `¬ ⊢ spec[C]{f}`; `thm` names the corpus counterexample theorem. -/
  | refuted (stmt : Prop) (thm : Lean.Name)
  /-- Neither; `obligation` names the corpus definition of `spec[C]{f}`, if any. -/
  | unknown (obligation : Option Lean.Name)

/-- What a verdict asserts: its statement, or nothing for an unknown. -/
def Verdict.Holds : Verdict → Prop
  | .proved p _ | .refuted p _ => p
  | .unknown _ => True

/-- The verdict's kind. -/
def Verdict.kind : Verdict → String
  | .proved .. => "proved" | .refuted .. => "refuted" | .unknown .. => "unknown"

/-- A specified function and its verdict. -/
structure Spec where
  fn : String
  verdict : Verdict

/-- A corpus contract (by its constant) and its specified functions. -/
structure ContractEntry where
  name : Lean.Name
  contract : Contract
  specs : List Spec

/-- A corpus module: its contracts with specified functions, and its gap description when a verdict
is unknown. -/
structure Entry where
  module : Lean.Name
  gap : String
  contracts : List ContractEntry

/-- Every element satisfies `h`, as a conjunction. -/
def AllHold {α : Type} (h : α → Prop) : List α → Prop
  | [] => True
  | a :: xs => h a ∧ AllHold h xs

def Spec.Holds (s : Spec) : Prop := s.verdict.Holds
def ContractEntry.Holds (c : ContractEntry) : Prop := AllHold Spec.Holds c.specs
def Entry.Holds (e : Entry) : Prop := AllHold ContractEntry.Holds e.contracts

/-- A function has clauses when it has a `requires`, `ensures` or `assignable` and no `skip`. -/
def specified (d : FunDecl) : Bool :=
  !d.spec.skip && (!d.spec.requires.isEmpty || !d.spec.ensures.isEmpty || d.spec.assignable.isSome)

/-- The functions of a contract with clauses, the constructor first. -/
def specifiedFns (C : Contract) : List String :=
  (if C.ctor.any specified then ["constructor"] else []) ++ (C.funs.filter (specified ·.2)).map (·.1)

/-- Every function of a contract, the constructor first. -/
def allFns (C : Contract) : List String :=
  (if C.ctor.isSome then ["constructor"] else []) ++ C.funs.map (·.1)

declare_syntax_cat bench_verdict
syntax ident " ✓" (ppSpace ident)? : bench_verdict
syntax ident " ✗ " ident : bench_verdict
syntax ident " ⁇" (ppSpace ident)? : bench_verdict
declare_syntax_cat bench_contract
syntax ident ":" "[" bench_verdict,* "]" : bench_contract
/-- `md% M "gap" { C: [f ✓, g ⁇ g_obligation, …], … }`: the census entry of the module
`Solidity.Examples.Benchmark.M`. -/
syntax "md% " ident (ppSpace str)? " {" bench_contract,* "}" : term

/-- `ns ++ x` when declared, else `x` resolved in scope. -/
def resolveIn (ns : Lean.Name) (x : Ident) : TermElabM Lean.Name := do
  if (← getEnv).contains (ns ++ x.getId) then return ns ++ x.getId
  realizeGlobalConstNoOverloadWithInfo x

elab_rules : term
  | `(md% $m:ident $[$gap:str]? { $cs:bench_contract,* }) => do
    let mod := `Solidity.Examples.Benchmark ++ m.getId
    let cs ← cs.getElems.mapM fun
      | `(bench_contract| $c:ident : [ $vs:bench_verdict,* ]) => do
        let cn ← resolveIn mod c
        let (ns, cid) := (cn.getPrefix, mkCIdent cn)
        let vs ← vs.getElems.mapM fun v => do
          let mk (f : Ident) (v : Term) : TermElabM Term :=
            `(Spec.mk $(quote (f.getId.toString (escape := false))) $v)
          match v with
          | `(bench_verdict| $f:ident ✓ $[$t]?) =>
            let t ← resolveIn ns (t.getD (mkIdent (.mkSimple s!"spec_{f.getId.toString (escape := false)}")))
            mk f (← `(Verdict.proved (⊢ spec[$cid]{ $f }) $(quote t)))
          | `(bench_verdict| $f:ident ✗ $t) =>
            mk f (← `(Verdict.refuted (¬ (⊢ spec[$cid]{ $f })) $(quote (← resolveIn ns t))))
          | `(bench_verdict| $f:ident ⁇ $[$o]?) => match o with
            | none => mk f (← `(Verdict.unknown none))
            | some o => do
              let o ← resolveIn ns o
              discard <| elabTermEnsuringType (← `((rfl : $(mkCIdent o) = spec[$cid]{ $f }))) none
              synthesizeSyntheticMVarsNoPostponing
              mk f (← `(Verdict.unknown (some $(quote o))))
          | _ => throwUnsupportedSyntax
        `(ContractEntry.mk $(quote cn) $cid [$vs,*])
      | _ => throwUnsupportedSyntax
    let gap := (gap.map (·.getString)).getD ""
    elabTerm (← `(Entry.mk $(quote mod) $(quote gap) [$cs,*])) (some (mkConst ``Entry))


/-- Close `AllHold`/`Holds` goals over `census`: split conjunctions and give each proved or
refuted conjunct the theorem its entry names, after checking that theorem's type. -/
partial def benchClose (g : MVarId) : MetaM Unit := do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 then
    (← g.apply (mkConst ``And.intro)).forM benchClose
  else if t.isConstOf ``True then g.assign (mkConst ``True.intro)
  else if t.isAppOfArity ``Verdict.Holds 1 then
    let v ← whnf t.appArg!
    match v.getAppFn.constName?, v.getAppArgs with
    | some ``Verdict.proved, #[_, n] | some ``Verdict.refuted, #[_, n] =>
      let n ← reduceEval (α := Lean.Name) n
      unless ← isDefEq t (← inferType (mkConst n)) do throwError "{n}: not the recorded statement"
      g.assign (mkConst n)
    | some ``Verdict.unknown, _ => g.assign (mkConst ``True.intro)
    | _, _ => throwError "bench_close: no verdict in {v}"
  else
    let some t' ← unfoldDefinition? t | throwError "bench_close: stuck at {t}"
    benchClose (← g.replaceTargetDefEq t')

elab "bench_close" : tactic => do Elab.Tactic.liftMetaTactic fun g => do benchClose g; pure []

/-- The census, part one: the corpus modules before `Patterns`, as recorded. -/
def census1 : List Entry := [
  md% Algorithms.BinarySearch "Sorted-array binary search; lower-bound variant proved, early-return form unknown." {
  BinarySearch: [search ⁇ correctnessTarget, lowerBound ✓] }, md% Algorithms.Division { Division: [divide ✓] },
  md% Algorithms.FastExponentiation "Repeated squaring; exact natural power target retained pending specification lowering." { },
  md% Algorithms.Fibonacci "Two-accumulator Fibonacci; exact recurrence target retained pending specification lowering." { },
  md% Algorithms.FindIndex "First negative element; guard-form scan proved, early-return form unknown." {
  FindIndex: [firstNegative ⁇ correctnessTarget, firstNegativeGuarded ✓] }, md% Algorithms.Gcd { Gcd: [gcd ✓] },
  md% Algorithms.InsertionSort "Small memory-array insertion sort; sortedness clauses and full permutation target." {
  InsertionSort: [sort ⁇ sortednessTarget] }, md% Algorithms.LeafKit { },
  md% Algorithms.LinearSearch "First matching index; guard-form search proved, early-return form unknown." {
  LinearSearch: [find ⁇ correctnessTarget, findGuarded ✓] }, md% Algorithms.Maximum { Maximum: [maximum ✓] },
  md% Algorithms.Reverse "In-place storage-array reversal; entry-state element and length specification." {
  Reverse: [reverse ⁇ correctnessTarget] },
  md% Algorithms.Sum "Array prefix sum; exact fold target retained pending specification lowering." { },
  md% Bytes.ByteAt { ByteAt: [byteAt ✓] }, md% Bytes.Bytes32Cast { Bytes32Cast: [toBytes32 ✓, toUint256 ✓,
  uintRoundTrip ✓, bytesRoundTrip ✓] },
  md% Bytes.ConcatLength "Solidity 0.8.28 docs `bytes.concat`/`string.concat` contract `C`; its two length `assert`s unknown (`sol_prove` exhausts heartbeats over byte-wise copies; needs a concat length rule)." {
  ConcatLength: [f ⁇ concatTarget] }, md% Bytes.EncodePackedLength { EncodePackedLength: [documented ✓,
  packedValues ✓] },
  md% Bytes.HexDigit "OpenZeppelin 5.3.0 `HEX_DIGITS[value & 0xf]` lookup; ASCII digit clauses unknown (closer lacks mask-as-modulo and symbolic `bytes16` byte); two lookups proved concretely." {
  HexDigit: [hexDigit ⁇ hexDigitTarget] },
  md% Bytes.SliceCopy "Calldata `bytes` slice copied to storage (Solidity 0.8.28 docs \"Array Slices\" and data-location copies): stored length clause unknown (`sol_prove` exhausts heartbeats; elementwise clause unstatable over calldata)." {
  SliceCopy: [keep ⁇ keepTarget] },
  md% Bytes.StringEquality "Pinned OpenZeppelin 5.3.0 `Strings.equal` (length check and `keccak256`). Natural clauses (equal contents give `true`; `true` gives equal lengths): unknown, `spec!` cannot name `string memory` parameters (error pinned). Two concrete runs proved." {
  StringEquality: [equal ⁇] },
  md% Coin "Module docstring: `spec!{ mint }`, the obligation solkey synthesizes (`Calculus/SurfaceSpec.lean`), is derived as `⊢`, its leaves closed by `sol_spec`'s steps (`spec_mint`); `send`'s is not." {
  Coin: [mint ✓, send ⁇] }, md% Counter { Counter: [inc ✓, dec ✓] },
  md% DataStructures.BitMap "OpenZeppelin bitmap set; bucket frames proved, membership after set/unset unknown (bitwise laws)." {
  BitMap: [set ⁇ setTarget, unset ⁇ unsetTarget] },
  md% DataStructures.EnumerableSet "OpenZeppelin swap-and-pop set with inverse-index invariant; contains proved, add/remove unknown." {
  EnumerableSet: [add ⁇ addTarget, remove ⁇ removeTarget, contains ✓] },
  md% DataStructures.LinkedList "Mapping-linked list insert/remove link consistency; node clearing proved, full specs unknown." {
  LinkedList: [insertAfter ⁇ insertAfterTarget, remove ⁇ removeTarget] },
  md% DataStructures.Queue "OpenZeppelin two-index queue; front and slot components proved, int128 index advance unknown." {
  Queue: [pushBack ⁇ pushBackTarget, popFront ⁇ popFrontTarget, front ✓] }, md% DataStructures.RingBuffer {
  RingBuffer: [push ✓, count ✓, last ✓] },
  md% DataStructures.Stack "Storage-array stack; top and length/top components proved, element frames unknown." {
  Stack: [push ⁇ pushTarget, pop ⁇ popTarget, top ✓] }, md% Defi.ConstantProduct {
  ConstantProduct: [swap ✓ swap_spec] },
  md% Defi.ERC4626 "OpenZeppelin v4.9.6 ERC4626 share arithmetic with the virtual share/asset, holdings as a counter (not the ERC4626 API): both conversions, `deposit`, `redeem` proved. Deposit/redeem round trip (`b <= a`) and bounded share-price monotonicity unknown: floor-division laws missing in the closer." {
  ERC4626: [_convertToShares ✓ _convertToShares_spec, _convertToAssets ✓ _convertToAssets_spec, deposit ✓ deposit_spec,
  redeem ✓ redeem_spec] }, md% Defi.Escrow { Escrow: [constructor ✓ constructor_spec, depositsOf ✓ depositsOf_spec,
  deposit ✓ deposit_spec, withdraw ✓ withdraw_spec] }, md% Defi.FixedRateVault {
  FixedRateVault: [deposit ✓ deposit_spec, withdraw ✓ withdraw_spec] },
  md% Defi.PaymentSplitter "OpenZeppelin v4.9.6 Ether payment splitter: `totalReleased`, `released`, `_pendingPayment`, `releasable`, `_addPayee` proved. `release` unknown: wrapped `+%` credit, paid balance and `oldNet` debit across two saves. Constructor unknown at admission: memory-array parameters are not read by its obligation (pinned by `#guard_msgs`)." {
  PaymentSplitter: [constructor ⁇, _pendingPayment ✓ _pendingPayment_spec, _addPayee ✓ _addPayee_spec,
  totalReleased ✓ totalReleased_spec, released ✓ released_spec, releasable ✓ releasable_spec,
  release ⁇ release_obligation] },
  md% Defi.RefundEscrow "OpenZeppelin v4.9.6 crowdfunding state machine: constructor, `close`, `enableRefunds` proved by `sol_prove`; `deposit` and `withdraw` proved by `sol_auto`. `beneficiaryWithdraw` unknown: state Closed proved separately, but nonself payment must leave balance zero; calculus pay balance-update rule missing (operational State.pay debits it)." {
  RefundEscrow: [constructor ✓ constructor_spec, deposit ✓ deposit_spec, close ✓ close_spec,
  enableRefunds ✓ enableRefunds_spec, beneficiaryWithdraw ⁇ beneficiaryWithdraw_obligation, withdraw ✓ withdraw_spec] },
  md% Defi.StakingPool "H1710: full pinned staking pool source and IERC20 interface, unchanged except natural NatSpec clauses, via solc importer. Constructor and `setRewardsDuration` proved by `sol_prove`; `_min` and `lastTimeRewardApplicable` proved by `sol_auto`. `rewardPerToken` and `earned` unknown: conditional and nonlinear/division closure. `stake`, `withdraw`, `getReward` unknown: snapshot/mapping/accrual and foreign-call frame closure. All exact obligations retained. `notifyRewardAmount` unknown at admission: nested `rewardsToken.balanceOf` has no callable signature in this expression context; full source/clauses preserved, no replacement call." {
  StakingRewards: [constructor ✓ constructor_spec, _min ✓ _min_spec,
  lastTimeRewardApplicable ✓ lastTimeRewardApplicable_spec, rewardPerToken ⁇ rewardPerToken_obligation,
  earned ⁇ earned_obligation, stake ⁇ stake_obligation, withdraw ⁇ withdraw_obligation,
  getReward ⁇ getReward_obligation, setRewardsDuration ✓ setRewardsDuration_spec, notifyRewardAmount ⁇] },
  md% Defi.StakingRewards { StakingRewards: [rewardPerToken ✓ rewardPerToken_spec, earned ✓ earned_spec] },
  md% Defi.UniswapV2Library "Uniswap v2-periphery pricing library (0.3% fee), source arithmetic and requires: `quote` and `getAmountOut` proved. `getAmountIn` unknown: `amountOut < reserveOut` needs the no-underflow/nonzero-divisor facts of the checked `-` and `/` that returned. Output-below-reserve and (within `uint112`) k-nondecreasing obligations of `getAmountOut` unknown: nonlinear quotient bounds missing in the closer." {
  UniswapV2Library: [quote ✓ quote_spec, getAmountOut ✓ getAmountOut_spec, getAmountIn ⁇ getAmountIn_obligation] },
  md% Defi.VestingWallet "OpenZeppelin v4.9.6 linear Ether vesting wallet (`FixedPoint/Vesting.lean` has its accounting kernel): constructor and getters proved by `sol_prove`, the three-phase `_vestingSchedule` by `sol_auto` (clause sum at `uint64`). `vestedAmount` unknown: after-end leaf over the checked `balance + released()`. `releasable` and `release` unknown: no-underflow fact of the checked `-`, paid balance and `oldNet` debit." {
  VestingWallet: [constructor ✓ constructor_spec, beneficiary ✓ beneficiary_spec, start ✓ start_spec,
  duration ✓ duration_spec, released ✓ released_spec, _vestingSchedule ✓ _vestingSchedule_spec,
  vestedAmount ⁇ vestedAmount_obligation, releasable ⁇ releasable_obligation, release ⁇ release_obligation] },
  md% Defi.WrappedEther "Solmate v6 WETH mint/burn/payment kernel with source unchecked arithmetic: both unqualified deposit/withdraw equations refuted over arbitrary typed stores by kernel-checked counterexample runs. Balance=max/supply=0 wraps the deposit balance; balance=1/supply=0 wraps the withdrawal supply. These are unreachable inconsistent source stores, not WETH exploits. Exact specification obligations retained; global supply invariant is absent from typed layout." {
  WrappedEther: [deposit ✗ deposit_refuted, withdraw ✗ withdraw_refuted] }, md% ERC20 { }, md% EtherWallet { },
  md% FixedPoint.BondingCurve "Ratimon linear curve `getPoolBalance` (PRB `UD60x18` ops in `uint256`), `buy` and added mirror `sell`: both proved. Buy/sell round trip unknown: equal `getPoolBalance` chains under different fresh names; `sol_close` hits `simp` recursion." {
  BondingCurve: [buy ✓ buy_spec, sell ✓ sell_spec] },
  md% FixedPoint.FeeSplit "OpenZeppelin v4.9.6 `PaymentSplitter._pendingPayment` plus two-payee harness: pro-rata bound and parts summing to at most the amount unknown (quotient bounds, `a / d + b / d <= (a + b) / d`)." {
  FeeSplit: [pendingPayment ⁇ pendingPayment_obligation, splitTwo ⁇ splitTwo_obligation] },
  md% FixedPoint.LinearInterest { LinearInterest: [calculateLinearInterest ✓ calculateLinearInterest_spec] },
  md% FixedPoint.RayMath "Aave v2 `WadRayMath.rayMul`/`rayDiv`, round half up: both half-up obligations unknown (closer heartbeats in `simp`; same missing quotient bound). `rayMul(0, b) == 0` proved." {
  RayMath: [rayMul ⁇ rayMul_obligation, rayDiv ⁇ rayDiv_obligation] },
  md% FixedPoint.Vesting "OpenZeppelin v4.9.6 `VestingWallet` ether kernel: `vestingSchedule <= total` and `release` keeping `released` within total received unknown (missing `a * b / d <= a` for `b < d`). Nothing vested before start, everything past start + duration proved." {
  Vesting: [vestingSchedule ⁇ vestingSchedule_obligation, release ⁇ release_obligation] },
  md% FixedPoint.WadMath "Morpho Blue v1.0.0 `MathLib` WAD mul/div rounded down/up: `wMulDown` rounding direction proved. `mulDivDown`, `mulDivUp`, `wDivDown`, `wDivUp` unknown: quotient-of-product bounds (`(n / d) * d <= n < (n / d + 1) * d`, `n` nonlinear) missing in the closer. Upper bounds written overflow-free (`n - q * d < d`); the literal `n < (q + 1) * d` is false at the uint256 edge. `wMulDown(x, 0) == 0` proved." {
  WadMath: [mulDivDown ⁇ mulDivDown_obligation, mulDivUp ⁇ mulDivUp_obligation, wMulDown ✓ wMulDown_spec,
  wDivDown ⁇ wDivDown_obligation, wDivUp ⁇ wDivUp_obligation] },
  md% Governance.AccessControl "OpenZeppelin role membership: constructor and views proved; grant, revoke and renounce retained as unknown with the two-key frame gap." {
  AccessControl: [constructor ✓, hasRole ✓, getRoleAdmin ✓, grantRole ⁇ grantRole_obligation,
  revokeRole ⁇ revokeRole_obligation, renounceRole ⁇ renounceRole_obligation] },
  md% Governance.DutchAuction "Solidity by Example Dutch auction: constructor and price formula proved; `buy` (one sale, refund of the excess) retained as unknown with the nonlinear refund-leaf gap." {
  DutchAuction: [constructor ✓, getPrice ✓, buy ⁇ buy_obligation] }, md% Governance.EnglishAuction {
  EnglishAuction: [constructor ✓, bid ✓, withdraw ✓, auctionEnd ✓] }, md% Governance.GovernorCounting {
  GovernorCounting: [hasVoted ✓, quorumReached ✓, voteSucceeded ✓, castVote ✓] },
  md% Governance.Multisig "Two-owner Ether multisig: constructor, revocation and threshold execution proved; fresh submission and no-double-confirmation specifications retained as unknown with snapshot/Boolean closer gaps." {
  Multisig: [constructor ✓, submit ✓ Governance.ModelLeaves.submit_retained,
  confirm ✓ Governance.ModelLeaves.confirm_retained, revoke ✓, execute ✓] }, md% Governance.Ownable {
  Ownable: [constructor ✓, owner ✓, renounceOwnership ✓, transferOwnership ✓] }, md% Governance.Ownable2Step {
  Ownable2Step: [constructor ✓, _transferOwnership ✓, owner ✓, pendingOwner ✓, transferOwnership ✓, acceptOwnership ✓,
  renounceOwnership ✓] }, md% Governance.Pausable { Pausable: [constructor ✓, paused ✓, pause ✓, unpause ✓] },
  md% Governance.Timelock { Timelock: [constructor ✓, schedule ✓, cancel ✓, execute ✓] }, md% Governance.Voting {
  Voting: [constructor ✓, giveRightToVote ✓, vote ✓] }, md% Inheritance.AbstractHook { C: [a ✓, b ✓] },
  md% Inheritance.ConstructorArgs { Derived: [constructor ✓, BaseBase_constructor ✓, Base_constructor ✓, getA ✓] },
  md% Inheritance.ConstructorOrder { X: [constructor ✓, f ✓] }, md% Inheritance.ExplicitBase { Derived: [BaseBase_g ✓,
  Base_g ✓, f ✓, g ✓] }, md% Inheritance.ModifierOrder { D: [constructor ✓, f ✓] }, md% Inheritance.ModifierOverride {
  C: [constructor ✓, A_f3 ✓, getData ✓] }, md% Inheritance.ModifierStacking { C: [f ✓] },
  md% Inheritance.SuperInConstructor { D: [constructor ✓, A_f ✓, B_f ✓, C_f ✓, f ✓] }, md% Inheritance.UsingFor {
  C: [D_double ✓, f ✓] }, md% LeafExport.AccessRestriction { }, md% LeafExport.ERC20 { },
  md% LeafExport.RoleMint { }, md% LeafExport.WalletOk { }, md% LeafExport.WalletRefundNoSub { },
  md% Mapping { Mapping: [set ✓, remove ✓, get ✓], NestedMapping: [set ✓ spec_nested_set,
  remove ✓ spec_nested_remove] },
  md% MathLib.Average "OpenZeppelin v4.9.6 `Math.average` (`(a & b) + (a ^ b) / 2`): exact floor-average target, overflow-free form. Unknown: bitwise carry identity over `uintBitwise` missing." {
  Average: [average ⁇ averageTarget] },
  md% MathLib.CeilDiv "OpenZeppelin v4.9.6 `Math.ceilDiv`: exact ceiling by quotient and remainder. Unknown: division/remainder closer for a symbolic divisor missing." {
  CeilDiv: [ceilDiv ⁇ ceilDivTarget] },
  md% MathLib.Log2 "OpenZeppelin v4.9.6 `Math.log2` (eight unchecked shift steps): natural `2^r <= v < 2^(r+1)` as a Lean `NaturalSpec`. Unknown: no `**`/`>>` in clauses; eight joined conditional updates exceed `sol_close_ite_split`'s six." {
  Log2: [log2 ⁇ log2Target] }, md% MathLib.MinMax { MinMax: [max ✓, min ✓, clamp ✓] }, md% MathLib.MulDiv64 {
  MulDiv64: [mulDiv ✓] },
  md% MathLib.Saturating "OpenZeppelin v5.4.0 `saturatingAdd`/`saturatingSub` (helpers inlined, branchless arithmetic kept): `saturatingSub` proved. `saturatingAdd` unknown: xor-select closer missing." {
  Saturating: [saturatingAdd ⁇ saturatingAddTarget, saturatingSub ✓] },
  md% MathLib.SignedAbs "OpenZeppelin v4.9.6 `SignedMath.abs` and checked negation at `type(int256).min`: `neg` proved; kernel runs show `abs(min) = 2^255` and `neg(min)` halting. `abs` clause unknown: no `int`/`uint` comparison in clauses." {
  SignedAbs: [neg ✓] },
  md% MathLib.Sqrt "Uniswap v2-core Babylonian `Math.sqrt` with loop invariant and variant: exact floor-root target. Unknown: the `y <= 3` leaf closes; the loop leaves need a nonlinear floor-division closer." {
  Sqrt: [sqrt ⁇ sqrtTarget] },
  md% MemoryAlgorithms.ArrayEquals "Equality of two memory arrays; result iff equal lengths and elements (unknown: quantified step leaf)." {
  ArrayEquals: [equals ⁇ correctnessTarget] },
  md% MemoryAlgorithms.BubbleSort "In-place bubble sort of at most eight elements; sortedness clauses, full permutation target (unknown: memory-write loop frame)." {
  BubbleSort: [bubbleSort ⁇ correctnessTarget] },
  md% MemoryAlgorithms.CountOccurrences "Occurrences of a key; exact counting target retained pending a counting aggregate (unknown)." { },
  md% MemoryAlgorithms.Dedupe "Distinct values of a sorted array into a caller's array; increasing and covering clauses (unknown: memory-write loop frame)." {
  Dedupe: [dedupe ⁇ correctnessTarget] },
  md% MemoryAlgorithms.IsSorted "Adjacent-pair sortedness scan; result iff every adjacent pair is ordered (unknown: quantified step leaf)." {
  IsSorted: [isSorted ⁇ correctnessTarget] },
  md% MemoryAlgorithms.PairSum "Two-pointer pair sum on a sorted array; result iff two positions sum to the target (unknown: existential leaf)." {
  PairSum: [hasPair ⁇ correctnessTarget] },
  md% MemoryAlgorithms.PrefixSums "Prefix sums into a caller's array; zero entry and recurrence clauses (unknown: memory-write loop frame)." {
  PrefixSums: [prefixSums ⁇ correctnessTarget] },
  md% MemoryAlgorithms.Rotate "Rotation by k into a caller's array; placement clause, false when `r` aliases `xs` (counterexample in the docstring)." {
  Rotate: [rotate ⁇ correctnessTarget] }
]

/-- Every proved and refuted entry of part one holds: each conjunct is the named theorem. -/
theorem census1Closed : AllHold Entry.Holds census1 := by bench_close

end Solidity.Examples.Benchmark.CorpusCensus
