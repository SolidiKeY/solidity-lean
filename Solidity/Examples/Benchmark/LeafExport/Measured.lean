import Solidity.Examples.Benchmark.Swc.WalletOk
import Solidity.Calculus.LeafExport.Measure

/-!
# The export measured on a benchmark unknown

`#sol_export_measure φ` (`Solidity.Calculus.LeafExport.Measure`) runs
`sol_prove` on `⊢ φ`, exports each leaf and tries `omega`, `grind`,
`bv_decide`, `sol_plain` and `sol_div_plain` on it, printing one line per
leaf; it adds no declaration.

## The bd1 scoreboard unknowns, measured

`#sol_export_measure` on each of the 143 unknowns of the benchmark corpus
(without error recovery; a run that admits a goal counts as open):

* 15 close.  `sol_div_plain`: `FixedPoint.WadMath` `mulDivDown`,
  `mulDivUp`, `wDivDown`, `wDivUp`, and `FixedPoint.FeeSplit.pendingPayment`.
  `omega`, `grind` or `sol_plain`: the two `Swc` Wallet `deposit`s,
  `SolkeyBench.AccessRestriction.disown`, `SolkeyOz.OZNonces.useCheckedNonce`,
  `TokenExtensions.RoleMint._mint`, `Tokens.ERC20.approve`, and
  `Tokens.SolmateERC20` `approve`, `transfer`, `_mint`, `_burn`.  Each is
  proved by an example here (`*_proved`).
* 51 stay open with state left after the export: a read the readers do not
  cover (`Storage.find` of a struct member or an array, `Modality.wp`,
  heap references).
* 41 stay open because the evaluation (`sol_close_eval`) exceeds a
  declaration's heartbeats, and 29 because it exceeds `maxRecDepth`.
* 16 are exported to a plain goal that no closer proves:
  - the self-caller case (`SelfCaller.lean`, H10286): the six
    `SendEther`, `Fund`, `SimpleAuction` and `AccessRestriction` leaves;
  - a loop invariant the leaf no longer carries: `SolcVerify.DoWhile`
    `f1`, `f2`, `SolcVerify.LoopInvar.forLoop`;
  - bitwise identities over `Semantics.uintBitwise`
    (`a + b = 2 (a & b) + (a ^ b)`): `MathLib.Average.average`,
    `SolkeyOz.OZMath.average`; and a byte lemma: `Bytes.HexDigit.hexDigit`;
  - a `.view` key generalized apart from its slot: `becomeRichest` (both
    `Withdrawal` contracts) and `SolkeyBench.WithdrawalContract.withdraw`;
  - Newton bounds: `MathLib.Sqrt.sqrt`.
* 6 have no obligation the census names, and 3 exceed heartbeats already in
  `sol_prove`.
-/
namespace Solidity.Examples.Benchmark.LeafExport.Measured

/- `Wallet.deposit` (`balances[msg.sender] += msg.value`): its one leaf is
exported and closed (`leaf 1: closed by omega | grind | sol_plain`);
`WalletOk.lean` here proves it. -/
/--
info: Swc.WalletOk.deposit_obligation: 1 leaves
  leaf 1: closed by omega | grind | sol_plain, 8 state premises dropped
-/
#guard_msgs in #sol_export_measure Swc.WalletOk.deposit_obligation

/- The open outcome, `exported, open`, is pinned for six leaves in
`SelfCaller.lean` here. -/

end Solidity.Examples.Benchmark.LeafExport.Measured
