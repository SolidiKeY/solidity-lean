import Solidity.Examples.Benchmark.SolkeyBench.SendingEther
import Solidity.Examples.Benchmark.SolkeyBench.Fund
import Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction
import Solidity.Examples.Benchmark.SolkeyBench.AccessRestriction
import Solidity.Calculus.LeafExport.Measure

/-!
# Six benchmark leaves that fail for a self-calling contract

Each obligation below pays `msg.sender` and states
`net(msg.sender) == \old(net(msg.sender)) ± amount`.  When the caller is the
contract itself the payment moves ether from the contract to the contract, so
`net(msg.sender)` does not change and the clause asks for `amount == 0`.  The
specs stay as they are (decision H10286): these six leaves are recorded as
counterexamples, and the benchmark reports them as failures.

`#guard_msgs` pins what `#sol_export_measure` prints: every such leaf is
exported to a plain goal and stays open, while the other leaves of the same
obligations close.  A change to the export, the closers or the specs that
alters any line fails this file.
-/
namespace Solidity.Examples.Benchmark.LeafExport.SelfCaller

open SolkeyBench

/- `SendEther.sendViaTransfer`, `sendViaSend`, `sendViaCall`: `_to.transfer`,
`send` or `call` with `msg.value`, and `net(msg.sender)` drops by it.
`sol_export_measure.show` prints the exported goal of `sendViaTransfer`:
`n✝` is `_to` and `getD` the old `net(msg.sender)`.  Its last conjunct, at
`n✝ = selfAddress = msgSender`, asks for `getD + msgValue = getD`, that is
`msg.value == 0`. -/
/--
info: SendingEther.sendViaTransfer_obligation: 1 leaves
  leaf 1: exported, open (1 goal, 3 state premises dropped)
case leaf1
n✝ : Int
h₀✝ : 0 ≤ n✝
h₁✝ : n✝ < 115792089237316195423570985008687907853269984665640564039457584007913129639936
a✝⁴ : n✝ ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639935
hrange✝³ : 0 ≤ n✝ ∧ n✝ < 115792089237316195423570985008687907853269984665640564039457584007913129639936
selfAddress : Int
hrange✝² :
  0 ≤ selfAddress ∧ selfAddress < 115792089237316195423570985008687907853269984665640564039457584007913129639936
msgSender : Int
hrange✝¹ : 0 ≤ msgSender ∧ msgSender < 115792089237316195423570985008687907853269984665640564039457584007913129639936
getD msgValue : Int
a✝³ : 0 ≤ msgValue
a✝² : msgValue < 340282366920938463463374607431768211456
hrange✝ : 0 ≤ msgValue ∧ msgValue < 115792089237316195423570985008687907853269984665640564039457584007913129639936
getD_1 selfBalance : Int
hrange : 0 ≤ selfBalance ∧ selfBalance < 115792089237316195423570985008687907853269984665640564039457584007913129639936
a✝¹ : 0 ≤ selfBalance + msgValue
a✝ : selfBalance + msgValue < 115792089237316195423570985008687907853269984665640564039457584007913129639936
⊢ (¬n✝ = selfAddress →
      ¬n✝ = msgSender →
        (if n✝ = selfAddress then if n✝ = msgSender then getD + msgValue else getD_1
            else (if n✝ = msgSender then getD + msgValue else getD_1) - msgValue) =
            getD_1 - msgValue ∧
          (if n✝ = selfAddress then getD + msgValue
            else
              if msgSender = n✝ then (if n✝ = msgSender then getD + msgValue else getD_1) - msgValue
              else getD + msgValue) =
            getD + msgValue) ∧
    (n✝ = msgSender →
      (if n✝ = selfAddress then getD + msgValue
        else
          if msgSender = n✝ then (if n✝ = msgSender then getD + msgValue else getD_1) - msgValue else getD + msgValue) =
        getD)
-/
#guard_msgs in
set_option sol_export_measure.show true in
#sol_export_measure SendingEther.sendViaTransfer_obligation

/--
info: SendingEther.sendViaSend_obligation: 1 leaves
  leaf 1: exported, open (1 goal, 4 state premises dropped)
-/
#guard_msgs in #sol_export_measure SendingEther.sendViaSend_obligation

/--
info: SendingEther.sendViaCall_obligation: 1 leaves
  leaf 1: exported, open (1 goal, 4 state premises dropped)
-/
#guard_msgs in #sol_export_measure SendingEther.sendViaCall_obligation

/- `Fund.withdraw`: pays `shares[msg.sender]` and debits `net(msg.sender)`. -/
/--
info: Fund.withdraw_obligation: 1 leaves
  leaf 1: exported, open (1 goal, 8 state premises dropped)
-/
#guard_msgs in #sol_export_measure Fund.withdraw_obligation

/- `SimpleAuction.withdraw`: leaf 1 is the successful `send` of
`pendingReturns[msg.sender]`; leaf 2, the failed send, closes. -/
/--
info: SimpleAuction.withdraw_obligation: 2 leaves
  leaf 1: exported, open (1 goal, 14 state premises dropped)
  leaf 2: closed by grind | sol_plain, 7 state premises dropped
-/
#guard_msgs in #sol_export_measure SimpleAuction.withdraw_obligation

/- `AccessRestriction.forceOwnerChange`: leaf 2 is the refund of
`msg.value - 200 ether`; the revert and no-refund leaves close. -/
/--
info: AccessRestriction.forceOwnerChange_obligation: 3 leaves
  leaf 1: closed by the evaluation
  leaf 2: exported, open (1 goal, 13 state premises dropped)
  leaf 3: closed by omega | grind | sol_plain, 12 state premises dropped
-/
#guard_msgs in #sol_export_measure AccessRestriction.forceOwnerChange_obligation

end Solidity.Examples.Benchmark.LeafExport.SelfCaller
