import Solidity.Frontend.SolcJson.MachineDirectives

/-!
# Controls: state-machine directives read from NatSpec

`nodeClauses` on the texts solc gives for a PiggyBank whose state is `Unused`,
`InUse` or `Broken`, on a text that mixes the directives with the other
clauses, and on one refused input per check.
-/

namespace Solidity.Examples.Frontend.MachineDirectives

open Solidity.Frontend

/-- The result as comparable data: the directives and the clauses' word and text. -/
private def shown (place : DirectivePlace) (doc : String) :
    Except String (List MachineDirective × List (String × String)) :=
  (fun r => (r.directives, r.clauses.map fun c => (c.kind, c.text))) <$> nodeClauses place doc

private def data (place : DirectivePlace) (doc : String) :=
  (shown place doc).toOption

private def refusal (place : DirectivePlace) (doc : String) : Option String :=
  match shown place doc with
  | .error e => some e
  | .ok _ => none

/-! ## PiggyBank -/

private def piggyBank : String :=
  "@title A piggy bank, broken once\n \
   @custom:key machine state\n \
   @custom:key in Unused: balance == 0\n \
   @custom:key in Unused, InUse: balance == net(owner)\n \
   @custom:key in Broken: balance == 0 &&\n   net(owner) == 0\n \
   @dev The owner breaks it."

#guard data .contract piggyBank == some
  ([.machine "state",
    .stateFact ["Unused"] "balance == 0",
    .stateFact ["Unused", "InUse"] "balance == net(owner)",
    .stateFact ["Broken"] "balance == 0 && net(owner) == 0"], [])

private def addMoney : String :=
  "@custom:key transition Unused, InUse -> InUse"

#guard data .function addMoney == some ([.transition ["Unused", "InUse"] "InUse"], [])

-- Several lines, in source order; the spacing is free.
#guard data .function
    "@custom:key transition InUse->Broken\n @custom:key transition Unused ,InUse  ->  InUse" ==
  some ([.transition ["InUse"] "Broken", .transition ["Unused", "InUse"] "InUse"], [])

/-! ## Mixed with the existing clauses -/

#guard data .contract
    "@custom:key invariant balance >= 0\n @custom:key machine state\n \
     @custom:key invariant net(owner) >= 0\n @custom:key in Broken: balance == 0" ==
  some ([.machine "state", .stateFact ["Broken"] "balance == 0"],
    [("invariant", "balance >= 0"), ("invariant", "net(owner) >= 0")])

#guard data .function
    "@custom:key requires msg.sender == owner\n @custom:key transition InUse -> Broken\n \
     @custom:key invariant balance >= 0\n @custom:key ensures balance == 0\n \
     @custom:key transition Unused -> Unused" ==
  some ([.transition ["InUse"] "Broken", .transition ["Unused"] "Unused"],
    [("requires", "msg.sender == owner"), ("invariant", "balance >= 0"),
      ("ensures", "balance == 0")])

-- A tag quoted inside a sentence is prose, as for `keyClauses`.
#guard data .contract "@dev see @custom:key machine state" == some ([], [])

-- The fact keeps later colons, and a trailing `;` as an `invariant` does.
#guard data .contract "@custom:key in InUse: a ? b : c;\n @custom:key invariant a;" ==
  some ([.stateFact ["InUse"] "a ? b : c;"], [("invariant", "a;")])

/-! ## Refusals -/

-- the wrong place
#guard refusal .function "@custom:key machine state" ==
  some "`@custom:key machine` goes above a contract, not above a function"
#guard refusal .function "@custom:key in Broken: balance == 0" ==
  some "`@custom:key in` goes above a contract, not above a function"
#guard refusal .contract "@custom:key transition InUse -> Broken" ==
  some "`@custom:key transition` goes above a function, not above a contract"

-- `machine`
#guard refusal .contract "@custom:key machine state\n @custom:key machine other" ==
  some "`@custom:key machine` is given twice: a contract has one state variable"
#guard refusal .contract "@custom:key machine" ==
  some "`@custom:key machine` has an empty variable name"
#guard refusal .contract "@custom:key machine state;" ==
  some "`@custom:key machine`: the variable name `state;` is not an identifier"

#guard refusal .contract "@custom:key machine state other" ==
  some "`@custom:key machine`: the variable name `state other` is not an identifier"

-- `in`
#guard refusal .contract "@custom:key in Broken balance == 0" ==
  some "`@custom:key in` needs a colon between the states and the fact, got `Broken balance == 0`"
#guard refusal .contract "@custom:key in Unused, : balance == 0" ==
  some "`@custom:key in` has an empty state name"
#guard refusal .contract "@custom:key in Unused, InUse, Unused: balance == 0" ==
  some "`@custom:key in` repeats the state `Unused`"
#guard refusal .contract "@custom:key in 2nd: balance == 0" ==
  some "`@custom:key in`: the state name `2nd` is not an identifier"
#guard refusal .contract "@custom:key in Broken:" ==
  some "`@custom:key in` needs a fact after the colon"

-- `transition`
#guard refusal .function "@custom:key transition InUse Broken" ==
  some "`@custom:key transition` needs `->` before its target state, got `InUse Broken`"
#guard refusal .function "@custom:key transition -> Broken" ==
  some "`@custom:key transition` has an empty state name"
#guard refusal .function "@custom:key transition InUse ->" ==
  some "`@custom:key transition` has an empty target state name"
#guard refusal .function "@custom:key transition InUse, InUse -> Broken" ==
  some "`@custom:key transition` repeats the state `InUse`"
#guard refusal .function "@custom:key transition In-Use -> Broken" ==
  some "`@custom:key transition`: the state name `In-Use` is not an identifier"
#guard refusal .function "@custom:key transition InUse -> Broken;" ==
  some "`@custom:key transition`: the target state name `Broken;` is not an identifier"
#guard refusal .function "@custom:key transition InUse -> Broken, Unused" ==
  some "`@custom:key transition` takes one target state, got `Broken, Unused`"
#guard refusal .function "@custom:key transition Unused -> InUse -> Broken" ==
  some "`@custom:key transition` takes one `->` and one target state, \
    got `Unused -> InUse -> Broken`"

-- An unknown directive keeps `keyClauses`' error, and the first error wins.
#guard refusal .contract "@custom:key machin state\n @custom:key in" ==
  some "unknown `@custom:key` directive `machin`"
#guard match keyClauses "@custom:key machin state" with
  | .error e => refusal .contract "@custom:key machin state" == some e
  | .ok _ => false
#guard refusal .function "@custom:key" == some "`@custom:key` needs a directive"

/-! ## Axioms -/

/-- info: 'Solidity.Frontend.keyClauses_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms keyClauses_eq

/-- info: 'Solidity.Frontend.nodeClauses_of_no_directive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nodeClauses_of_no_directive

/-- info: 'Solidity.Frontend.nodeClauses_of_keyClauses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nodeClauses_of_keyClauses

/-- info: 'Solidity.Frontend.nodeClauses_source_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nodeClauses_source_order

end Solidity.Examples.Frontend.MachineDirectives
