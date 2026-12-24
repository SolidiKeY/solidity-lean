import Solidity.MachineSpec.Exact
import Solidity.Calculus.Spec

/-!
# PiggyBank as a state machine

SolKey's `PiggyBank` (`tests/migration/solkey/`) with its states as clause data.
-/

namespace Solidity.Examples.MachineSpec

open Solidity.MachineSpec

/-- The contract; paying itself would leave `net(owner)` as it is, hence the `requires`. -/
def PiggyBank : Contract := contract!{
  enum PiggyBankState { Unused, InUse, Broken }
  address owner;
  PiggyBankState state;
  uint balance;
  constructor(address _owner) { owner = _owner; state = PiggyBankState.Unused; balance = 0; }
  function addMoney() public payable {
    require(msg.sender == owner);
    require(state != PiggyBankState.Broken);
    balance = balance + msg.value;
    state = PiggyBankState.InUse;
  }
  requires msg.sender != this;
  function breakPiggyBank() public {
    require(msg.sender == owner);
    require(state == PiggyBankState.InUse);
    uint b = balance;
    state = PiggyBankState.Broken;
    payable(owner).transfer(b);
  }
  function total() public returns (uint r) { r = balance; }
  function reset() internal { balance = 0; }
}

/-- Its machine. -/
def piggy : Machine where
  var := "state"
  enum := "PiggyBankState"
  external := ["addMoney", "breakPiggyBank", "total"]
  initial := ["Unused"]
  facts := [⟨["Unused", "InUse"], spec!(balance == net(owner))⟩, ⟨["Broken"], spec!(net(owner) == 0)⟩]
  lines := [("addMoney", ⟨["Unused", "InUse"], "InUse"⟩), ("breakPiggyBank", ⟨["InUse"], "Broken"⟩)]

/-! ## The clauses -/

private abbrev E (S : Name) : SpecExpr := .field (.name "PiggyBankState") S

/-- The states and the two facts, as invariants. -/
example : (piggy.annotate PiggyBank).inv =
    [.member .uint (.name "state") [E "Unused", E "InUse", E "Broken"],
      .imp (.member .uint (.name "state") [E "Unused", E "InUse"]) spec!(balance == net(owner)),
      .imp (.member .uint (.name "state") [E "Broken"]) spec!(net(owner) == 0)] := rfl

/-- Two lines of one function are one clause. -/
example : ({ piggy with lines := piggy.lines ++ [("addMoney", ⟨["Broken"], "Unused"⟩)] } :
      Machine).callClause "addMoney" =
    .binop .or
      (.binop .and (.member .uint (.old (.name "state")) [E "Unused", E "InUse"])
        spec!(state == PiggyBankState.InUse))
      (.binop .and (.member .uint (.old (.name "state")) [E "Broken"])
        spec!(state == PiggyBankState.Unused)) := rfl

/-- A public function without a line keeps the state. -/
example : piggy.callClause "total" = spec!(state == \old(state)) := rfl

/-- The constructor ends in an initial state. -/
example : (piggy.annotate PiggyBank).ctor.map (·.spec.ensures) =
    some [.member .uint (.name "state") [E "Unused"]] := rfl

/-- An internal function gets no clause, an external one exactly one. -/
example : (piggy.annotate PiggyBank).funs.map (fun p => (p.1, p.2.spec.ensures.length)) =
    [("addMoney", 1), ("breakPiggyBank", 1), ("total", 1), ("reset", 0)] := rfl

/-- `Broken` is the only final state. -/
example : (piggy.states PiggyBank).filter piggy.final = ["Broken"] := by decide

/-! ## Accepted -/

/-- The first error, if any. -/
private def verdict (m : Machine) (C : Contract := PiggyBank) : Except String Unit :=
  (m.translate C).map fun _ => ()

theorem piggy_accepted : piggy.Accepted PiggyBank := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := piggy.annotate PiggyBank

/-- The specification compiler reads the clauses. -/
example : List (Fml Specified []) := [spec[Specified]{constructor}, spec[Specified]{addMoney},
  spec[Specified]{breakPiggyBank}, spec[Specified]{total}]

/-! ## Refused, one input per check -/

/-- info: Except.error "unknown state Unusd in the constructor: the states of PiggyBankState are Unused, InUse, Broken" -/
#guard_msgs in #eval verdict { piggy with initial := ["Unusd"] }

/-- info: Except.error "machine balance: balance is not a state variable of the enum PiggyBankState" -/
#guard_msgs in #eval verdict { piggy with var := "balance" }

/-- info: Except.error "transition Broken -> Unused of reset: reset is not a public or external function" -/
#guard_msgs in #eval verdict { piggy with lines := piggy.lines ++ [("reset", ⟨["Broken"], "Unused"⟩)] }

/-- info: Except.error "state Broken is never reached: no transition or constructor ends in it" -/
#guard_msgs in #eval verdict { piggy with lines := [("addMoney", ⟨["Unused", "InUse"], "InUse"⟩)] }

/-- info: Except.error "mint is listed as external, but the contract declares no such function" -/
#guard_msgs in #eval verdict { piggy with external := "mint" :: piggy.external }

/-- The return `state` hides the variable. -/
def Hiding : Contract := contract!{
  enum S { A } S state; function f() public returns (uint state) { state = 1; } }

/-- info: Except.error "f: a parameter or return named state or S hides the machine's" -/
#guard_msgs in
#eval verdict { var := "state", enum := "S", external := ["f"], initial := ["A"] } Hiding

/-- `msg.sender` would be the caller, not a state. -/
def Taken : Contract := contract!{ enum msg { sender, value } msg state; }

/-- info: Except.error "the enum name msg already names something else in a clause" -/
#guard_msgs in
#eval verdict { var := "state", enum := "msg", external := [], initial := ["sender", "value"] } Taken

end Solidity.Examples.MachineSpec
