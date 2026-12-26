import Solidity.MachineSpec.Exact
import Solidity.Examples.Benchmark.Defi.RefundEscrow
import Solidity.Calculus.SolSpec
import Solidity.Tools.Verify

/-!
# The refund escrow as a state machine

The port `Examples/Benchmark/Defi/RefundEscrow.lean` with its phases as clause data.

The port stores its phase in a plain `uint` (Active 0, Refunding 1, Closed 2) and
declares no enum, and a machine names the states of an enum. So the front end refuses
every machine for the port itself (`port_refused`). The machine is accepted for
`Phased`, the port's contract data with `state` marked as the source's `enum State`:
same variables, bodies and written clauses, one enum and one width mark more. The bodies
keep the port's numbers, where Solidity source would write the members.

All six obligations hold there, each with the port's written clauses included: five are
derived in the calculus (`⊢`), `beneficiaryWithdraw`'s is shown valid (`⊨ᶠ`). For the port
itself, `Numbered` states the machine's `ensures` clauses with the stored numbers, and the same
six hold in the same way.

Each function requires one phase by equality, so no obligation needs `state <= 2` on entry:
`Numbered` leaves out the machine's invariant that `state` is a declared phase.
-/

namespace Solidity.Examples.MachineSpec.RefundEscrow

open Solidity.MachineSpec Semantics
open scoped Scoped

/-- The port. -/
abbrev Port : Contract := Benchmark.Defi.RefundEscrow.RefundEscrow

/-! ## The machine -/

/-- The machine: `deposit`, `beneficiaryWithdraw` and `withdraw` stay in the one phase
they run in, `close` and `enableRefunds` leave `Active`. -/
def escrow : Machine where
  var := "state"
  enum := "State"
  external := ["deposit", "close", "enableRefunds", "beneficiaryWithdraw", "withdraw"]
  initial := ["Active"]
  lines := [("deposit", ⟨["Active"], "Active"⟩), ("close", ⟨["Active"], "Closed"⟩),
    ("enableRefunds", ⟨["Active"], "Refunding"⟩),
    ("beneficiaryWithdraw", ⟨["Closed"], "Closed"⟩), ("withdraw", ⟨["Refunding"], "Refunding"⟩)]

/-- info: Except.error "machine state: state is not a state variable of the enum State" -/
#guard_msgs in #eval (escrow.translate Port).map fun _ => ()

/-- No machine at all is accepted for the port: it declares no enum. -/
theorem port_refused (m : Machine) : ¬ m.Accepted Port := fun h =>
  absurd h.enumVar.2.2.1 (by simp [show Port.enums = [] from rfl, lookupBy])

/-! ## The port with its phases declared -/

/-- The port's state variables, `state` at the source's enum. -/
def Declared : Contract := contract!{
  enum State { Active, Refunding, Closed }
  address owner;
  address beneficiary;
  State state;
  mapping(address => uint) deposits;
}

/-- The port with these declarations. -/
def Phased : Contract := { Port with enums := Declared.enums, widths := Declared.widths }

/-- The variables are the port's, and the enum's mark is the only new width. -/
example : Declared.vars = Port.vars ∧
    Declared.widths.filter (·.1 != "state#enum") = Port.widths := ⟨rfl, rfl⟩

/-- The members stand in the order of the port's numbers. -/
example : escrow.states Phased = ["Active", "Refunding", "Closed"] := rfl

theorem escrow_accepted : escrow.Accepted Phased := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := escrow.annotate Phased

/-- Every phase has a line that starts in it. -/
example : (escrow.states Phased).filter escrow.final = [] := by decide

/-- `Active` is the only phase that a line leaves for another one. -/
example : (escrow.lines.filter fun (_, l) => l.sources != [l.target]).map (·.2) =
    [⟨["Active"], "Closed"⟩, ⟨["Active"], "Refunding"⟩] := by decide

/-! ## The clauses it adds -/

private abbrev E (S : Name) : SpecExpr := .field (.name "State") S

/-- `\old(state) \in(s) && state == t`. -/
private abbrev step (s t : SpecExpr) : SpecExpr :=
  .binop .and (.member .uint (.old (.name "state")) [s]) (.binop .eqB (.name "state") t)

/-- The machine has no fact, so the one invariant says that `state` is a declared phase. -/
example : Specified.inv =
    [.member .uint (.name "state") [E "Active", E "Refunding", E "Closed"]] := rfl

/-- One clause for each function, after the port's own. -/
example : Specified.funs.map (fun p => (p.1, p.2.spec.ensures)) =
    (Port.funs.map fun p => (p.1, p.2.spec.ensures)).zipWith (fun p e => (p.1, p.2 ++ [e]))
      [step (E "Active") (E "Active"), step (E "Active") (E "Closed"),
        step (E "Active") (E "Refunding"), step (E "Closed") (E "Closed"),
        step (E "Refunding") (E "Refunding")] := rfl

/-- The constructor ends in `Active`. -/
example : Specified.ctor.map (·.spec.ensures) = Port.ctor.map fun d =>
    d.spec.ensures ++ [.member .uint (.name "state") [E "Active"]] := rfl

/-! ## The obligations -/

/-- The constructor ends in `Active`. -/
theorem constructor_spec : ⊢ spec[Specified]{constructor} := by sol_prove

/-- `deposit(payee)`: `Active -> Active`. -/
theorem deposit_spec : ⊢ spec[Specified]{deposit} := by
  sol_prove
  all_goals (sol_leaf; sol_merge; sol_close)

/-- `close()`: `Active -> Closed`. -/
theorem close_spec : ⊢ spec[Specified]{close} := by sol_prove

/-- `enableRefunds()`: `Active -> Refunding`. -/
theorem enableRefunds_spec : ⊢ spec[Specified]{enableRefunds} := by sol_prove

/-- `sol_spec_try` leaves one goal, the port's written `address(this).balance == 0`: it does
not unfold what the transfer leaves of the contract's own balance. -/
local macro "sol_spec_paid" : tactic => `(tactic|
  (sol_spec_try
   rename_i x _ h
   simp only [State.pay, State.glob, State.push, CloseS.Landed.tx_eq, CloseS.Landed.selfBalance_eq,
     if_neg h, Int.sub_self, Int.toNat_zero]
   rfl))

/-- `beneficiaryWithdraw()`: `Closed -> Closed`. Valid, not derived: the port records that the
calculus has no rule for the balance a transfer leaves, which its written clause asks for. -/
theorem beneficiaryWithdraw_spec : ⊨ᶠ spec[Specified]{beneficiaryWithdraw} := by
  sol_spec_paid

/-- `withdraw(payee)`: `Refunding -> Refunding`. -/
theorem withdraw_spec : ⊢ spec[Specified]{withdraw} := by
  sol_prove
  all_goals (sol_leaf; sol_merge; sol_close)

/-! ## The port itself, with its numbers

The same clauses with `0`, `1` and `2` for the members, over the port as it is. -/

/-- A member as the number the port stores: its position in the enum. -/
private def number (S : Name) : SpecExpr := .num ((escrow.states Phased).idxOf S)

/-- The functions' clauses in numbers, in the order of the port's functions. -/
def numbers : List SpecExpr :=
  [step (.num 0) (.num 0), step (.num 0) (.num 2), step (.num 0) (.num 1),
    step (.num 2) (.num 2), step (.num 1) (.num 1)]

/-- They are the lines of `escrow`, and `Active` is `0`. -/
example : (numbers.map fun e => [e]) = Port.funs.map (fun p => (escrow.linesOf p.1).map fun l =>
      .binop .and (.member .uint (.old escrow.here) (l.sources.map number))
        (.binop .eqB escrow.here (number l.target))) ∧
    escrow.initial.map number = [.num 0] := ⟨rfl, rfl⟩

/-- The port with these clauses. -/
def Numbered : Contract := { Port with
  funs := Port.funs.zipWith (fun (f, d) e => (f, Machine.ensure e d)) numbers
  ctor := Port.ctor.map (Machine.ensure (.member .uint (.name "state") [.num 0])) }

/-- No function is lost, and no declaration added. -/
example : Numbered.funs.map (·.1) = escrow.external ∧ Numbered.enums = [] ∧
    Numbered.widths = Port.widths := ⟨rfl, rfl, rfl⟩

theorem numbered_constructor : ⊢ spec[Numbered]{constructor} := by sol_prove
theorem numbered_deposit : ⊢ spec[Numbered]{deposit} := by sol_auto
theorem numbered_close : ⊢ spec[Numbered]{close} := by sol_prove
theorem numbered_enableRefunds : ⊢ spec[Numbered]{enableRefunds} := by sol_prove
theorem numbered_beneficiaryWithdraw : ⊨ᶠ spec[Numbered]{beneficiaryWithdraw} := by sol_spec_paid
theorem numbered_withdraw : ⊢ spec[Numbered]{withdraw} := by sol_auto

/-! ## Control: one wrong transition -/

/-- `escrow` with `close` ending in `Refunding`. -/
def misclosed : Machine := { escrow with lines := escrow.lines.map fun (f, l) =>
  (f, if f == "close" then { l with target := "Refunding" } else l) }

/-- The front end does not see the wrong line; the obligation does. -/
theorem misclosed_accepted : misclosed.Accepted Phased := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- Its translated contract. -/
def Misclosed : Contract := misclosed.annotate Phased

/-- `close()` ends in `Closed`, not in `Refunding`. -/
theorem misclosed_close_refuted : ¬ (⊨ᶠ spec[Misclosed]{close}) := by sol_refute

/--
info: ✗ close (certified):
  msg.sender = 0, msg.value = 0
  before: owner = 0; beneficiary = 0; state = 0; deposits = {_: 0}
  after: owner = 0; beneficiary = 0; state = 2; deposits = {_: 0}
  fails: ensures \in uint (\old(state); State.Active) && state == State.Refunding
-/
#guard_msgs in #verify Misclosed.close

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.port_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms port_refused
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.escrow_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escrow_accepted
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constructor_spec
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.deposit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deposit_spec
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_spec
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.enableRefunds_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms enableRefunds_spec
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.beneficiaryWithdraw_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms beneficiaryWithdraw_spec
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.withdraw_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_spec
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.numbered_constructor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms numbered_constructor
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.numbered_deposit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numbered_deposit
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.numbered_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numbered_close
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.numbered_enableRefunds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms numbered_enableRefunds
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.numbered_beneficiaryWithdraw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms numbered_beneficiaryWithdraw
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.numbered_withdraw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms numbered_withdraw
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.misclosed_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms misclosed_accepted
/-- info: 'Solidity.Examples.MachineSpec.RefundEscrow.misclosed_close_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms misclosed_close_refuted

end Solidity.Examples.MachineSpec.RefundEscrow
