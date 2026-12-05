import Solidity.Source.AssumptionV2.EventApproximation.Successor

namespace Solidity.Examples.Source.AssumptionV2EventSuccessor
open Solidity.Source Solidity.Source.AssumptionV2
open Solidity.Source.AssumptionV2.EventSuccessor

/-! A minimal local program (no `SemanticsExamples` import, to keep the module's
peak memory at its direct dependencies). -/

def addr (n : Nat) (h : n < 2 ^ 160 := by decide) : Solidity.Roadmap.Address := ⟨n, h⟩
def word (n : Nat) (h : n < 2 ^ 256 := by decide) : Solidity.Roadmap.Word := ⟨n, h⟩
def s0 {E : Env} : St E := St.init E

def fixed : Solidity.Roadmap.Fixed where
  evm := { keccak := fun _ => 0, keccak_lt := fun _ => by decide,
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun bal _ a => bal a
  regionLen := 1
  rootSlots := 1

def E0 : Env := ⟨[]⟩

def P0 : Solidity.Source.Program E0 where
  body _ := none
  consts _ := none
  inits _ := []
  ctor _ := none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := []

def F0 : Fr := { this := addr 1, sender := addr 2, value := word 0, static := false, contract := "C" }

abbrev Ctx : RCtx := [.address true, .address true, .int IntTy.u256]
def locals : Locals E0.layout Ctx :=
  .cons (.address (addr 9)) (.cons (.address (addr 10)) (.cons (.int 0 (by decide)) .nil))
def amount : RExpr E0 Ctx (.int IntTy.u256) := .local (.there (.there .here))
/-- Solidity `a.send(amount)` on the first local address. -/
def sendA : RExpr E0 Ctx .bool := .send (.local .here) amount
def callA : Solidity.Roadmap.Event := .call (addr 9) (word 0) [] false
def answer : Solidity.Roadmap.Event := .answer (.success []) none

abbrev G : Glob E0 :=
  ⟨P0, .viaIR, fixed, fun _ => word 0, fun _ _ => false, fun _ => .answer (.success []), word 0⟩
abbrev program : Program G.prog := Program.legacy P0

def sendInvocation : Traversal.Invocation E0 Ctx (RVal E0.layout .bool) :=
  .expression F0 true [] [] sendA
def dispatchInvocation (input : Solidity.Roadmap.Bytes) : Traversal.Invocation E0 [] Solidity.Roadmap.Bytes :=
  .dispatch F0 [] [] input

/-- The real `a.send(0)` expression: horizon 3 stops after the call event,
horizon 4 reaches the environment answer. The pair below is not trivial. -/
theorem send_runs :
    ((sendInvocation.run G program none 3).run (locals, s0)) =
      (.error (.source .timeout), (locals, { s0 with events := [callA] })) ∧
    ((sendInvocation.run G program none 4).run (locals, s0)).2.2.events = [callA, answer] := by
  exact ⟨rfl, rfl⟩

/-- The assembled step applied to the actual pair (horizons 2 and 3) of a real
program, with the control arms as the only named premises. -/
theorem assembled_step
    (hStatement : StatementArm G program none 2 (family G program none 2) (family G program none 3))
    (hItems : ItemsArm G program none 2 (family G program none 2) (family G program none 3))
    (hLoop : LoopArm G program none 2 (family G program none 2) (family G program none 3))
    (hModifiers : ModifiersArm G program none 2 (family G program none 2) (family G program none 3))
    (ih : FamilyEventApprox (family G program none 2) (family G program none 3)) :
    FamilyEventApprox (family G program none 3) (family G program none 4) :=
  family_step G program none 2 hStatement hItems hLoop hModifiers ih

/-- The assembled family comparison reaches actual `a.send(0)` evaluation through
`inFamily_actual`: the timeout trace is a prefix of the answered trace. -/
theorem assembled_send
    (hStatement : StatementArm G program none 2 (family G program none 2) (family G program none 3))
    (hItems : ItemsArm G program none 2 (family G program none 2) (family G program none 3))
    (hLoop : LoopArm G program none 2 (family G program none 2) (family G program none 3))
    (hModifiers : ModifiersArm G program none 2 (family G program none 2) (family G program none 3))
    (ih : FamilyEventApprox (family G program none 2) (family G program none 3)) :
    EventApprox (sendInvocation.run G program none 3) (sendInvocation.run G program none 4) :=
  FamilyEventApprox.run G program none
    (assembled_step hStatement hItems hLoop hModifiers ih) sendInvocation

/-- Landed expression arm: the successor's expression case needs only the
predecessor comparison, read at actual evaluation through `inFamily_actual`. -/
theorem landed_expression (n : Nat)
    (ih : FamilyEventApprox (family G program none n) (family G program none (n + 1))) :
    EventApprox (sendInvocation.run G program none (n + 1))
      (sendInvocation.run G program none (n + 2)) := by
  rw [← Traversal.Invocation.inFamily_actual, ← Traversal.Invocation.inFamily_actual]
  exact EventExpressions.expression ih G program none n F0 true [] [] sendA

/-- Landed dispatch arm: the same predecessor comparison alone compares actual
dispatch of arbitrary calldata at the successor horizons. -/
theorem landed_dispatch (n : Nat) (input : Solidity.Roadmap.Bytes)
    (ih : FamilyEventApprox (family G program none n) (family G program none (n + 1))) :
    EventApprox ((dispatchInvocation input).run G program none (n + 1))
      ((dispatchInvocation input).run G program none (n + 2)) := by
  rw [← Traversal.Invocation.inFamily_actual, ← Traversal.Invocation.inFamily_actual]
  exact RuntimeEvent.dispatch G program none n ih F0 [] [] input

end Solidity.Examples.Source.AssumptionV2EventSuccessor

-- Exact axiom audit: only the three standard axioms.

/-- info: 'Solidity.Source.AssumptionV2.EventSuccessor.successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.EventSuccessor.successor

/-- info: 'Solidity.Source.AssumptionV2.EventSuccessor.family_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.EventSuccessor.family_step

/-- info: 'Solidity.Examples.Source.AssumptionV2EventSuccessor.send_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventSuccessor.send_runs

/-- info: 'Solidity.Examples.Source.AssumptionV2EventSuccessor.assembled_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventSuccessor.assembled_step

/-- info: 'Solidity.Examples.Source.AssumptionV2EventSuccessor.assembled_send' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventSuccessor.assembled_send

/-- info: 'Solidity.Examples.Source.AssumptionV2EventSuccessor.landed_expression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventSuccessor.landed_expression

/-- info: 'Solidity.Examples.Source.AssumptionV2EventSuccessor.landed_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.Source.AssumptionV2EventSuccessor.landed_dispatch
