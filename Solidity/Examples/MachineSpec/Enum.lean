import Solidity.MachineSpec.Exact
import Solidity.Examples.Benchmark.SolkeyData.Enum
import Solidity.Tools.Counterexample

/-!
# Enum as a state machine

The benchmark `Enum` (`Examples/Benchmark/SolkeyData/Enum.lean`) with its states as clause
data. `set(_status)` stores a state the caller chooses, so it has a line to each state.

An obligation reads an enum as a `uint`, both the parameter `_status` and the stored `status`.
The machine's invariant that `status` is a declared state bounds the stored one, so `cancel`
and `reset` meet their obligations; without it they do not (`Unranged`). Nothing bounds
`_status`, so the obligation of `set` is false (`set_refuted`), and holds once
`requires _status <= Status.Canceled` is written (`Bounded`). That gap is in how enums are read,
not in the machine: `solc` reverts when it decodes an argument above `4`.
-/

namespace Solidity.Examples.MachineSpec.Enum

open Semantics Solidity.MachineSpec Solidity.Examples.Benchmark.SolkeyData.Enum
open scoped Scoped

/-- The members of `Status`. -/
def all : List Name := ["Pending", "Shipped", "Accepted", "Rejected", "Canceled"]

/-- Its machine: `set` stores its argument, `cancel` stores `Canceled`, `reset` deletes
`status`, which is `Pending`, and `get` only reads. No body tests the state it starts from. -/
def status : Machine where
  var := "status"
  enum := "Status"
  external := ["get", "set", "cancel", "reset"]
  initial := ["Pending"]
  lines := all.map (fun T => ("set", ⟨all, T⟩)) ++
    [("cancel", ⟨all, "Canceled"⟩), ("reset", ⟨all, "Pending"⟩)]

/-! ## Accepted -/

theorem status_accepted : status.Accepted Enum := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def Specified : Contract := status.annotate Enum

example : status.states Enum = all := by decide

/-- No state is final. -/
example : (status.states Enum).filter status.final = [] := by decide

/-- A line's target is a state; `set`'s argument is none. -/
private def argumentLine : Machine := { status with lines := ("set", ⟨all, "_status"⟩) :: status.lines }

/-- info: Except.error "unknown state _status in a transition of set: the states of Status are Pending, Shipped, Accepted, Rejected, Canceled" -/
#guard_msgs in #eval (argumentLine.translate Enum).map fun _ => ()

/-! ## The clauses -/

/-- `e` is a declared state. -/
private abbrev declared (e : SpecExpr) : SpecExpr :=
  .member .uint e (all.map (.field (.name "Status")))

/-- `\old(status) \in(all) && status == Status.T`. -/
private abbrev to (T : Name) : SpecExpr :=
  .binop .and (declared (.old (.name "status")))
    (.binop .eqB (.name "status") (.field (.name "Status") T))

example : status.callClause "get" = spec!(status == \old(status)) := rfl
example : status.callClause "cancel" = to "Canceled" := rfl
example : status.callClause "reset" = to "Pending" := rfl
example : status.callClause "set" = .binop .or (.binop .or (.binop .or (.binop .or
    (to "Pending") (to "Shipped")) (to "Accepted")) (to "Rejected")) (to "Canceled") := rfl

/-- The source declares no constructor; the implicit one is written out and ends in `Pending`. -/
example : Enum.ctor.isNone ∧ Specified.ctor.map (·.spec.ensures) =
    some [.member .uint (.name "status") [.field (.name "Status") "Pending"]] := ⟨rfl, rfl⟩

/-- Every external function keeps its written clause and gets one more; the one invariant says that
`status` is a declared state. -/
example : Specified.inv = [declared (.name "status")] ∧ Specified.funs.map (fun p => (p.1, p.2.spec.ensures.length)) =
    [("get", 2), ("set", 2), ("cancel", 2), ("reset", 2)] := ⟨rfl, rfl⟩

/-! ## The obligations of the contract itself -/

/-- The parameter is a `uint`. -/
example : (lookupBy "set" Enum.funs).map (·.params) = some [("_status", .prim .uint)] := rfl

theorem constructor_spec : ⊢ spec[Specified]{constructor} := by sol_prove
theorem get_spec : ⊢ spec[Specified]{get} := by sol_auto
theorem cancel_spec : ⊢ spec[Specified]{cancel} := by sol_auto
theorem reset_spec : ⊢ spec[Specified]{reset} := by sol_auto

/-- The storage whose `status` is the word `n`. -/
private abbrev stored (n : Nat) : Storage Enum := .cons (.prim (uintOfNat n)) .nil

/-- `¬ ⊢ φ` from a state where `φ`, its parameters bound to `vals`, evaluates to false. -/
private theorem refuted {C : Contract} {φ : Fml C []} (vals : List (Var × CallValue))
    (σ : State C []) (h : Fml.eval3Peel (Tools.poolDom []) vals σ φ = .ff) : ¬ (⊢ φ) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel vals σ h)

/-- **`_status` is unbounded.** From `Pending`, `set(5)` stores `5`, which is no state. `solc`
refuses the call: it reverts, without data, when it decodes an argument above `4`. -/
theorem set_refuted : ¬ (⊢ spec[Specified]{set}) := by
  refine refuted (C := Specified) [(.user "_status", .uint (uintOfNat 5))] (.ofStorage (stored 0)) ?_
  decide +kernel

/-- `Specified` without the invariant that `status` is a declared state. -/
def Unranged : Contract := { Specified with inv := [] }

/-- **The invariant is needed.** Without it, from the word `5`, `cancel()` ends in `Canceled`,
but it did not start in a declared state, as each line of the machine says. -/
theorem cancel_refuted : ¬ (⊢ spec[Unranged]{cancel}) := by
  refine refuted (C := Unranged) [] (.ofStorage (stored 5)) ?_
  decide +kernel

/-- `reset()` from the word `5`, likewise. -/
theorem reset_refuted : ¬ (⊢ spec[Unranged]{reset}) := by
  refine refuted (C := Unranged) [] (.ofStorage (stored 5)) ?_
  decide +kernel

/-! ## With the bound on the argument written out -/

/-- `x <= Status.Canceled`: `x` is one of the five members. -/
private abbrev bound (x : Name) : SpecExpr := .binop .le (.name x) spec!(Status.Canceled)

/-- `Enum` with `requires _status <= Status.Canceled` on `set`. -/
def Bounded : Contract := contract!{
  enum Status { Pending, Shipped, Accepted, Rejected, Canceled }
  Status public status;
  ensures \result == status && status == \old(status);
  function get() public view returns (Status s) { return status; }
  requires _status <= Status.Canceled;
  ensures status == _status;
  function set(Status _status) public { status = _status; }
  ensures status == Status.Canceled;
  function cancel() public { status = Status.Canceled; }
  ensures status == Status.Pending;
  function reset() public { delete status; }
}

/-- The clause is the only difference. -/
example : Bounded = { Enum with funs := Enum.funs.map fun (f, d) =>
    (f, if f == "set" then { d with spec.requires := [bound "_status"] } else d) } := rfl

/-- The translated contract. -/
def BoundedSpecified : Contract := status.annotate Bounded

theorem bounded_accepted : status.Accepted Bounded := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- With the `requires`, `set` meets its obligation too. -/
theorem bounded_set_spec : ⊢ spec[BoundedSpecified]{set} := by sol_auto

/-- `BoundedSpecified` without the machine's invariant. -/
def BoundedUnranged : Contract := { BoundedSpecified with inv := [] }

/-- The `requires` alone is not enough: `set(0)` from the word `5` starts in no state. -/
theorem bounded_set_refuted : ¬ (⊢ spec[BoundedUnranged]{set}) := by
  refine refuted (C := BoundedUnranged) [(.user "_status", .uint (uintOfNat 0))] (.ofStorage (stored 5)) ?_
  decide +kernel

/-- `Bounded` with `invariant status <= Status.Canceled`, the machine's invariant said by hand:
having both changes nothing. -/
def Stored : Contract := { Bounded with inv := [bound "status"] }

theorem stored_accepted : status.Accepted Stored := Machine.translate_isOk_iff.1 ⟨_, rfl⟩

/-- The translated contract. -/
def StoredSpecified : Contract := status.annotate Stored

theorem stored_constructor_spec : ⊢ spec[StoredSpecified]{constructor} := by sol_prove
theorem stored_get_spec : ⊢ spec[StoredSpecified]{get} := by sol_auto
theorem stored_set_spec : ⊢ spec[StoredSpecified]{set} := by sol_auto
theorem stored_cancel_spec : ⊢ spec[StoredSpecified]{cancel} := by sol_auto
theorem stored_reset_spec : ⊢ spec[StoredSpecified]{reset} := by sol_auto

/-! ## The generated clauses and the written ones

`written f` and `generated f` are the two `ensures` of `f` in `Specified`; an implication
between them is read where `f`'s obligation reads its `ensures`, for every value of the
locals, of `old` and of the storage. The source has no constructor, so the constructor's
clause has no written one to compare with. -/

private def written (f : Name) : SpecExpr :=
  ((lookupBy f Enum.funs).bind (·.spec.ensures.head?)).getD (.bool false)

private abbrev generated (f : Name) : SpecExpr := status.callClause f

example : ["get", "set", "cancel", "reset"].map written =
    [spec!(\result == status && status == \old(status)), spec!(status == _status),
      spec!(status == Status.Canceled), spec!(status == Status.Pending)] := rfl

/-- The clause `e` at the end of `f`, closed over the locals there. -/
private def clause (f : Name) (e : SpecExpr) : Except String (Fml Specified []) := do
  let O ← specObligationWithContextV1 Specified f
  pure (Fml.closeN false O.modal.names
    (← (← e.fml Specified O.pieces.postContext) O.modal.names))

open Lean Elab Term in
/-- `clause% f, e`: the formula `clause f e` gives. -/
local elab "clause% " f:str ", " e:term : term => do
  elabAgainst (← `(Specified)) fun q => `((clause $f $e).map (Fml.quote $q))

/-- `get`: the written clause says more, namely what is returned. -/
theorem get_written : ⊢ clause% "get", .imp (written "get") (generated "get") := by sol_auto

/-- `cancel`: the generated clause is the written one and where the call started. -/
theorem cancel_generated : ⊢ clause% "cancel", .iff (generated "cancel")
    (.binop .and (declared (.old (.name "status"))) (written "cancel")) := by sol_auto

/-- `reset`, likewise. -/
theorem reset_generated : ⊢ clause% "reset", .iff (generated "reset")
    (.binop .and (declared (.old (.name "status"))) (written "reset")) := by sol_auto

/-- `set`: its five lines say no more than that it goes from a state to a state. -/
theorem set_generated : ⊢ clause% "set", .iff (generated "set")
    (.binop .and (declared (.old (.name "status"))) (declared (.name "status"))) := by sol_auto

/-- `set`: between declared states the written clause gives the generated one. -/
theorem set_written : ⊢ clause% "set", .imp (.binop .and (declared (.old (.name "status")))
    (.binop .and (declared (.name "_status")) (written "set"))) (generated "set") := by sol_auto

/-- The lines of `set` do not say which state was asked for, so `status == _status` stays an
ordinary clause. -/
theorem set_lines_weaker :
    ¬ (⊢ clause% "set", .imp (generated "set") (written "set")) := by sol_refute

/-! ## Axioms -/

/-- info: 'Solidity.Examples.MachineSpec.Enum.status_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms status_accepted
/-- info: 'Solidity.Examples.MachineSpec.Enum.constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constructor_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.get_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.cancel_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.reset_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reset_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.set_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_refuted
/-- info: 'Solidity.Examples.MachineSpec.Enum.cancel_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_refuted
/-- info: 'Solidity.Examples.MachineSpec.Enum.reset_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reset_refuted
/-- info: 'Solidity.Examples.MachineSpec.Enum.bounded_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded_accepted
/-- info: 'Solidity.Examples.MachineSpec.Enum.bounded_set_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded_set_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.bounded_set_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded_set_refuted
/-- info: 'Solidity.Examples.MachineSpec.Enum.stored_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_accepted
/-- info: 'Solidity.Examples.MachineSpec.Enum.stored_constructor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_constructor_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.stored_get_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_get_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.stored_set_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_set_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.stored_cancel_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_cancel_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.stored_reset_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_reset_spec
/-- info: 'Solidity.Examples.MachineSpec.Enum.get_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_written
/-- info: 'Solidity.Examples.MachineSpec.Enum.cancel_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cancel_generated
/-- info: 'Solidity.Examples.MachineSpec.Enum.reset_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reset_generated
/-- info: 'Solidity.Examples.MachineSpec.Enum.set_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_generated
/-- info: 'Solidity.Examples.MachineSpec.Enum.set_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_written
/-- info: 'Solidity.Examples.MachineSpec.Enum.set_lines_weaker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_lines_weaker

end Solidity.Examples.MachineSpec.Enum
