import Solidity.Source.AssumptionV2.Recursive
import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes
import Solidity.Tools.Run

/-! Controls for the push, delete and tuple execution equations
(Correctness/Lowering/Total/Pipeline/Simulation/StraightPushTuple.lean (deleted; no longer checked)).

Each program is elaborated by the production lowering (`sol[…]{ … }`) and run
typed from `State.exampleStore` (`Prog.runT`).  An empty `pop` and a checked
overflow revert with no data (`docs/semantic-gaps.md`, "Revert data"), which
`pop_empty` and `pushOpAssign_place` state. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.StraightPushTuple

open Correctness.Lowering.Total.Pipeline.Simulation.StraightPushTuple

/-! `values.push();` appends the default; `values.push(7);` appends `7`. -/

/-- info: true -/
#guard_msgs in
#eval (Prog.runT State.exampleStore (sol[StandardExample]{
    values.push(); uint n = values.length; assert(n == 1); assert(values[0] == 0); })).isOk

/-- info: true -/
#guard_msgs in
#eval (Prog.runT State.exampleStore (sol[StandardExample]{
    values.push(7); assert(values[0] == 7); })).isOk

/-! `values.push() += 5;` appends `0` and adds `5`; `values.push() -= 1;`
underflows on the fresh slot and reverts. -/

/-- info: true -/
#guard_msgs in
#eval (Prog.runT State.exampleStore (sol[StandardExample]{
    values.push() += 5; assert(values[0] == 5); })).isOk

/-- info: "Solidity.THalt.revert" -/
#guard_msgs in
#eval match Prog.runT State.exampleStore (sol[StandardExample]{ values.push() -= 1; }) with
  | .ok _ => "ok" | .error h => reprStr h

/-! `Person storage p = people.push();`: the alias names the appended element. -/

/-- info: true -/
#guard_msgs in
#eval (Prog.runT State.exampleStore (sol[StandardExample]{
    Person storage p = people.push(); p.age = 3; assert(people[0].age == 3); })).isOk

/-! `delete alice.age;` resets the storage slot. -/

/-- info: true -/
#guard_msgs in
#eval (Prog.runT State.exampleStore (sol[StandardExample]{
    alice.age = 30; delete alice.age; assert(alice.age == 0); })).isOk

/-! `(uint a, , uint c) = (1, 2, 3);`: the omitted component is not bound. -/

/-- info: true -/
#guard_msgs in
#eval (Prog.runT State.exampleStore (sol[StandardExample]{
    (uint a, , uint c) = (1, 2, 3); assert(a == 1); assert(c == 3); })).isOk

/-! `(a, b) = (values[5], 3);` on an empty array: the right-hand side reverts
before any target is written. -/

/-- info: "Solidity.THalt.revert" -/
#guard_msgs in
#eval match Prog.runT State.exampleStore (sol[StandardExample]{
    uint a = 1; uint b = 2; (a, b) = (values[5], 3); }) with
  | .ok _ => "ok" | .error h => reprStr h

/-! `values.pop();` on an empty array reverts. -/

/-- info: "Solidity.THalt.revert" -/
#guard_msgs in
#eval match Prog.runT State.exampleStore (sol[StandardExample]{ values.pop(); }) with
  | .ok _ => "ok" | .error h => reprStr h

/-- `b.push(a)` at a full array is exhaustion, never divergence. -/
theorem full_push_exhausts {C Γ E} {b : SPath C Γ (.array E)} {v : Option (Src C Γ E)}
    {σ : State C Γ} {ref : SRef C (.ref (.array E))} {x : Option (SVal E)}
    (hb : b.resolveT σ = .ok ref) (hx : pushArg v σ = .ok x) (hf : σ.storage.full ref = true) :
    TRun.push b v σ = .error .exhausted ∧ TRun.push b v σ ≠ .error .diverge :=
  ⟨push_full hb hx hf, by rw [push_full hb hx hf]; intro h; cases h⟩

/-- `b.push() += r`: a failing right-hand side wins over a failing receiver. -/
theorem pushOpAssign_rhs_first {C Γ p} (op : BinOp) (b : SPath C Γ (.array (.prim p)))
    {rhs : Val C Γ p} {σ : State C Γ} (hr : rhs.evalT σ = .error .panic) :
    TRun.pushOpAssign op b rhs σ = .error .panic :=
  pushOpAssign_rhs_error op b hr

/-- `(T a, , U c) = e;` whose right-hand side halts with `w`: nothing is bound, the
outer locals kept, the halt and the globals the tuple left are the statement's. -/
theorem tuple_rhs_halts {E : Source.Env} {R : List Source.STy} {M : Bool} {k : Source.SCtx}
    {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.AssumptionV2.Continuation E)) (ops : Source.AssumptionV2.StatementCalls E)
    (path : List Nat) (calls : List Source.Decl) {σs : List Source.STy}
    (slots : List (Option Source.STy)) (e : Source.RExpr E Γ (.tuple σs))
    (h : Source.slotsFit E.isBase E.mapFree slots σs = true) (l : Source.Locals E.layout Γ)
    (outer : Source.Locals E.layout []) (st : Source.St E) {w l1 st1}
    (hexpr : (ops.expression F (path ++ [0]) calls e).run (l, st) = (.error w, (l1, st1))) :
    (Source.AssumptionV2.StatementStep.old (R := R) (M := M) (k := k) G F n nps ph ops path calls
        (.declTuple slots e h) l).run (outer, st) = (.error w, (outer, st1)) :=
  declTuple_run G F n nps ph ops path calls slots e h l outer st hexpr

/-- `(T a, , U c) = e`: an omitted component is skipped, not converted. -/
theorem omitted_component {E : Source.Env} {Γ' : Source.RCtx} (F : Source.Fr) (n : Nat)
    {σ : Source.STy} (x : Source.RVal E.layout σ) {Γ : Source.RCtx}
    (l : Source.Locals E.layout Γ) :
    Source.pushVals (Γ' := Γ') F n [none] (.cons x .nil) l = pure l :=
  pushVals_omitted F n [] x .nil l

/-- info: 'Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightPushTuple.pushOpAssign_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pushOpAssign_place

/-! The axiom audit of every equation of this step (standard axioms only). -/

#print axioms pushArg
#print axioms push_eq
#print axioms push_receiver_error
#print axioms push_value_error
#print axioms push_full
#print axioms push_ok
#print axioms push_store_none
#print axioms pushOpAssign_rhs_error
#print axioms pushOpAssign_receiver_error
#print axioms pushOpAssign_full
#print axioms pushOpAssign_place_none
#print axioms pushIncDec_receiver_error
#print axioms pushIncDec_full
#print axioms pushIncDec_place
#print axioms assignLocalPush_eq
#print axioms arhsPush_receiver_error
#print axioms arhsPush_full
#print axioms arhsPush_place
#print axioms declStorage_some_eq
#print axioms rebind_eq
#print axioms pop_eq
#print axioms pop_empty
#print axioms pop_ok
#print axioms delete_eq
#print axioms delete_ok
#print axioms delete_location_error
#print axioms seq_error
#print axioms seq_ok
#print axioms deleteFrom
#print axioms delete_run
#print axioms deleteLoc_stor
#print axioms deleteLoc_local
#print axioms tupleFrom
#print axioms declTuple_run
#print axioms pushVals_omitted
#print axioms pushVals_kept
#print axioms source_tuple_lval_paren
#print axioms source_tuple_lval_none

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.StraightPushTuple
