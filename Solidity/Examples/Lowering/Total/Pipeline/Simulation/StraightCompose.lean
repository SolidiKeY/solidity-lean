import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.StraightCompose
import Solidity.Tools.Run

/-! Kernel-checked actual evaluator controls. Fixed Source statements use the
closed recursive family; intrinsic programs use production elaboration and
`Prog.runT`. SC2 still prevents Source push/pop controls and pairing. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.StraightCompose
open Correctness.Lowering.Total.Pipeline.Simulation.StraightCompose

section Source
open Solidity.Source Solidity.Source.AssumptionV2
variable {E : Env} (G : Glob E) (F : Fr) (st : St E)

/-- The actual closed Source evaluator, with its horizon explicit. -/
abbrev run {Γ Δ : RCtx} (h : Nat) (s : RStmt E [] false .body Γ Δ) (l : Locals E.layout Γ) :=
  ((family G (Program.legacy G.prog) none h).statement F true [] [] 0 none (.legacy s) l).run (.nil, st)

/-- `bool b = true;` succeeds and pushes its evaluated initializer. -/
theorem source_decl_ok : run G F st 8 (.declInit (τ := .bool) (.bool true) (by rfl)) .nil =
    (.ok (.normal (.cons (.bool true) .nil)), (.nil, st)) := rfl

/-- At horizon one the initializer times out, retaining the actual globals. -/
theorem source_decl_fail : run G F st 1 (.declInit (τ := .bool) (.bool true) (by rfl)) .nil =
    (.error (.source .timeout), (.nil, st)) := rfl

/-- `(bool b) = (true);` binds the actual tuple component. -/
theorem source_tuple_ok : run G F st 8
    (.declTuple [some .bool] (.tuple (.cons (.bool true) .nil)) (by rfl)) .nil =
    (.ok (.normal (.cons (.bool true) .nil)), (.nil, st)) := rfl

/-- A tuple initializer timeout binds no component. -/
theorem source_tuple_fail : run G F st 1
    (.declTuple [some .bool] (.tuple (.cons (.bool true) .nil)) (by rfl)) .nil =
    (.error (.source .timeout), (.nil, st)) := rfl

/-- `b = true;` writes the actual local. -/
theorem source_assignment_ok : run G F st 8 (.expr (.assign (.local .here) (.bool true)))
    (.cons (.bool false) .nil) =
    (.ok (.normal (.cons (.bool true) .nil)), (.nil, st)) := rfl

/-- A timed-out assignment halts before the write and retains the actual globals. -/
theorem source_assignment_fail : run G F st 1 (.expr (.assign (.local .here) (.bool true)))
    (.cons (.bool false) .nil) = (.error (.source .timeout), (.nil, st)) := rfl

/-- `delete b;` resets the Source local. -/
theorem source_delete_ok : run G F st 8 (.expr (.delete (.local .here)))
    (.cons (.bool true) .nil) =
    (.ok (.normal (.cons (.bool false) .nil)), (.nil, st)) := rfl

/-- A timed-out delete leaves the actual globals at its halt. -/
theorem source_delete_fail : run G F st 1 (.expr (.delete (.local .here)))
    (.cons (.bool true) .nil) = (.error (.source .timeout), (.nil, st)) := rfl
/-- Total composition permits Source success beside intrinsic exhaustion. -/
theorem mixed_decl {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    ((StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none
      ((family G (Program.legacy G.prog) none 8).statementCalls true) [] []
      (.declVar .bool) .nil).run (.nil, st)).1.isOk = true ∧
    Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution.declCaptured (fun s => Solidity.Stmt.run s .assumeFalse) .bool none σ =
      .error .exhausted := by
  apply declVar_compose_total (R := []) (M := false) (k := .body)
    G F 8 0 none ((family G (Program.legacy G.prog) none 8).statementCalls true)
    [] [] .nil .nil st .bool (fun s => Solidity.Stmt.run s .assumeFalse) .bool σ
    (ri := .error .exhausted) rfl (fun s i => s.1.isOk = true ∧ i = .error .exhausted)
  constructor <;> intro a b c hs hi
  · cases hs
  · cases hs
  · cases hi; exact ⟨rfl, rfl⟩
  · cases hi
/-- Local success agreement carries an exact result relation through declaration.
Both evaluator results are retained; agreement alone identifies no values or states. -/
example {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    ((StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none
      ((family G (Program.legacy G.prog) none 8).statementCalls true) [] []
      (.declVar .bool) .nil).run (.nil, st)) =
        (.ok (.normal (.cons (.bool false) .nil)), (.nil, st)) ∧
      Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution.declCaptured
        TRun.nil .bool none σ =
        .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩ := by
  apply declVar_compose (R := []) (M := false) (k := .body)
    G F 8 0 none ((family G (Program.legacy G.prog) none 8).statementCalls true)
    [] [] .nil .nil st .bool TRun.nil .bool σ
    (ri := .ok ⟨σ, List.prefix_refl _⟩) rfl
    (fun s i => s = (.ok (.normal (.cons (.bool false) .nil)), (.nil, st)) ∧
      i = .ok ⟨σ.push (t := .val .bool) false, List.prefix_refl _⟩)
  · trivial
  · intro w after e hs _; cases hs
  · intro v after o hs hi; cases hs; cases hi; exact ⟨rfl, rfl⟩

/-- Local failure agreement keeps each evaluator's own halt and Source post-state. -/
example {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    ((StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none
      ((family G (Program.legacy G.prog) none 8).statementCalls true) [] []
      (.declVar (.array .storage .bool none)) .nil).run (.nil, st)) =
        (.error (.source (.stuck "no default value")), (.nil, st)) ∧
      Correctness.Lowering.Total.Pipeline.Simulation.StraightExecution.declCaptured
        (fun s => Solidity.Stmt.run s .assumeFalse) .bool none σ = .error .exhausted := by
  apply declVar_compose (R := []) (M := false) (k := .body)
    G F 8 0 none ((family G (Program.legacy G.prog) none 8).statementCalls true)
    [] [] .nil .nil st (.array .storage .bool none)
    (fun s => Solidity.Stmt.run s .assumeFalse) .bool σ
    (ri := .error .exhausted) rfl
    (fun s i => s = (.error (.source (.stuck "no default value")), (.nil, st)) ∧
      i = .error .exhausted)
  · trivial
  · intro w after e hs hi; cases hs; cases hi; exact ⟨rfl, rfl⟩
  · intro v after o hs _; cases hs

/-- A legacy storage-array declaration has no zero default; the actual halt keeps globals. -/
theorem source_storage_default_fail :
    run G F st 8 (.declVar (.array .storage .bool none)) .nil =
      (.error (.source (.stuck "no default value")), (.nil, st)) := rfl

/-- The actual intrinsic declaration binds an unbound alias without evaluating a RHS. -/
theorem intrinsic_storage_default {C : Contract} {Γ : Ctx} (ρ : RefTy) (σ : State C Γ) :
    TRun.seq TRun.nil (TRun.declStorage ρ none) σ =
      .ok ⟨σ.push (t := .alias ρ) none, List.prefix_refl _⟩ := rfl

/-- The total theorem retains Source failure beside successful alias declaration. -/
theorem mixed_storage_default {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    ((StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none
      ((family G (Program.legacy G.prog) none 8).statementCalls true) [] []
      (.declVar (.array .storage .bool none)) .nil).run (.nil, st)) =
        (.error (.source (.stuck "no default value")), (.nil, st)) ∧
      TRun.seq TRun.nil (TRun.declStorage (.array (.prim .bool)) none) σ =
        .ok ⟨σ.push (t := .alias (.array (.prim .bool))) none, List.prefix_refl _⟩ := by
  apply storageVar_compose_total (R := []) (M := false) (k := .body)
    G F 8 0 none ((family G (Program.legacy G.prog) none 8).statementCalls true)
    [] [] .nil .nil st (.array .storage .bool none) TRun.nil (.array (.prim .bool)) σ
    (ri := .ok ⟨σ, List.prefix_refl _⟩) rfl
    (fun s i => s = (.error (.source (.stuck "no default value")), (.nil, st)) ∧
      i = .ok ⟨σ.push (t := .alias (.array (.prim .bool))) none, List.prefix_refl _⟩)
  constructor <;> intro a b c hs hi
  · cases hi
  · cases hs; cases hi; exact ⟨rfl, rfl⟩
  · cases hs
  · cases hs
/-- A real refusing capture prefix keeps its own halt beside the Source default failure. -/
theorem storage_default_fail_pair {C : Contract} {Γ : Ctx} (σ : State C Γ) :
    ((StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none
      ((family G (Program.legacy G.prog) none 8).statementCalls true) [] []
      (.declVar (.array .storage .bool none)) .nil).run (.nil, st)) =
        (.error (.source (.stuck "no default value")), (.nil, st)) ∧
      TRun.seq (fun s => Solidity.Stmt.run s .assumeFalse)
        (TRun.declStorage (.array (.prim .bool)) none) σ = .error .exhausted :=
  storageVar_fail (R := []) (M := false) (k := .body)
    G F 8 0 none ((family G (Program.legacy G.prog) none 8).statementCalls true)
    [] [] .nil .nil st (.array .storage .bool none)
    (fun s => Solidity.Stmt.run s .assumeFalse) (.array (.prim .bool)) σ
    (ri := .error .exhausted) rfl rfl rfl
end Source

/-- `bool b = true;` succeeds in the actual intrinsic evaluator. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ bool b = true; })).isOk = true := by decide +kernel
/-- A zero divisor makes an initialized declaration fail. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ uint z; uint b = 1 / z; })).isOk = false := by decide +kernel
/-- A tuple declaration succeeds. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ (bool a, bool b) = (true, false); })).isOk = true := by decide +kernel
/-- The tuple's first initializer fails at an absent array element. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ (uint a, uint b) = (values[0], 0); })).isOk = false := by decide +kernel
/-- A local assignment succeeds. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ bool b; b = true; })).isOk = true := by decide +kernel
/-- A storage assignment at an absent array element fails. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ values[0] = 1; })).isOk = false := by decide +kernel
/-- Appending then popping succeeds. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ values.push(); values.pop(); })).isOk = true := by decide +kernel
/-- Popping an empty array fails. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ values.pop(); })).isOk = false := by decide +kernel
/-- Deleting an existing storage word succeeds. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ delete alice.age; })).isOk = true := by decide +kernel
/-- Deleting an absent array element fails. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ delete values[0]; })).isOk = false := by decide +kernel

#print axioms declVar_compose_total
#print axioms declVar_compose
#print axioms declInit_compose_total
#print axioms declInit_compose
#print axioms expr_compose_total
#print axioms expr_compose
#print axioms declTuple_compose_total
#print axioms declTuple_compose
/-- An alias declaration from an existing storage root succeeds. -/
example : (Prog.runT State.exampleStore (sol[StandardExample]{ Person storage p = alice; })).isOk = true := by decide +kernel
#print axioms storageVar_ok
#print axioms storageVar_compose_total
#print axioms storageVar_compose
#print axioms storageInit_compose_total
#print axioms storageInit_compose
#print axioms delete_compose_total
#print axioms delete_compose
end Solidity.Examples.Lowering.Total.Pipeline.Simulation.StraightCompose
