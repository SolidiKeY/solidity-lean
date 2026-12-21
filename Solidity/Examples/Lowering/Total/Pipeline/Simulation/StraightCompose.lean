import Solidity.Source.AssumptionV2.Recursive
import Solidity.Correctness.Lowering.Total.Contract
import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes
import Solidity.Tools.Run

/-! Kernel-checked actual evaluator controls. Fixed Source statements use the
closed recursive family; intrinsic programs use production elaboration and
`Prog.runT` or the intrinsic statement evaluators. Source has no push/pop, so
those intrinsic forms pair with a Source expression statement. -/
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

/-- The `values` storage array of `StandardExample`, empty in `exampleStore`. -/
abbrev vals : SPath StandardExample [] (.array (.prim .uint)) := .loc (.root "values" rfl)
/-- `1 / 0`, whose evaluation halts. -/
abbrev divZero {Γ : Ctx} : Val StandardExample Γ .uint :=
  .binop .div rfl rfl (.simple (.lit 1 rfl)) (.simple (.lit 0 rfl))
/-- The halt of an intrinsic result, decidable where the result is not. -/
def haltOf {α : Type} : TRes α → Option THalt | .error e => some e | .ok _ => none
theorem of_haltOf {α : Type} {x : TRes α} {e : THalt} (h : haltOf x = some e) : x = .error e := by
  cases x <;> cases h; rfl

section Composed
open Solidity.Source Solidity.Source.AssumptionV2
variable {E : Env} (G : Glob E) (F : Fr) (st : St E)
/-- The closed family's statement and expression callbacks at horizon `h`. -/
abbrev ops (h : Nat) := (family G (Program.legacy G.prog) none h).statementCalls true
abbrev ecalls (h : Nat) := (family G (Program.legacy G.prog) none h).expressionCalls F true []

/-- Mixed: the Source statement succeeds, the intrinsic pop of an empty array fails. -/
theorem pop_mixed :
    ((StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none (ops G 8) [] []
      (.expr (.bool true)) .nil).run (.nil, st)).1.isOk = true ∧
    (TRun.pop vals State.exampleStore).isOk = false := by
  apply pop_compose_total (R := []) (M := false) (k := .body) G F 8 0 none (ops G 8) [] []
    .nil .nil st (.bool true) rfl State.exampleStore vals rfl
    (fun s i => s.1.isOk = true ∧ i.isOk = false)
  constructor <;> intro a b c hs hi
  · cases hs
  · cases hs
  · exact ⟨rfl, rfl⟩
  · change TRun.pop vals State.exampleStore = _ at hi
    have h : (TRun.pop vals State.exampleStore).isOk = false := by decide +kernel
    rw [hi] at h; cases h

/-- Both fail, each with its own halt: Source times out, the intrinsic pop reverts. -/
theorem pop_both_fail :
    (StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none (ops G 0) [] []
      (.expr (.bool true)) .nil).run (.nil, st) = (.error (.source .timeout), (.nil, st)) ∧
    TRun.pop vals State.exampleStore = .error .revert :=
  pop_fail (R := []) (M := false) (k := .body) G F 8 0 none (ops G 0) [] []
    .nil .nil st (.bool true) rfl State.exampleStore vals rfl rfl
    (of_haltOf (x := TRun.pop vals State.exampleStore) (by decide +kernel))

/-- Local agreement (both succeed) carries the relation through `values.push();`. -/
theorem push_both :
    ((StatementStep.old (R := []) (M := false) (k := .body) G F 8 0 none (ops G 8) [] []
      (.expr (.bool true)) .nil).run (.nil, st)).1.isOk = true ∧
    (TRun.push vals none State.exampleStore).isOk = true := by
  apply push_compose (R := []) (M := false) (k := .body) G F 8 0 none (ops G 8) [] []
    .nil .nil st (.bool true) rfl State.exampleStore vals none rfl rfl
    (fun s i => s.1.isOk = true ∧ i.isOk = true)
  · exact trivial
  · intro w after e hs _; cases hs
  · intro v after o _ _; exact ⟨rfl, rfl⟩

/-- `b = true` to a value local succeeds on both expression-level evaluators. -/
theorem assign_both :
    ((ExpressionStep.run G F 8 true (ecalls G F 8) [] (.assign (.local .here) (.bool true))).run
      (.cons (.bool false) .nil, st)).1.isOk = true ∧
    (TRun.assignLocal (Γ := [.val .bool]) .here (.simple (.bool true))
      (State.exampleStore.push (t := .val .bool) false)).isOk = true := by
  apply assignLocal_compose_total G F 8 true _ [] (.cons (.bool false) .nil, st)
    (State.exampleStore.push (t := .val .bool) false) (.simple (.bool true)) rfl
    (.local .here) (.bool true) rfl rfl .here (fun s i => s.1.isOk = true ∧ i.isOk = true)
  constructor <;> intro a b c hs hi
  · cases hs
  · cases hs
  · cases hi
  · exact ⟨rfl, rfl⟩

/-- Both fail with their own halts: Source times out, intrinsic `x = 1 / 0` reverts. -/
theorem assign_both_fail :
    (ExpressionStep.run G F 8 true (ecalls G F 0) [] (.assign (.local .here) (.bool true))).run
      (.cons (.bool false) .nil, st) = (.error (.source .timeout), (.cons (.bool false) .nil, st)) ∧
    TRun.assignLocal (Γ := [.val .uint]) .here divZero
      (State.exampleStore.push (t := .val .uint) (PrimTy.dflt .uint)) = .error .revert :=
  assignLocal_fail G F 8 true _ [] (.cons (.bool false) .nil, st)
    (State.exampleStore.push (t := .val .uint) (PrimTy.dflt .uint)) divZero rfl
    (.local .here) (.bool true) rfl rfl .here rfl
    (of_haltOf (x := TRun.assignLocal (Γ := [.val .uint]) .here divZero
      (State.exampleStore.push (t := .val .uint) (PrimTy.dflt .uint))) (by decide +kernel))
end Composed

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
/-! Every new form: its pair, agreement, paired lemmas and compositions (standard axioms only). -/
open Correctness.Lowering.Total.Pipeline.Simulation
#check @StraightCompose.pushFrom #check @StraightCompose.pushOpAssignFrom
#check @StraightCompose.pushIncDecFrom #check @StraightCompose.popFrom
#print axioms StraightCompose.push #check @PushAgree
#print axioms push_fail #print axioms push_ok #print axioms push_compose_total #print axioms push_compose
#print axioms StraightCompose.pushOpAssign #check @PushOpAssignAgree
#print axioms pushOpAssign_fail #print axioms pushOpAssign_ok #print axioms pushOpAssign_compose_total #print axioms pushOpAssign_compose
#print axioms StraightCompose.pushIncDec #check @PushIncDecAgree
#print axioms pushIncDec_fail #print axioms pushIncDec_ok #print axioms pushIncDec_compose_total #print axioms pushIncDec_compose
#print axioms StraightCompose.pop #check @PopAgree
#print axioms pop_fail #print axioms pop_ok #print axioms pop_compose_total #print axioms pop_compose
#print axioms StraightCompose.assignLocalPush #check @AssignLocalPushAgree
#print axioms assignLocalPush_fail #print axioms assignLocalPush_ok #print axioms assignLocalPush_compose_total #print axioms assignLocalPush_compose
#print axioms StraightCompose.rebind #check @RebindAgree
#print axioms rebind_fail #print axioms rebind_ok #print axioms rebind_compose_total #print axioms rebind_compose
#print axioms StraightCompose.declPush #check @DeclPushAgree
#print axioms declPush_fail #print axioms declPush_ok #print axioms declPush_compose_total #print axioms declPush_compose
#print axioms StraightCompose.assignLocal #check @AssignLocalAgree
#print axioms assignLocal_fail #print axioms assignLocal_ok #print axioms assignLocal_compose_total #print axioms assignLocal_compose
#print axioms StraightCompose.assignStorage #check @AssignStorageAgree
#print axioms assignStorage_fail #print axioms assignStorage_ok #print axioms assignStorage_compose_total #print axioms assignStorage_compose
#print axioms StraightCompose.compound #check @CompoundAgree
#print axioms compound_fail #print axioms compound_ok #print axioms compound_compose_total #print axioms compound_compose
end Solidity.Examples.Lowering.Total.Pipeline.Simulation.StraightCompose
