import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt

/-! Controls for recursive refusal receipts: a refusal after loop-state
mutation, a refusal inside an entered callee, a smaller horizon that times out
first, an ordinary failure, and the canonical guard prefix. Every control is
generic in the Source environment, global context, frame and state. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveReceipt

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt
open Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

variable {E : Source.Env}

/-! ### Refusal after loop-state mutation -/

def loopSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [.bool], [.bool], (FamilyExamples.loopItems E).erase⟩

/-- The loop condition starts true; only the body's assignment falsifies it. -/
def loopInput (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    SourceExecution (loopSource E) :=
  ⟨G, F, 0, none, (.cons (.bool true) .nil, state), none, true⟩

def loopDecoration (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.Decoration (loopSource E) (loopInput G F state) :=
  ⟨FamilyExamples.loopItems E, rfl, .legacy G.prog, none, rfl⟩

/-- The receipt of the assumption inside the loop body, at the mutated state. -/
def loopReceipt (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Source.AssumptionV2.Refusal E :=
  ⟨[.bool], ⟨.items (FamilyExamples.loopGuard E)
      (.nil : Items E [] false ⟨true, false⟩ [.bool] [.bool]),
    [0, 1, 0, 1], [], G, F, 0, none, none, true⟩,
    (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩

/-- The observation at horizon 7 is the refusal with the body's receipt. -/
theorem loop_observed (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.execute (loopDecoration G F state) 7 =
      (.error (.refused (loopReceipt G F state)), (.nil, state)) := rfl

/-- Read with `loop_observed`: the receipt records the state after the loop
body's mutation, not the state the observation started from. -/
theorem loop_mutated (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    (loopInput G F state).initial.1 = .cons (.bool true) .nil ∧
      (loopReceipt G F state).before.1 = .cons (.bool false) .nil := ⟨rfl, rfl⟩

/-- The receipt is the one of a reached creation site whose fuel and distance
from the root add up to the observed horizon, with the receipt's own point and
mutated state as the site's creation data. -/
theorem loop_receipt (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    ∃ count terminal fuel,
      RefusalPath G (Program.legacy G.prog) none (AggregateEdge G (Program.legacy G.prog) none)
        (loopReceipt G F state) count
        (LoopExhaustionReference.Recursive.root (loopDecoration G F state) 7) terminal ∧
      Leaf G (Program.legacy G.prog) none terminal (loopReceipt G F state) ∧
      terminal.fuel = fuel + 1 ∧ count + (fuel + 1) = 7 ∧
      creation G none terminal = some ⟨[.bool], (loopReceipt G F state).point,
        (.cons (.bool false) .nil, state)⟩ := by
  obtain ⟨count, terminal, fuel, path, leaf, positive, total, created, _⟩ :=
    execute_refusal_receipt (loopDecoration G F state) 7 (loopReceipt G F state)
      (congrArg Prod.fst (loop_observed G F state))
  exact ⟨count, terminal, fuel, path, leaf, positive, total, created⟩

/-- The loop statement of the control, as its own typed statement. -/
def loopStatement (E : Source.Env) : Source.AssumptionV2.Stmt E [] false .body [.bool] [.bool] :=
  .whileLoop (.local .here) (.block (.stmt
    (.legacy (.expr (.assign (.local .here) (.bool false))))
    (.assume (FamilyExamples.loopGuard E) .nil)))

/-- The visited loop iteration: one horizon unit below the observed root, in
the unmutated state. -/
def loopSite (F : Source.Fr) (state : Source.St E) : Config E :=
  Config.of 6 (.statement F true [0] [] 0 none (loopStatement E) (.cons (.bool true) .nil))
    (.nil, state)

theorem loopSite_origin (F : Source.Fr) (state : Source.St E) :
    origin (loopSite F state) = .loopIteration := rfl

/-- The loop iteration returns the identical receipt at its predecessor fuel. -/
theorem loopSite_refused (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    (loopSite F state).Refused G (Program.legacy G.prog) none (loopReceipt G F state) := rfl

/-- The iteration is not the creating site: it hands the receipt to an actual
loop child at fuel 5, from which the creation leaf is reached. -/
theorem loop_iteration_child (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    ∃ child rest terminal,
      (LoopEdge G (Program.legacy G.prog) none (loopSite F state) child ∨
        StatementEdge G (Program.legacy G.prog) none (loopSite F state) child) ∧
      child.fuel = 5 ∧
      child.Refused G (Program.legacy G.prog) none (loopReceipt G F state) ∧
      RefusalPath G (Program.legacy G.prog) none (AggregateEdge G (Program.legacy G.prog) none)
        (loopReceipt G F state) rest child terminal ∧
      Leaf G (Program.legacy G.prog) none terminal (loopReceipt G F state) := by
  obtain ⟨count, terminal, path, leaf, _, _⟩ :=
    refusal_receipt (loopSite F state) (loopReceipt G F state) (loopSite_refused G F state)
  obtain ⟨child, rest, _, edge, fuel, refused, later⟩ :=
    loop_site path leaf (loopSite_origin F state)
  refine ⟨child, rest, terminal, edge, ?_, refused, later, leaf⟩
  have known : (loopSite F state).fuel = 6 := rfl
  omega

/-! ### A smaller horizon times out first -/

/-- One unit below the refusing horizon the observation is a finite timeout. -/
theorem loop_timeout (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.TimedOut (loopDecoration G F state) 6 := rfl

/-- Horizon 7 is the first refusing one: every smaller horizon times out, and
no smaller horizon reports the refusal or anything else. -/
theorem loop_first (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) (k : Nat)
    (small : k < 7) : LoopExhaustionReference.Recursive.TimedOut (loopDecoration G F state) k := by
  obtain ⟨first, _, _, _, earlier, later⟩ :=
    execute_refusal_first (loopDecoration G F state) 7 (loopReceipt G F state)
      (congrArg Prod.fst (loop_observed G F state))
  have exact : first = 7 := by
    rcases Nat.lt_or_ge first 7 with below | above
    · have same := later 6 (by omega)
      have timeout := loop_timeout G F state
      unfold LoopExhaustionReference.Recursive.TimedOut at timeout
      rw [same, loop_observed] at timeout
      cases timeout
    · omega
  subst exact
  exact earlier k small

/-- From horizon 7 on the observation is the same refusal, never a timeout. -/
theorem loop_persistent (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) (m : Nat)
    (large : 7 ≤ m) :
    LoopExhaustionReference.Recursive.execute (loopDecoration G F state) m =
        (.error (.refused (loopReceipt G F state)), (.nil, state)) ∧
      ¬ LoopExhaustionReference.Recursive.TimedOut (loopDecoration G F state) m := by
  obtain ⟨same, _, live⟩ := execute_refusal_observed (loopDecoration G F state) large
    (loopReceipt G F state) (congrArg Prod.fst (loop_observed G F state))
  exact ⟨same.trans (loop_observed G F state), live⟩

/-! ### Refusal inside an entered callee -/

def calleeCall (E : Source.Env) : Source.RExpr E [] (.ret []) :=
  .call FamilyExamples.calleeDecl (by rfl) .nil

/-- Legacy caller code: one expression statement calling the callee. -/
def calleeSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [], [], .stmt (.expr (calleeCall E)) .nil⟩

def calleeInput (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    SourceExecution (calleeSource E) :=
  ⟨FamilyExamples.calleeGlob G, F, 0, none, (.nil, state), none, true⟩

/-- Only the looked-up callee body carries an assumption; the caller is legacy. -/
def calleeDecoration (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.Decoration (calleeSource E) (calleeInput G F state) :=
  ⟨.legacy (calleeSource E).items, rfl, FamilyExamples.calleeProgram G, none, rfl⟩

/-- The receipt of the callee's assumption: the checked callee frame and the
callback chain holding the entered declaration. -/
def calleeReceipt (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    Source.AssumptionV2.Refusal E :=
  ⟨[], ⟨.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] []),
    [0, 0, 1, 0, 0], [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G,
    { F with checked := true }, 0, none, none, true⟩, (.nil, state), (.nil, state)⟩

/-- The caller's observation is the refusal raised inside the entered callee. -/
theorem callee_observed (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.execute (calleeDecoration G F state) 7 =
      (.error (.refused (calleeReceipt G F state)), (.nil, state)) := rfl

/-- One unit below, the observation is a finite timeout, not the refusal. -/
theorem callee_timeout (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.TimedOut (calleeDecoration G F state) 6 := rfl

/-- The root has an empty callback chain; the receipt's chain is the entered
declaration, in the callee's own checked frame. -/
theorem callee_chain (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    calls (LoopExhaustionReference.Recursive.root (calleeDecoration G F state) 7) = [] ∧
      (calleeReceipt G F state).point.calls = [FamilyExamples.calleeDecl] ∧
      (calleeReceipt G F state).point.frame = { F with checked := true } := ⟨rfl, rfl, rfl⟩

/-- The receipt is created by a site whose own callback chain is the entered
declaration; its fuel and distance from the root add up to the horizon. -/
theorem callee_receipt (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    ∃ count terminal fuel,
      RefusalPath (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
        (AggregateEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none)
        (calleeReceipt G F state) count
        (LoopExhaustionReference.Recursive.root (calleeDecoration G F state) 7) terminal ∧
      Leaf (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none terminal
        (calleeReceipt G F state) ∧
      terminal.fuel = fuel + 1 ∧ count + (fuel + 1) = 7 ∧
      calls terminal = [FamilyExamples.calleeDecl] := by
  obtain ⟨count, terminal, fuel, path, leaf, positive, total, _, chain, _⟩ :=
    execute_refusal_receipt (calleeDecoration G F state) 7 (calleeReceipt G F state)
      (congrArg Prod.fst (callee_observed G F state))
  exact ⟨count, terminal, fuel, path, leaf, positive, total, chain⟩

/-- The entered internal call, three horizon units below the observed root. -/
def calleeSite (F : Source.Fr) (state : Source.St E) : Config E :=
  Config.of 4 (.internal F true [0, 0, 1] [] FamilyExamples.calleeDecl
    (.nil : Source.Vals E.layout []) []) (.nil, state)

theorem calleeSite_origin (F : Source.Fr) (state : Source.St E) :
    origin (calleeSite F state) = .enteredCall := rfl

/-- The entered call returns the identical receipt at its predecessor fuel. -/
theorem calleeSite_refused (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    (calleeSite F state).Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G)
      none (calleeReceipt G F state) := rfl

/-- The call enters its body through the actual internal edge. Its child is a
modifier configuration at fuel 3 with a one-declaration callback chain; that
configuration hands the same receipt to its own child at fuel 2. -/
theorem callee_entered (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    ∃ entered body,
      InternalEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
        (calleeSite F state) entered ∧
      origin entered = .modifier ∧ entered.fuel = 3 ∧
      (∃ declaration, calls entered = [declaration]) ∧
      entered.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
        (calleeReceipt G F state) ∧
      ModifierEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
        entered body ∧
      body.fuel = 2 ∧
      body.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
        (calleeReceipt G F state) := by
  obtain ⟨count, terminal, path, leaf, _, _⟩ :=
    refusal_receipt (calleeSite F state) (calleeReceipt G F state) (calleeSite_refused G F state)
  obtain ⟨entered, rest, _, edge, _, refused, later⟩ :=
    descend path leaf ⟨by rw [calleeSite_origin]; decide, by rw [calleeSite_origin]; decide⟩
  have internal := internal_edge (parent := calleeSite F state) rfl edge
  obtain ⟨kind, fuel, declaration, chain⟩ := internal_child internal
  obtain ⟨body, _, _, modifier, bodyFuel, bodyRefused, _⟩ := modifier_site later leaf kind
  have known : (calleeSite F state).fuel = 4 := rfl
  refine ⟨entered, body, internal, kind, by omega, ⟨declaration, ?_⟩, refused, modifier,
    by omega, bodyRefused⟩
  rw [chain]
  rfl

/-! ### An ordinary failure is not a refusal -/

def panicSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [], [],
    .stmt (.expr (.builtin .assert (.cons (.bool false) .nil) rfl)) .nil⟩

def panicInput (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    SourceExecution (panicSource E) :=
  ⟨G, F, 0, none, (.nil, state), none, true⟩

def panicDecoration (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.Decoration (panicSource E) (panicInput G F state) :=
  LoopExhaustionReference.Recursive.Decoration.legacy (panicSource E) (panicInput G F state)

/-- A failed `assert` is observed as its ordinary panic revert. -/
theorem panic_observed (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    LoopExhaustionReference.Recursive.execute (panicDecoration G F state) 12 =
      (.error (.source (.revert (Source.panicData .assert))), (.nil, state)) := rfl

/-- The ordinary failure is kept at every larger horizon. It is never a
refusal, so no receipt and no creation leaf exist for it. -/
theorem panic_no_receipt (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) (m : Nat)
    (large : 12 ≤ m) :
    LoopExhaustionReference.Recursive.execute (panicDecoration G F state) m =
        (.error (.source (.revert (Source.panicData .assert))), (.nil, state)) ∧
      ¬ ∃ receipt count terminal,
        RefusalPath G (Program.legacy G.prog) none (AggregateEdge G (Program.legacy G.prog) none)
          receipt count
          (LoopExhaustionReference.Recursive.root (panicDecoration G F state) m) terminal ∧
        Leaf G (Program.legacy G.prog) none terminal receipt := by
  obtain ⟨same, live⟩ := execute_failure_observed (panicDecoration G F state) large
    (.revert (Source.panicData .assert)) (by intro impossible; cases impossible)
    (congrArg Prod.fst (panic_observed G F state))
  exact ⟨same.trans (panic_observed G F state),
    fun found => live ((exhausted_iff_receipt (panicDecoration G F state) m).mpr found)⟩

/-! ### The canonical guard prefix -/

def prefixSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [.bool], [.bool], .nil⟩

/-- The first guard sets the local and is accepted; the second clears it and
is refused after that mutation. -/
def prefixGuards (E : Source.Env) : List (String × Source.RExpr E [.bool] .bool) :=
  [("set", .assign (.local .here) (.bool true)), ("clear", .assign (.local .here) (.bool false))]

def prefixEnv (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    AnnotationInputProposal.Env (prefixInput (prefixSource E) (prefixGuards E)) :=
  ⟨G, F, 0, none, (.cons (.bool false) .nil, state), none, true⟩

/-- The segment observation's refusal has a linked recursive refusal with the
same outer state. The link relates the two receipts; their origin paths follow
the two path conventions, the stored guard fuel is fixed by the horizon, and
the recursive receipt is the one of a reached creation leaf. -/
theorem prefix_linked (G : Source.Glob E) (F : Source.Fr) (state : Source.St E) :
    ∃ segment recursive after count terminal,
      AnnotationInputProposal.execute (prefixInput (prefixSource E) (prefixGuards E))
        (prefixEnv G F state) 8 = (.error (.refused segment), after) ∧
      LoopExhaustionReference.Recursive.execute
        (prefixDecoration (prefixSource E) (prefixGuards E) (prefixEnv G F state) none rfl) 8 =
        (.error (.refused recursive), after) ∧
      PrefixReceiptLink G F 0 none none true (.nil : Source.RItems E [] false .body [.bool] [.bool])
        [] 8 (prefixGuards E) (.cons (.bool false) .nil) state [] [] segment recursive ∧
      RefusalPath G (Program.legacy G.prog) none (AggregateEdge G (Program.legacy G.prog) none)
        recursive count
        (LoopExhaustionReference.Recursive.root
          (prefixDecoration (prefixSource E) (prefixGuards E) (prefixEnv G F state) none rfl) 8)
        terminal ∧
      Leaf G (Program.legacy G.prog) none terminal recursive ∧
      segment.origin.path = [0] ∧ recursive.point.path = [1] ∧
      segment.horizon + 2 = 8 := by
  obtain ⟨segment, after, refused⟩ : ∃ segment after,
      AnnotationInputProposal.execute (prefixInput (prefixSource E) (prefixGuards E))
        (prefixEnv G F state) 8 = (.error (.refused segment), after) := ⟨_, _, rfl⟩
  obtain ⟨_, _, recursive, count, terminal, execution, linked, path, leaf, _⟩ :=
    prefix_execute_refusal_receipt (prefixSource E) (prefixGuards E) (prefixEnv G F state)
      none rfl 8 segment after refused
  obtain ⟨depth, fuel, segmentPath, recursivePath, _⟩ := linked.exact
  have one : depth = 1 := by
    cases linked with
    | here _ _ _ _ _ _ _ _ evaluated => cases evaluated
    | next _ tail =>
      cases tail with
      | here =>
        have length := congrArg List.length segmentPath
        simp at length
        omega
      | next evaluated _ => cases evaluated
  subst one
  exact ⟨segment, recursive, after, count, terminal, refused, execution, linked, path, leaf,
    by simpa using segmentPath, by simpa using recursivePath, by omega⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveReceipt
