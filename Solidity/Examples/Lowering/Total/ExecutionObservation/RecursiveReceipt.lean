import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! Controls for recursive refusal receipts: a refusal after loop-state mutation, a refusal
inside an entered callee, a smaller horizon that times out first, an ordinary failure and the
canonical guard prefix. Each is generic in the Source environment, context, frame and state. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveReceipt

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceipt
open Solidity.Correctness.Lowering.Total.LoopExhaustionReference.Recursive
open Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

variable {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (state : Source.St E)

def loopSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [.bool], [.bool], (FamilyExamples.loopItems E).erase⟩

def loopInput : SourceExecution (loopSource E) := ⟨G, F, 0, none, (.cons (.bool true) .nil, state), none, true⟩

def loopDecoration : Decoration (loopSource E) (loopInput G F state) :=
  ⟨FamilyExamples.loopItems E, rfl, .legacy G.prog, none, rfl⟩

/-- The receipt of the assumption inside the loop body, at the mutated local state. -/
def loopReceipt : Source.AssumptionV2.Refusal E :=
  ⟨[.bool], ⟨.items (FamilyExamples.loopGuard E) (.nil : Items E [] false ⟨true, false⟩ [.bool] [.bool]),
    [0, 1, 0, 1], [], G, F, 0, none, none, true⟩,
    (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩

/-- Horizon 7 observes the refusal with the body's receipt; horizon 6 is a finite timeout. -/
theorem loop_observed : execute (loopDecoration G F state) 7 =
    (.error (.refused (loopReceipt G F state)), (.nil, state)) ∧ TimedOut (loopDecoration G F state) 6 :=
  ⟨rfl, rfl⟩

/-- The creating site's data is the receipt's point with the state mutated by the loop body. -/
theorem loop_receipt : ∃ count terminal,
    RefusalPath G (Program.legacy G.prog) none (AggregateEdge G (Program.legacy G.prog) none)
      (loopReceipt G F state) count (root (loopDecoration G F state) 7) terminal ∧
    count + terminal.fuel = 7 ∧ creation G none terminal =
      some ⟨[.bool], (loopReceipt G F state).point, (.cons (.bool false) .nil, state)⟩ := by
  obtain ⟨count, terminal, path, leaf, _, total⟩ := execute_refusal_receipt (loopDecoration G F state) 7
    (loopReceipt G F state) (congrArg Prod.fst (loop_observed G F state).1)
  obtain ⟨_, _, created, _⟩ := leaf_exact leaf
  exact ⟨count, terminal, path, total, created⟩

def loopSite : Config E :=
  Config.of 6 (.statement (R := []) (M := false) (k := .body) F true [0] [] 0 none (.whileLoop (.local .here) (.block (.stmt
    (.legacy (.expr (.assign (.local .here) (.bool false)))) (.assume (FamilyExamples.loopGuard E) .nil))))
    (.cons (.bool true) .nil)) (.nil, state)

/-- The iteration returns the identical receipt at its predecessor fuel and is not the creating
site: it hands the receipt through a loop edge to a child at fuel 5. -/
theorem loop_iteration : origin (loopSite F state) = .loopIteration ∧
    (loopSite F state).Refused G (Program.legacy G.prog) none (loopReceipt G F state) ∧
    ∃ child, (LoopEdge G (Program.legacy G.prog) none (loopSite F state) child ∨
        StatementEdge G (Program.legacy G.prog) none (loopSite F state) child) ∧
      child.fuel + 1 = 6 ∧ child.Refused G (Program.legacy G.prog) none (loopReceipt G F state) := by
  obtain ⟨_, _, path, leaf, _⟩ := refusal_receipt (G := G) (program := Program.legacy G.prog)
    (plan := none) (loopSite F state) (loopReceipt G F state) rfl
  obtain ⟨child, _, _, edge, fuel, refused, _⟩ := descend path leaf ⟨fun h => (by cases h), fun h => (by cases h)⟩
  exact ⟨rfl, rfl, child, (recursive_edge edge).1 rfl, fuel, refused⟩

/-- Horizon 7 is the first refusing one: smaller ones time out, larger ones keep the refusal. -/
theorem loop_first : (∀ k, k < 7 → TimedOut (loopDecoration G F state) k) ∧
    ∀ m, 7 ≤ m → execute (loopDecoration G F state) m =
      (.error (.refused (loopReceipt G F state)), (.nil, state)) := by
  obtain ⟨first, _, _, earlier, later⟩ := execute_refusal_first (loopDecoration G F state) 7
    (loopReceipt G F state) (congrArg Prod.fst (loop_observed G F state).1)
  have exact : first = 7 := by
    rcases Nat.lt_or_ge first 7 with below | above
    · have timeout := (loop_observed G F state).2
      unfold TimedOut at timeout
      rw [later 6 (by omega), (loop_observed G F state).1] at timeout
      cases timeout
    · omega
  subst exact
  exact ⟨earlier, fun m large => (later m large).trans (loop_observed G F state).1⟩

def calleeSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [], [], .stmt (.expr (.call FamilyExamples.calleeDecl (by rfl) .nil)) .nil⟩

def calleeInput : SourceExecution (calleeSource E) :=
  ⟨FamilyExamples.calleeGlob G, F, 0, none, (.nil, state), none, true⟩

/-- Only the looked-up callee body carries an assumption; the caller is legacy. -/
def calleeDecoration : Decoration (calleeSource E) (calleeInput G F state) :=
  ⟨.legacy (calleeSource E).items, rfl, FamilyExamples.calleeProgram G, none, rfl⟩

/-- The callee's receipt: its checked frame and the callback chain with the entered declaration. -/
def calleeReceipt : Source.AssumptionV2.Refusal E :=
  ⟨[], ⟨.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] []), [0, 0, 1, 0, 0],
    [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G, { F with checked := true }, 0, none, none,
    true⟩, (.nil, state), (.nil, state)⟩

/-- The caller's observation is the refusal raised inside the entered callee; one unit below it
is a finite timeout. The root's callback chain is empty, the creating site's is the receipt's. -/
theorem callee_observed : execute (calleeDecoration G F state) 7 =
      (.error (.refused (calleeReceipt G F state)), (.nil, state)) ∧
    TimedOut (calleeDecoration G F state) 6 ∧ calls (root (calleeDecoration G F state) 7) = [] ∧
    ∃ count terminal, RefusalPath (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
        (AggregateEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none)
        (calleeReceipt G F state) count (root (calleeDecoration G F state) 7) terminal ∧
      count + terminal.fuel = 7 ∧ calls terminal = [FamilyExamples.calleeDecl] := by
  obtain ⟨count, terminal, path, leaf, _, total⟩ := execute_refusal_receipt (calleeDecoration G F state) 7
    (calleeReceipt G F state) rfl
  obtain ⟨_, _, _, _, chain, _⟩ := leaf_exact leaf
  exact ⟨rfl, rfl, rfl, count, terminal, path, total, chain⟩

def calleeSite : Config E :=
  Config.of 4 (.internal F true [0, 0, 1] [] FamilyExamples.calleeDecl (.nil : Source.Vals E.layout []) [])
    (.nil, state)

/-- The entered call returns the identical receipt and hands it to its child at fuel 3. -/
theorem callee_entered : origin (calleeSite F state) = .enteredCall ∧
    (calleeSite F state).Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none
      (calleeReceipt G F state) ∧
    ∃ child : Config E, child.fuel + 1 = 4 ∧ child.Refused (FamilyExamples.calleeGlob G)
      (FamilyExamples.calleeProgram G) none (calleeReceipt G F state) := by
  obtain ⟨_, _, path, leaf, _⟩ := refusal_receipt (G := FamilyExamples.calleeGlob G)
    (program := FamilyExamples.calleeProgram G) (plan := none) (calleeSite F state)
    (calleeReceipt G F state) rfl
  obtain ⟨child, _, _, edge, fuel, refused, _⟩ := descend path leaf ⟨fun h => (by cases h), fun h => (by cases h)⟩
  exact ⟨rfl, rfl, child, fuel, refused⟩

def panicSource (E : Source.Env) : SourceProgram :=
  ⟨E, [], false, .body, [], [], .stmt (.expr (.builtin .assert (.cons (.bool false) .nil) rfl)) .nil⟩

def panicInput : SourceExecution (panicSource E) := ⟨G, F, 0, none, (.nil, state), none, true⟩

/-- A failed `assert` is observed as its ordinary panic revert, with no receipt. -/
theorem panic_observed : execute (Decoration.legacy (panicSource E) (panicInput G F state)) 12 =
      (.error (.source (.revert (Source.panicData .assert))), (.nil, state)) ∧
    ¬ Exhausted (Decoration.legacy (panicSource E) (panicInput G F state)) 12 :=
  ⟨rfl, source_failure_not_exhausted _ 12 _ rfl⟩

/-- The first guard sets the local and is accepted; the second clears it and is refused. -/
def prefixGuards (E : Source.Env) : List (String × Source.RExpr E [.bool] .bool) :=
  [("set", .assign (.local .here) (.bool true)), ("clear", .assign (.local .here) (.bool false))]

def prefixSrc (E : Source.Env) : SourceProgram := ⟨E, [], false, .body, [.bool], [.bool], .nil⟩

abbrev prefixIn (E : Source.Env) : AnnotationInputProposal.Input := prefixInput (prefixSrc E) (prefixGuards E)

def prefixEnv : AnnotationInputProposal.Env (prefixIn E) :=
  ⟨G, F, 0, none, (.cons (.bool false) .nil, state), none, true⟩

/-- The segment observation's refusal has its segment trace, and through it a linked recursive
refusal with the same outer state whose receipt is the one of a reached creation leaf. -/
theorem prefix_linked : ∃ segment recursive after count terminal,
    AnnotationInputProposal.execute (prefixIn E) (prefixEnv G F state) 8 = (.error (.refused segment), after) ∧
    execute (prefixDecoration (prefixSrc E) (prefixGuards E) (prefixEnv G F state) none rfl) 8 =
      (.error (.refused recursive), after) ∧
    PrefixReceiptLink G F 0 none none true (.nil : Source.RItems E [] false .body [.bool] [.bool]) [] 8
      (prefixGuards E) (.cons (.bool false) .nil) state [] [] segment recursive ∧
    Leaf G (Program.legacy G.prog) none terminal recursive ∧ count + terminal.fuel = 8 ∧
    segment.origin.path = [0] := by
  obtain ⟨segment, after, refused⟩ : ∃ segment after, AnnotationInputProposal.execute (prefixIn E)
      (prefixEnv G F state) 8 = (.error (.refused segment), after) := ⟨_, _, rfl⟩
  obtain ⟨_, _, recursive, count, terminal, execution, linked, _, leaf, total⟩ :=
    prefix_refusal_receipt (prefixSrc E) (prefixGuards E) (prefixEnv G F state) none rfl 8 segment after
      ((AnnotationInputProposal.execute_refusal_iff_segmentTrace (prefixIn E) _ 8 segment after).mp refused)
  exact ⟨segment, recursive, after, count, terminal, refused, execution, linked, leaf, total,
    by cases refused; rfl⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveReceipt
