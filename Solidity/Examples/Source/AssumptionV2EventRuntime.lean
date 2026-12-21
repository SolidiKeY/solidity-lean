import Solidity.Source.AssumptionV2.Stability
import Solidity.Source.AssumptionV2.Provenance

namespace Solidity.Examples.Source.AssumptionV2EventRuntime
open Solidity.Source Solidity.Source.AssumptionV2

/-- Solidity `function f() internal {}` reaches the actual empty body through
lookup, modifier dispatch and item evaluation, retaining the initial event log. -/
theorem internal_empty {E} (G : Glob E) (F : Fr) (d : Decl) (state : St E) :
    let body : RBody E := ⟨[], [], false, [], [], .nil, []⟩
    let actual := { G with prog := { G.prog with body := fun _ => some body } }
    ((family actual (Program.legacy actual.prog) none 4).internal F true [] [] d .nil []).run
      (.nil, state) = (.ok .unit, (.nil, state)) := by
  rfl

/-- A missing actual function body is an ordinary stuck result, not a timeout
or an assumption refusal, at the first positive recursive horizon. -/
theorem missing_body {E} (G : Glob E) (F : Fr) (d : Decl) (state : St E) :
    let actual := { G with prog := { G.prog with body := fun _ => none } }
    ((family actual (Program.legacy actual.prog) none 1).internal F true [] [] d .nil []).run
      (.nil, state) = (.error (.source (.stuck "function without a body")), (.nil, state)) := by
  rfl

/-- The actual instance entry restores its saved heap after a dispatch timeout,
while preserving the whole existing event trace and all other state fields. -/
theorem entry_timeout {E} (G : Glob E) (state : St E)
    (a sender : Solidity.Roadmap.Address) (value : Solidity.Roadmap.Word)
    (input : Solidity.Roadmap.Bytes) (saved : Nat × Nat × Heap E.layout) :
    ((family G (Program.legacy G.prog) none 1).entry [] [] a sender value input
      false "C" 1 saved).run (.nil, state) =
      (.error (.source .timeout), (.nil, { state with heap := saved.2.2 })) := by
  rfl

/-- An external call to an empty account emits its call before the recursive
environment times out. Increasing fuel reaches the actual environment answer. -/
theorem external_prefix {E} (G : Glob E) (F : Fr) (a : Solidity.Roadmap.Address)
    (input output : Solidity.Roadmap.Bytes) :
    let actual := { G with callee := fun _ => .answer (.success output) }
    let frame := { F with depth := 0, static := false }
    let initial := St.init E
    let call := Solidity.Roadmap.Event.call a 0 input false
    let answer := Solidity.Roadmap.Event.answer (.success output) none
    ((family actual (Program.legacy actual.prog) none 1).address frame [] [] a 0 input false).run
      (.nil, initial) = (.error (.source .timeout), (.nil, { initial with events := [call] })) ∧
    ((family actual (Program.legacy actual.prog) none 2).address frame [] [] a 0 input false).run
      (.nil, initial) = (.ok (.success output), (.nil, { initial with events := [call, answer] })) := by
  exact ⟨rfl, rfl⟩

private def noCuts : Solidity.Roadmap.Evm.FailurePoints where
  tx _ := .runs 257 none
  frame _ := none

private def refuseBodies {E} (original : Solidity.Source.Program E) : Program original where
  body _ b _ := ⟨.assume ⟨"runtime-false", .bool false⟩ (.legacy b.items), rfl⟩
  ctor _ b _ := Body.legacy b

/-- An annotated false guard in a real empty function refuses through recursive
library/internal/modifier dispatch. Its receipt retains the entered frame and
cleared heap; refusal does not execute ordinary heap or resource cleanup. -/
theorem library_refusal {E} (G : Glob E) (F : Fr) (d : Decl)
    (heap : Heap E.layout) (events : List Solidity.Roadmap.Event) :
    let body : RBody E := ⟨[], [], false, [], [], .nil, []⟩
    let actual := { G with prog := { G.prog with body := fun _ => some body } }
    let caller := { F with depth := 0 }
    let callee := { caller with checked := true, depth := 1, cd := G.selector (sigOf E.layout d.name []) ++ [] }
    let before := { St.init E with heap := heap, events := events }
    let entered := { before with heap := Heap.empty, resource := FailureExecution.Cursor.empty.enterFrame noCuts }
    let point : Point E [] := ⟨.items (R := []) (M := false) (k := .body)
      ⟨"runtime-false", .bool false⟩ (.legacy .nil), [0, 0, 0],
      [actual.dispatchFn F.contract d], actual, callee, 0, none, some noCuts, true⟩
    ((family actual (refuseBodies actual.prog) (some noCuts) 5).library
      caller [] [] d .nil []).run (.nil, before) =
      (.error (.refused ⟨[], point, (.nil, entered), (.nil, entered)⟩), (.nil, entered)) := by
  rfl

private def cutAtEntry : Solidity.Roadmap.Evm.FailurePoints where
  tx _ := .runs 257 none
  frame _ := some 0

/-- A real runtime resource cut at frame entry returns an ordinary revert,
leaves the frame and restores the heap without invoking the zero-fuel dispatch. -/
theorem entry_resource_cut {E} (G : Glob E) (a sender : Solidity.Roadmap.Address)
    (input : Solidity.Roadmap.Bytes) :
    let before := St.init E
    let after := { before with resource :=
      (FailureExecution.Cursor.empty.enterFrame cutAtEntry).leaveFrame }
    ((family G (Program.legacy G.prog) (some cutAtEntry) 1).entry [] []
      a sender 0 input false "C" 1 (0, 0, Heap.empty)).run (.nil, before) =
      (.ok (.revert []), (.nil, after)) := by
  rfl

end Solidity.Examples.Source.AssumptionV2EventRuntime

/-- info: 'Solidity.Source.AssumptionV2.RuntimeEvent.internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.RuntimeEvent.internal

/-- info: 'Solidity.Source.AssumptionV2.RuntimeEvent.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.RuntimeEvent.entry

/-- info: 'Solidity.Source.AssumptionV2.RuntimeEvent.environment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.RuntimeEvent.environment

/-- info: 'Solidity.Source.AssumptionV2.RuntimeEvent.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.RuntimeEvent.address

/-- info: 'Solidity.Source.AssumptionV2.RuntimeEvent.library' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.RuntimeEvent.library

/-- info: 'Solidity.Source.AssumptionV2.RuntimeEvent.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Source.AssumptionV2.RuntimeEvent.dispatch
