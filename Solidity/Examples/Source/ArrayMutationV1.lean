import Solidity.Source.ArrayMutation.V1

namespace Solidity.Examples.Source.ArrayMutationV1
open Solidity.Source Solidity.Source.EM
open Solidity.Source.ArrayMutation.V1

/-- `contract C { uint256[] a; }` supplies actual typed Source storage paths. -/
def unit : Syn .unit := .unit (.cons (.contract false "C" .none .nil
  (.cons (.stateVar (.array (.elem (.int false 256 (by decide))) .none)
    none none none false "a" .none) .nil)) .nil)
def E : Env := unit.env
def path : SPath := ⟨⟨some "C", "a"⟩, []⟩
def frame : Fr := {this := ⟨0, by decide⟩, sender := ⟨1, by decide⟩, value := ⟨0, by decide⟩, static := false, contract := "C"}
def initial : Locals E.layout [] × St E := (.nil,
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩, Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩)
def receiver : EM E [] (Val E.layout (.array .storage (.int IntTy.u256) none)) :=
  pure (.storRef rfl path)

/-- `a.pop()` on empty storage reports precisely panic 0x31 and preserves all state. -/
theorem empty_pop : (pop frame 4 receiver).run initial =
    (.error (.revert (panicData .popEmpty)), initial) := rfl

/-- `a=[7,9]; a.pop()`: length 1, retained first value 7, removed cell defaults 0. -/
def removed : EM E [] (Nat × Int × Int) := do
  writeLen frame path 2
  writeAt frame (path.go (.index 0)) (intWrap IntTy.u256 7)
  writeAt frame (path.go (.index 1)) (intWrap IntTy.u256 9)
  pop frame 4 receiver
  let .int x _ ← readAt frame (path.go (.index 0)) (.int IntTy.u256)
  let .int y _ ← readAt frame (path.go (.index 1)) (.int IntTy.u256)
  pure (← readLen frame path, x, y)

theorem removed_values : (removed.run initial).1 = .ok (1, 7, 0) := rfl

/-- A receiver write preceding a revert is retained, not rolled back by pop. -/
def operandError : EM E [] (Val E.layout (.array .storage (.int IntTy.u256) none)) := do
  writeLen frame path 3
  halt (.revert [42])

theorem operand_error_state :
    (pop frame 4 operandError).run initial =
      (.error (.revert [42]), ((writeLen frame path 3 : EM E [] Unit).run initial).2) := rfl

/-- Cleanup exhaustion happens before the final length write. -/
theorem cleanup_timeout :
    ((do writeLen frame path 2; pop frame 1 receiver : EM E [] Unit).run initial) =
      (.error .timeout, ((writeLen frame path 2 : EM E [] Unit).run initial).2) := rfl

/-- A static-frame pop cannot delete or shorten a nonempty array. -/
theorem static_pop :
    ((do writeLen frame path 2; pop {frame with static := true} 4 receiver : EM E [] Unit).run initial) =
      (.error (.revert []), ((writeLen frame path 2 : EM E [] Unit).run initial).2) := rfl

/-- Actual `RExpr.local` receiver, through the versioned representation. -/
theorem expression_empty (G : Glob E) :
    (Pop.eval G frame 4 ⟨.int IntTy.u256, .local .here⟩).run
      (.cons (.storRef (τ := .array .storage (.int IntTy.u256) none) rfl path) .nil, initial.2) =
    (.error (.revert (panicData .popEmpty)),
      (.cons (.storRef (τ := .array .storage (.int IntTy.u256) none) rfl path) .nil, initial.2)) := rfl

/-- `uint256[][] a`: deletion can clear a prefix before exhausting fuel. -/
def nestedUnit : Syn .unit := .unit (.cons (.contract false "C" .none .nil
  (.cons (.stateVar (.array (.array (.elem (.int false 256 (by decide))) .none) .none)
    none none none false "a" .none) .nil)) .nil)
def nestedE : Env := nestedUnit.env
def nestedInitial : Locals nestedE.layout [] × St nestedE := (.nil,
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩, Heap.empty, [], [], ⟨[], .nil⟩, FailureExecution.Cursor.empty⟩)
def nestedFailure : EM nestedE [] (Except Halt Unit × Nat × Nat × Int × Int) := do
  let inner := path.go (.index 0)
  writeLen frame path 1
  writeLen frame inner 2
  writeAt frame (inner.go (.index 0)) (intWrap IntTy.u256 7)
  writeAt frame (inner.go (.index 1)) (intWrap IntTy.u256 9)
  let outcome ← attempt (pop frame 4
    (pure (.storRef (τ := .array .storage (.array .storage (.int IntTy.u256) none) none) rfl path)))
  let .int x _ ← readAt frame (inner.go (.index 0)) (.int IntTy.u256)
  let .int y _ ← readAt frame (inner.go (.index 1)) (.int IntTy.u256)
  pure (outcome, ← readLen frame path, ← readLen frame inner, x, y)

/-- `a=[[7,9]]; a.pop()` with insufficient cleanup fuel retains the cleared prefix. -/
theorem nested_partial_cleanup : (nestedFailure.run nestedInitial).1 =
    .ok (.error .timeout, 1, 2, 0, 9) := rfl

/-- A forged scalar path cannot be used as an array receiver, with no state effects. -/
theorem invalid_receiver :
    (pop frame 4 (pure (.storRef (τ := .array .storage (.int IntTy.u256) none)
      rfl (path.go (.index 0)))) : EM E [] Unit).run initial =
    (.error (.stuck "array-mutation-v1: receiver path type"), initial) := rfl

/-- `mapping(uint256=>uint256)[] a` retains mapping entries when an element is popped. -/
def mappingUnit : Syn .unit := .unit (.cons (.contract false "C" .none .nil
  (.cons (.stateVar (.array (.mapping (.elem (.int false 256 (by decide)) (by decide))
    none (.elem (.int false 256 (by decide))) none) .none)
    none none none false "a" .none) .nil)) .nil)
def mappingE : Env := mappingUnit.env
def mappingInitial : Locals mappingE.layout [] × St mappingE := (.nil,
  ⟨⟨⟨fun _ => Account.empty _⟩, Transient.empty, []⟩, Heap.empty, [], [], ⟨[], .nil⟩,
    FailureExecution.Cursor.empty⟩)
def mappingPop : EM mappingE [] (Nat × Int) := do
  let cell := (path.go (.index 0)).go (.key (wordBytes (toWord 5)))
  writeLen frame path 1
  writeAt frame cell (intWrap IntTy.u256 42)
  pop frame 4 (pure (.storRef (τ := .array .storage
    (.mapping (.int IntTy.u256) (.int IntTy.u256)) none) rfl path))
  let .int x _ ← readAt frame cell (.int IntTy.u256)
  pure (← readLen frame path, x)

/-- `a[0][5]=42; a.pop()` removes the element from the length, not its mapping cells. -/
theorem mapping_retained : (mappingPop.run mappingInitial).1 = .ok (0, 42) := rfl

/-- info: 'Solidity.Examples.Source.ArrayMutationV1.invalid_receiver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invalid_receiver
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.mapping_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mapping_retained
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.nested_partial_cleanup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nested_partial_cleanup
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.expression_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms expression_empty
/-- info: 'Solidity.Source.ArrayMutation.V1.pop_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Source.ArrayMutation.V1.pop_zero
/-- info: 'Solidity.Source.ArrayMutation.V1.pop_receiver_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Source.ArrayMutation.V1.pop_receiver_error
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.empty_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_pop
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.removed_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms removed_values
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.operand_error_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms operand_error_state
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.cleanup_timeout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cleanup_timeout
/-- info: 'Solidity.Examples.Source.ArrayMutationV1.static_pop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms static_pop

end Solidity.Examples.Source.ArrayMutationV1
