import Solidity.Source.ArrayMutation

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
    (.error (.revert (panicData .popEmpty)), initial) := pop_empty frame 3 receiver path initial initial initial rfl rfl rfl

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
      (.error (.revert [42]), ((writeLen frame path 3 : EM E [] Unit).run initial).2) := pop_receiver_error frame 3 operandError initial _ _ rfl

/-- Cleanup exhaustion happens before the final length write. -/
theorem cleanup_timeout :
    ((do writeLen frame path 2; pop frame 1 receiver : EM E [] Unit).run initial) =
      (.error .timeout, ((writeLen frame path 2 : EM E [] Unit).run initial).2) := pop_delete_error frame 0 2 receiver path _ _ _ _ _ rfl rfl rfl (by decide) rfl

/-- A static-frame pop cannot delete or shorten a nonempty array. -/
theorem static_pop :
    ((do writeLen frame path 2; pop {frame with static := true} 4 receiver : EM E [] Unit).run initial) =
      (.error (.revert []), ((writeLen frame path 2 : EM E [] Unit).run initial).2) := pop_delete_error {frame with static := true} 3 2 receiver path _ _ _ _ _ rfl rfl rfl (by decide) rfl

/-- Actual `RExpr.local` receiver, through the versioned representation. -/
theorem expression_empty (G : Glob E) :
    (Pop.eval G frame 4 ⟨.int IntTy.u256, .local .here⟩).run
      (.cons (.storRef (τ := .array .storage (.int IntTy.u256) none) rfl path) .nil, initial.2) =
    (.error (.revert (panicData .popEmpty)),
      (.cons (.storRef (τ := .array .storage (.int IntTy.u256) none) rfl path) .nil, initial.2)) := Pop.eval_result G frame 4 _ none true _ _ (.error (.revert (panicData .popEmpty))) rfl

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
    (.error (.stuck "array-mutation-v1: receiver path type"), initial) := pop_path_error frame 3 _ _ initial initial rfl (by decide)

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

/-- `a[0] += uint8(1)`: RHS runs before the place; old value is read after both. -/
def compoundOrder : EM E [] Int := do
  let cell := path.go (.index 0)
  writeLen frame path 1
  let rhs : EM E [] (RVal E.layout (.int IntTy.u8)) := do
    writeAt frame cell (intWrap IntTy.u256 7)
    pure (.val (intWrap IntTy.u8 1))
  let place : Place E [] (.int IntTy.u256) := do
    writeAt frame cell (intWrap IntTy.u256 9)
    pure (.stor cell)
  let .int x _ ← getV (← compoundPlace frame 8 .add place rhs)
  pure x

theorem compound_order_conversion : (compoundOrder.run initial).1 = .ok 10 := rfl

/-- A failing RHS retains its effects and prevents evaluation of the place. -/
theorem compound_operand_error :
    (compoundPlace frame 8 .add
      (do writeLen frame path 9; pure (.stor (τ := .int IntTy.u256) (path.go (.index 0))))
      (do writeLen frame path 3; halt (.revert [42]) : EM E [] (RVal E.layout (.int IntTy.u256)))).run initial =
    (.error (.revert [42]), ((writeLen frame path 3 : EM E [] Unit).run initial).2) := rfl

/-- `x++` yields the old scalar and changes only the actual local. -/
theorem postfix_local :
    (incDecPlace frame 4 true false (pure (.local .here)) : EM E [.int IntTy.u8] _).run
      (.cons (intWrap IntTy.u8 7) .nil, initial.2) =
    (.ok (.val (intWrap IntTy.u8 7)), (.cons (intWrap IntTy.u8 8) .nil, initial.2)) := rfl

/-- Checked `++x` at 255 fails with panic 0x11 and retains the entire state. -/
theorem increment_overflow :
    (incDecPlace frame 4 true true (pure (.local .here)) : EM E [.int IntTy.u8] _).run
      (.cons (intWrap IntTy.u8 255) .nil, initial.2) =
    (.error (.revert (panicData .arithmetic)), (.cons (intWrap IntTy.u8 255) .nil, initial.2)) := rfl

/-- Rebinding precomputed storage references changes the local, with no storage copy. -/
theorem reference_rebind :
    (assignPlace frame 8 (pure (.local .here))
      (pure (.val (.storRef rfl (path.go (.index 0))))) :
      EM nestedE [.array .storage (.int IntTy.u256) none] _).run
      (.cons (.storRef rfl (path.go (.index 1))) .nil, nestedInitial.2) =
    (.ok (.val (.storRef rfl (path.go (.index 0)))),
      (.cons (.storRef rfl (path.go (.index 0))) .nil, nestedInitial.2)) := rfl

/-- `a[1]=a[0]` copies storage contents; later changing a[0] cannot change the copy. -/
def referenceCopy : EM nestedE [] (Int × SPath) := do
  let src := path.go (.index 0)
  let dst := path.go (.index 1)
  writeLen frame path 2
  writeLen frame src 1
  writeAt frame (src.go (.index 0)) (intWrap IntTy.u256 7)
  let copied ← copyPlace frame 12 (pure (.stor (τ := .array .storage (.int IntTy.u256) none) dst))
    (pure (.val (.storRef (τ := .array .storage (.int IntTy.u256) none) rfl src)))
  writeAt frame (src.go (.index 0)) (intWrap IntTy.u256 9)
  let .int x _ ← readAt frame (dst.go (.index 0)) (.int IntTy.u256)
  let .storRef _ target ← getV copied
  pure (x, target)

theorem reference_copy_independent : (referenceCopy.run nestedInitial).1 =
    .ok (7, path.go (.index 1)) := rfl

/-- Arithmetic failure after resolving a mutating place retains its length effect. -/
theorem increment_place_failure :
    (incDecPlace frame 4 true true (do
      writeLen frame path 3
      pure (.local .here)) : EM E [.int IntTy.u8] _).run
      (.cons (intWrap IntTy.u8 255) .nil, initial.2) =
    (.error (.revert (panicData .arithmetic)),
      ((writeLen frame path 3 : EM E [.int IntTy.u8] Unit).run
        (.cons (intWrap IntTy.u8 255) .nil, initial.2)).2) := rfl

/-- `x <<= uint8(2)` exercises the separate shift-amount branch. -/
theorem compound_shift :
    (compoundPlace frame 4 .shl (pure (.local .here))
      (pure (.val (intWrap IntTy.u8 2))) : EM E [.int IntTy.u256] _).run
      (.cons (intWrap IntTy.u256 3) .nil, initial.2) =
    (.ok (.val (intWrap IntTy.u256 12)), (.cons (intWrap IntTy.u256 12) .nil, initial.2)) := rfl

/-- A scalar declaration converts uint8 to uint256 in its returned local context. -/
theorem scalar_declaration :
    (declareValue frame 4 (.int IntTy.u256) (.nil : Locals E.layout [])
      (pure (.val (intWrap IntTy.u8 7)))).run initial =
    (.ok (.normal (.cons (intWrap IntTy.u256 7) .nil)), initial) := rfl

/-- A storage-reference declaration binds the reference without copying its cells. -/
theorem reference_declaration :
    (declareValue frame 4 (.array .storage (.int IntTy.u256) none)
      (.nil : Locals E.layout []) (pure (.val (.storRef (τ := .array .storage (.int IntTy.u256) none) rfl path)))).run initial =
    (.ok (.normal (.cons (.storRef rfl path) .nil)), initial) := rfl

theorem zero_fuel : (pop frame 0 operandError).run initial = (.error .timeout, initial) := pop_zero frame operandError initial
/-- The versioned carrier retains the actual receiver-error state and source halt. -/
theorem versioned_operand_error :
    (ArrayMutation.V2.ofSource (pop frame 4 operandError)).run initial =
      (.error (.source (.revert [42])), ((writeLen frame path 3 : EM E [] Unit).run initial).2) := by
  rw [ArrayMutation.V2.ofSource_run, operand_error_state]
  rfl
/-- Actual Source `x++` agrees with the place evaluator, including its changed local. -/
theorem legacy_postfix (G : Glob E) :
    (evalE G frame 5 (.incDec true false (.local .here)) : EM E [.int IntTy.u8] _).run
      (.cons (intWrap IntTy.u8 7) .nil, initial.2) =
    (.ok (.val (intWrap IntTy.u8 7)), (.cons (intWrap IntTy.u8 8) .nil, initial.2)) := by
  rw [incDec_legacy]
  exact postfix_local
/-- Actual Source `x <<= uint8(2)` retains the shift-specific conversion and write. -/
theorem legacy_shift (G : Glob E) :
    (evalE G frame 5 (.compound .shl (.local .here)
      (.conv (.const (Q.ofInt 2)) (Or.inl (by decide)) : RExpr E [.int IntTy.u256] (.int IntTy.u8))
      (by decide))).run (.cons (intWrap IntTy.u256 3) .nil, initial.2) =
    (.ok (.val (intWrap IntTy.u256 12)), (.cons (intWrap IntTy.u256 12) .nil, initial.2)) := by
  rw [compound_legacy]
  exact compound_shift
end Solidity.Examples.Source.ArrayMutationV1
