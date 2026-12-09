import Solidity.Source.Eval

/-! Version 1 of Source storage-array mutation. This module is independent of
lowering and does not change `RExpr`, `RLVal`, or the existing evaluator.

The first operation is pop: evaluate the receiver once, validate its actual
Source path type, read its current length, reject zero with panic 0x31, delete
the last element, then reduce length. Recursive deletion uses Source fuel and
preserves mapping cells. `EM` retains the state reached on failure; rollback is
the responsibility of the existing enclosing call/transaction machinery.

This is an incremental interface, not an adopted SC2 contract. Push and the
capacity-exhaustion rule require the H9725 owner/consumer review.
-/
namespace Solidity.Source.ArrayMutation.V1

open EM
variable {E : Env} {Γ : RCtx}

/-- Resolve an actual typed Source array value; reject a forged/mistyped path
before reading or mutating its cells. No independent storage model is used. -/
def arrayPath {σ : STy} (a : Val E.layout (.array .storage σ none)) :
    EM E Γ SPath :=
  match a with
  | .storRef _ p =>
    if E.pathTy p = some (.array .storage σ none) then pure p
    else halt (.stuck "array-mutation-v1: receiver path type")

/-- `a.pop()`: delete before shortening, including for nested reference elements.
At zero fuel no operand or storage effect occurs. -/
def pop {σ : STy} (F : Fr) (fuel : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none))) : EM E Γ Unit :=
  match fuel with
  | 0 => halt .timeout
  | n + 1 => do
    let p ← arrayPath (← receiver)
    let length ← readLen F p
    if length = 0 then lift (panic .popEmpty)
    else
      deleteStor F n σ (p.go (.index (length - 1)))
      writeLen F p (length - 1)

/-- Executable versioned representation over the existing typed Source syntax. -/
structure Pop (E : Env) (Γ : RCtx) where
  element : STy
  receiver : RExpr E Γ (.array .storage element none)

/-- Preserve the actual evaluator's execution plan and calldata knowledge when
running a receiver. One unit of fuel is consumed by the pop node before
evaluating its child, as in the existing Source expression evaluator. -/
def Pop.eval (G : Glob E) (F : Fr) (fuel : Nat) (p : Pop E Γ)
    (plan : FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    EM E Γ (RVal E.layout (.tuple [])) := do
  pop F fuel (do getV (← evalE G F (fuel - 1) p.receiver plan calldataKnown))
  pure RVal.unit

/-- A zero-budget pop preserves the entire actual Source state. -/
theorem pop_zero {σ : STy} (F : Fr)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none)))
    (s : Locals E.layout Γ × St E) :
    (pop F 0 receiver).run s = (.error .timeout, s) := rfl

/-- An operand error preserves its complete reached state and bypasses cleanup. -/
theorem pop_receiver_error {σ : STy} (F : Fr) (n : Nat)
    (receiver : EM E Γ (Val E.layout (.array .storage σ none)))
    (s t : Locals E.layout Γ × St E) (h : Halt)
    (failed : receiver.run s = (.error h, t)) :
    (pop F (n + 1) receiver).run s = (.error h, t) := by
  simp only [pop]
  rw [ExceptT.run_bind]
  show StateT.bind _ _ s = _
  simp only [StateT.bind, failed]
  rfl


end Solidity.Source.ArrayMutation.V1
