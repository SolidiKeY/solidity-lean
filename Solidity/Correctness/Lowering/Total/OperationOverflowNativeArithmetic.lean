import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Writes
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

/-! Native arithmetic over already evaluated staged integer operands. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {D : Source.Layout} {E : Source.Env} {Γ : Source.RCtx} {t : Source.IntTy}

private theorem nativeImplicit (t : Source.IntTy) : t.implicit (nativeTy t) = true := by
  simp only [Source.IntTy.implicit, nativeTy, native256, beq_self_eq_true,
    Bool.true_and, decide_eq_true t.valid.2.2, Bool.true_or]

/-- Widen an original integer without reevaluating, wrapping or narrowing it. -/
def widenNativeInteger (v : Source.Val D (.int t)) : Source.Val D (.int (nativeTy t)) := by
  cases v with
  | int z range =>
    let bounds := Source.implicit_int_range (nativeImplicit t)
    exact .int z ⟨Int.le_trans bounds.1 range.1, Int.le_trans range.2 bounds.2⟩
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

theorem widenNativeInteger_key (v : Source.Val D (.int t)) : (widenNativeInteger v).key = v.key := by
  cases v with
  | int _ _ => rfl
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

private theorem widenNativeInteger_native (signed : Bool) (v : Source.Val D (.int (native256 signed))) :
    widenNativeInteger v = v := by
  cases v with
  | int _ _ => rfl
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

/-- Preserve the pending mathematical value at the selected native width when
it fits there. Transport across an incompatible signed range is unavailable. -/
def nativeOperand : SVal D (.int t) → Option (Source.Val D (.int (nativeTy t)))
  | .original v => some (widenNativeInteger v)
  | .wideInt _ (.int z _) =>
    if h : (nativeTy t).lo ≤ z ∧ z ≤ (nativeTy t).hi then some (.int z h) else none

theorem nativeOperand_sameSigned (v : Source.Val D (.int (nativeTy t))) :
    nativeOperand (.wideInt (declared := t) t.signed v) = some v := by
  cases v with
  | int _ h => simp only [nativeOperand, dif_pos h]
  | memRef impossible _ => cases impossible
  | storRef impossible _ => cases impossible
  | cdRef impossible _ _ => cases impossible

theorem nativeOperand_wide_key {signed : Bool} (z : Int)
    (range : (native256 signed).lo ≤ z ∧ z ≤ (native256 signed).hi)
    {v : Source.Val D (.int (nativeTy t))}
    (found : nativeOperand (.wideInt (declared := t) signed (.int z range)) = some v) :
    v.key = some z := by
  change (if h : (nativeTy t).lo ≤ z ∧ z ≤ (nativeTy t).hi then
    some (Source.Val.int z h) else none) = some v at found
  split at found
  · cases Option.some.inj found
    rfl
  · contradiction

/-- Select the actual native operands, preserving operator, amount and operand
positions. The type carries the result's original declared width separately. -/
def StageOperation.toNative : StageOperation D (.int t) → Option (Operation D (.int (nativeTy t)))
  | .binary op left right => do return .binary op (← nativeOperand left) (← nativeOperand right)
  | .unary op value => (nativeOperand value).map (.unary op)
  | .bump increment value => (nativeOperand value).map (.bump increment)
  | .shift op amount value => (nativeOperand value).map (.shift op amount)

/-- Bare arithmetic uses the supplied lexical checkedness and actual native
bounds. Its success retains the wide value for a later capture or write. -/
def StageOperation.evalNative (checked : Bool) (op : StageOperation D (.int t)) :
    Option (Source.R (SVal D (.int t))) :=
  op.toNative.map fun native => (native.source checked).map (.wideInt t.signed)

/-- When the original type is already native, the bare staged operation runs
exactly the existing Source helper on the identical evaluated operands. -/
theorem Operation.embed_evalNative (signed checked : Bool) (op : Operation D (.int (native256 signed))) :
    op.embed.evalNative checked = some ((op.source checked).map (.wideInt signed)) := by
  have operands : op.embed.toNative = some op := by
    cases op <;> simp only [Operation.embed, StageOperation.toNative, Candidate.embed, nativeOperand,
      widenNativeInteger_native, bind, Option.bind, pure, Pure.pure, Option.map_some]
  simp only [StageOperation.evalNative, operands, Option.map_some, native256]

def StageOperation.evalNativeM (checked : Bool) (op : StageOperation E.layout (.int t)) :
    SM E Γ (Option (SVal E.layout (.int t))) :=
  match op.evalNative checked with
  | none => pure none
  | some result => SM.liftSource (result.map some)

/-- Native failure preserves its original payload and the whole reached state.
Unavailable transport is a separate observation and leaves the same state. -/
theorem StageOperation.evalNativeM_run (checked : Bool) (op : StageOperation E.layout (.int t))
    (s : StageState E Γ) :
    (op.evalNativeM checked).run s =
      (match op.toNative with
       | none => .ok none
       | some native => (native.source checked).map (fun v => some (.wideInt t.signed v))
           |>.mapError StageHalt.source, s) := by
  unfold evalNativeM evalNative
  cases op.toNative with
  | none => rfl
  | some native => cases h : native.source checked <;> simp only [Option.map_some, h] <;> rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
