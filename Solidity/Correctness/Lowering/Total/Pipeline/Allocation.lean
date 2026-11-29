import Solidity.Syntax.Elab.Values

/-! Exact allocation and memo transitions, independent of the semantic boundary.
These equations retain both state layers. They do not assert spelling safety:
that requires the protected names of each simultaneously live scope. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation

/-- Allocating one identifier preserves the locals and memo and advances once. -/
theorem freshCapture_run (base : String) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) :
    (((freshCapture base).run sc).run (locals, next)).run memo =
      .ok ((.fresh base next, (locals, next + 1)), memo) := rfl

/-- Memo entry records a first call, or reuses its starting counter while
retaining the caller counter in the returned entry token. -/
theorem enter_run (shared : Bool) (f : String) (selfFrame : Bool)
    (sc : ElabScope) (locals : ECtx) (next : Nat) (memo : CallMemo) :
    (((CallMemo.enter shared f selfFrame).run sc).run (locals, next)).run memo =
      if !shared then .ok (((none, next), (locals, next)), memo)
      else match Semantics.lookupBy (calleeKey f selfFrame sc) memo.starts with
        | some start => .ok (((some start, next), (locals, start)), memo)
        | none => .ok (((none, next), (locals, next)),
            { memo with starts := (calleeKey f selfFrame sc, next) :: memo.starts }) := by
  cases shared with
  | false => rfl
  | true =>
    conv => lhs; whnf
    cases h : Semantics.lookupBy (calleeKey f selfFrame sc) memo.starts <;>
      simp only [h] <;> rfl

/-- Leaving a reused body restores the caller high-water mark; a first call
keeps the body's final counter. Neither branch changes locals or memo. -/
theorem leave_run (entry : Option Nat × Nat) (sc : ElabScope) (locals : ECtx)
    (next : Nat) (memo : CallMemo) :
    (((CallMemo.leave entry).run sc).run (locals, next)).run memo =
      .ok (((), (locals, if entry.1.isSome then max next entry.2 else next)), memo) := by
  rcases entry with ⟨start, caller⟩
  cases start <;> rfl

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation
