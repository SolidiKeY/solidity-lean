import Solidity.Yul.RawLiteralScope

/-! In-range integer literal initialization beside authoritative raw locals.
The range premise is the actual Source integer type invariant. -/
namespace Solidity.Yul.RawIntegerInitialization
open RawLocalDeclaration RawDefaultDeclaration

def run {env types} (ty : Solidity.Source.IntTy) (value : Int)
    (inRange : ty.lo ≤ value ∧ value ≤ ty.hi)
    (fuel : Nat) (state : Snapshot env types) : Result env types (.int ty) :=
  match fuel with
  | 0 => .halted .timeout state
  | n+1 => match n with
    | 0 => .halted .timeout state
    | _+1 => .normal ⟨.cons (.int value inRange) state.clean,
        (.clean (.int value inRange),state.values),state.world⟩












end Solidity.Yul.RawIntegerInitialization
