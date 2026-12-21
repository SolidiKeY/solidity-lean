import Solidity.Yul.RawDefaultScope

/-! Executed Boolean literal initialization. Reuses existing intrinsic snapshots
and parameter-only declaration results, preserving all older raw locals.
This is not arbitrary initializer execution or an ordinary dirty-read policy. -/
namespace Solidity.Yul.RawLiteralInitialization
open RawLocalDeclaration RawDefaultDeclaration

def run {env types} (value : Bool) (fuel : Nat) (state : Snapshot env types) :
    Result env types .bool :=
  match fuel with
  | 0 => .halted .timeout state
  | n+1 => match n with
    | 0 => .halted .timeout state
    | _+1 => .normal ⟨.cons (.bool value) state.clean,
        (.clean (.bool value),state.values),state.world⟩



end Solidity.Yul.RawLiteralInitialization
