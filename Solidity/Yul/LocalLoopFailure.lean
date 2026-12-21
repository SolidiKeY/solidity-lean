import Solidity.Yul.LocalItemFailure
import Solidity.Yul.LocalDefaultNoGuard

/-! Concrete finite-horizon failure laws; actual runners and Source types are unchanged. -/
namespace Solidity.Yul.LocalLoopFailure

theorem block : ∀ (env : Solidity.Source.Env) (returns : List Solidity.Source.STy) (modifier : Bool)
 (control : Solidity.Source.SCtx) (types out : Solidity.Source.RCtx)
 (items : Solidity.Source.RItems env returns modifier control types out)
 (proof : Solidity.Yul.LocalDefaultItems.Supported env returns modifier control items)
 (fuel : Nat) (state : Solidity.Yul.LocalState env types) (reached : Solidity.Source.RCtx)
 (halt : Solidity.Source.Halt) (next : Solidity.Yul.LocalState env reached),
 Solidity.Yul.LocalDefaultItems.blockRun proof fuel state = .halted halt next → halt = .timeout := by

  intro env returns modifier control types out items proof fuel state reached halt next failed
  cases fuel with
  | zero => cases failed; rfl
  | succ fuel =>
    change Solidity.Yul.LocalDefaultItems.close proof (Solidity.Yul.LocalDefaultItems.run proof fuel state) = .halted halt next at failed
    cases actual : Solidity.Yul.LocalDefaultItems.run proof fuel state with
    | normal after =>
      rw [actual] at failed
      cases failed
    | halted error after =>
      rw [actual] at failed
      have same := Solidity.Yul.LocalItemFailure.defaultItems env returns modifier control types out items proof fuel state _ error after actual
      cases failed
      exact same




end Solidity.Yul.LocalLoopFailure
