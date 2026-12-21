import Solidity.Yul.LocalBoolBinding

/-! Intrinsic certificates for Boolean declaration/expression item lists.
Every halted state retains its reached context; existing Source syntax is unchanged. -/
namespace Solidity.Yul.LocalBoolItems

inductive Supported (env : Solidity.Source.Env) (returns : List Solidity.Source.STy)
    (modifier : Bool) (control : Solidity.Source.SCtx) :
    {types out : Solidity.Source.RCtx} →
    Solidity.Source.RItems env returns modifier control types out → Type where
  | nil {types} : Supported env returns modifier control (Solidity.Source.RItems.nil (Γ := types))
  | expression {types out expr rest} :
      LocalBoolControl.Supported env types expr →
      Supported env returns modifier control (types := types) (out := out) rest →
      Supported env returns modifier control (.stmt (.expr expr) rest)
  | declaration {types out init rest} :
      LocalBoolControl.Supported env types init →
      Supported env returns modifier control (types := .bool :: types) (out := out) rest →
      Supported env returns modifier control
        (.stmt (.declInit (τ := .bool) init (by rfl)) rest)

inductive Result (env : Solidity.Source.Env) (out : Solidity.Source.RCtx) where
  | normal : LocalState env out → Result env out
  | halted {reached : Solidity.Source.RCtx} :
      Solidity.Source.Halt → LocalState env reached → Result env out

def run {env returns modifier control types out items}
    (proof : Supported env returns modifier control (types := types) (out := out) items) :
    Nat → LocalState env types → Result env out := by
  apply Supported.casesOn (motive := fun {types out} _ _ =>
    Nat → LocalState env types → Result env out) proof
  case nil =>
    intro types
    exact fun fuel state => match fuel with
      | 0 => .halted .timeout state
      | _+1 => .normal state
  case expression =>
    intro types out expr rest one tail
    exact fun fuel state => match fuel with
      | 0 => .halted .timeout state
      | fuel+1 =>
        let actual := LocalExprStatement.discard (LocalBoolControl.eval one) fuel state
        match actual.1 with
        | .error halt => .halted halt actual.2
        | .ok _ => run tail fuel actual.2
  case declaration =>
    intro types out init rest one tail
    exact fun fuel state => match fuel with
      | 0 => .halted .timeout state
      | fuel+1 => LocalBoolInitialization.Result.casesOn
          (motive := fun _ => Result env out)
          (LocalBoolInitialization.run one fuel state)
          (fun next => run tail fuel next)
          (fun halt previous => .halted halt previous)
termination_by structural proof














end Solidity.Yul.LocalBoolItems
