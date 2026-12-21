import Solidity.Yul.LocalExprStatement

/-! Context-growing Boolean declaration execution using the existing intrinsic
control-expression producer. Raw values and partial local effects are retained;
the optional Source projection never cleans raw constructors. -/
namespace Solidity.Yul.LocalBoolInitialization

inductive Result (env : Solidity.Source.Env) (types : Solidity.Source.RCtx) where
  | normal : LocalState env (.bool :: types) → Result env types
  | halted : Solidity.Source.Halt → LocalState env types → Result env types

def finish {env types}
    (actual : Solidity.Source.R (LocalValue env .bool) × LocalState env types) : Result env types :=
  match actual.1 with
  | .error halt => .halted halt actual.2
  | .ok value => .normal ((value,actual.2.1),actual.2.2)

def run {env types expr} (proof : LocalBoolControl.Supported env types expr)
    (fuel : Nat) (state : LocalState env types) : Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 => finish (LocalBoolControl.eval proof fuel state)




end Solidity.Yul.LocalBoolInitialization
