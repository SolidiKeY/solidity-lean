import Solidity.Yul.LocalBoolInitialization

/-! One Boolean declaration followed by an expression in its extended context.
Failure stages retain their reached intrinsic context and complete partial state. -/
namespace Solidity.Yul.LocalBoolBinding

inductive Result (env : Solidity.Source.Env) (types : Solidity.Source.RCtx) where
  | normal : LocalState env (.bool :: types) → Result env types
  | initialHalt : Solidity.Source.Halt → LocalState env types → Result env types
  | bodyHalt : Solidity.Source.Halt → LocalState env (.bool :: types) → Result env types

def tail {env types expr} (proof : LocalBoolControl.Supported env types expr)
    (fuel : Nat) (state : LocalState env types) :
    Solidity.Source.R Unit × LocalState env types :=
  match fuel with
  | 0 => (.error .timeout,state)
  | fuel+1 =>
    let actual := LocalExprStatement.discard (LocalBoolControl.eval proof) fuel state
    match actual.1 with
    | .error halt => (.error halt,actual.2)
    | .ok _ => match fuel with
      | 0 => (.error .timeout,actual.2)
      | _+1 => (.ok (),actual.2)

def finish {env types} (actual : Solidity.Source.R Unit × LocalState env (.bool :: types)) :
    Result env types :=
  match actual.1 with
  | .error halt => .bodyHalt halt actual.2
  | .ok _ => .normal actual.2

def run {env types init body}
    (first : LocalBoolControl.Supported env types init)
    (second : LocalBoolControl.Supported env (.bool :: types) body)
    (fuel : Nat) (state : LocalState env types) : Result env types :=
  match fuel with
  | 0 => .initialHalt .timeout state
  | fuel+1 => LocalBoolInitialization.Result.casesOn
      (motive := fun _ => Result env types)
      (LocalBoolInitialization.run first fuel state)
      (fun extended => finish (tail second fuel extended))
      (fun halt previous => .initialHalt halt previous)










end Solidity.Yul.LocalBoolBinding
