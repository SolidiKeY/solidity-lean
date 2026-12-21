import Solidity.Yul.LocalBoolItemScope
import Solidity.Yul.RawDefaultDeclaration

/-! Actual constant-default declarations followed by certified local items.
The default certificate is the real Source lookup, not an allocation promise. -/
namespace Solidity.Yul.LocalDefaultBinding

def run {env returns modifier control types out ty items}
    (value : RawDefaultDeclaration.Default env ty)
    (body : LocalBoolItems.Supported env returns modifier control
      (types := ty :: types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env out :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 => match fuel with
    | 0 => .halted .timeout state
    | fuel+1 => match fuel with
      | 0 => .halted .timeout state
      | fuel+1 => LocalBoolItems.run body (fuel+2) ((.clean value.value,state.1),state.2)

theorem suffix : ∀ (env : Solidity.Source.Env) (returns : List Solidity.Source.STy)
 (modifier : Bool) (control : Solidity.Source.SCtx) (types out : Solidity.Source.RCtx)
 (ty : Solidity.Source.STy)
 (items : Solidity.Source.RItems env returns modifier control (ty :: types) out)
 (_body : Solidity.Yul.LocalBoolItems.Supported env returns modifier control items),
 out.drop (out.length - types.length) = types := by

  intro env returns modifier control types out ty items body
  have enough := Solidity.Yul.LocalBoolItemScope.length_mono env returns modifier control
    (ty :: types) out items body
  have tail := Solidity.Yul.LocalBoolItemScope.suffix env returns modifier control
    (ty :: types) out items body
  have count : out.length - types.length =
      (out.length - (ty :: types).length) + 1 := by
    simp only [List.length_cons] at enough ⊢
    omega
  rw [count, ← List.drop_drop, tail] <;> rfl

def restore {env returns modifier control types out ty items}
    (body : LocalBoolItems.Supported env returns modifier control
      (types := ty :: types) (out := out) items)
    (state : LocalState env out) : LocalState env types :=
  ⟨suffix env returns modifier control types out ty items body ▸
    LocalBoolItemScope.drop (out.length - types.length) state.1,state.2⟩




def close {env returns modifier control types out ty items}
    (body : LocalBoolItems.Supported env returns modifier control
      (types := ty :: types) (out := out) items)
    (result : LocalBoolItems.Result env out) : LocalBoolItems.Result env types :=
  LocalBoolItems.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types) result
    (fun next => .normal (restore body next))
    (fun {_reached} halt next => .halted halt next)

def blockRun {env returns modifier control types out ty items}
    (value : RawDefaultDeclaration.Default env ty)
    (body : LocalBoolItems.Supported env returns modifier control
      (types := ty :: types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 => close body (run value body fuel state)





end Solidity.Yul.LocalDefaultBinding
