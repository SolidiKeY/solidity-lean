import Solidity.Yul.LocalDefaultBinding

/-! Certified sequences of constant-default declarations over the existing Source syntax.
Each declaration adds its real typed value beside the surviving raw locals. -/
namespace Solidity.Yul.LocalDefaultItems

inductive Supported (env : Solidity.Source.Env) (returns : List Solidity.Source.STy)
    (modifier : Bool) (control : Solidity.Source.SCtx) :
    {types out : Solidity.Source.RCtx} →
    Solidity.Source.RItems env returns modifier control types out → Type where
  | body {types out items} :
      LocalBoolItems.Supported env returns modifier control (types := types) (out := out) items →
      Supported env returns modifier control items
  | declaration {types out ty rest} :
      RawDefaultDeclaration.Default env ty →
      Supported env returns modifier control (types := ty :: types) (out := out) rest →
      Supported env returns modifier control (.stmt (.declVar ty) rest)

def run {env returns modifier control types out items}
    (proof : Supported env returns modifier control (types := types) (out := out) items) :
    Nat → LocalState env types → LocalBoolItems.Result env out := by
  apply Supported.casesOn (motive := fun {types out} _ _ =>
    Nat → LocalState env types → LocalBoolItems.Result env out) proof
  case body =>
    intro types out items body
    exact LocalBoolItems.run body
  case declaration =>
    intro types out ty rest value tail
    exact fun fuel state => match fuel with
      | 0 => .halted .timeout state
      | fuel+1 => match fuel with
        | 0 => .halted .timeout state
        | fuel+1 => match fuel with
          | 0 => .halted .timeout state
          | fuel+1 => run tail (fuel+2) ((.clean value.value,state.1),state.2)
termination_by structural proof


theorem context : ∀ (env : Solidity.Source.Env) (returns : List Solidity.Source.STy)
 (modifier : Bool) (control : Solidity.Source.SCtx) (types out : Solidity.Source.RCtx)
 (items : Solidity.Source.RItems env returns modifier control types out)
 (_proof : Solidity.Yul.LocalDefaultItems.Supported env returns modifier control items),
 types.length ≤ out.length ∧ out.drop (out.length - types.length) = types := by

  intro env returns modifier control types out items proof
  induction proof with
  | body body =>
    exact ⟨Solidity.Yul.LocalBoolItemScope.length_mono env returns modifier control _ _ _ body,
      Solidity.Yul.LocalBoolItemScope.suffix env returns modifier control _ _ _ body⟩
  | @declaration types out ty rest value tail ih =>
    have enough : (ty :: types).length ≤ out.length := ih.1
    have count : out.length - types.length =
        (out.length - (ty :: types).length) + 1 := by
      simp only [List.length_cons] at enough ⊢
      omega
    constructor
    · simp only [List.length_cons] at enough
      omega
    · rw [count, ← List.drop_drop, ih.2] <;> rfl

def restore {env returns modifier control types out items}
    (proof : Supported env returns modifier control (types := types) (out := out) items)
    (state : LocalState env out) : LocalState env types :=
  ⟨(context env returns modifier control types out items proof).2 ▸
    LocalBoolItemScope.drop (out.length - types.length) state.1,state.2⟩

def close {env returns modifier control types out items}
    (proof : Supported env returns modifier control (types := types) (out := out) items)
    (result : LocalBoolItems.Result env out) : LocalBoolItems.Result env types :=
  LocalBoolItems.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types) result
    (fun next => .normal (restore proof next))
    (fun {_reached} halt next => .halted halt next)

def blockRun {env returns modifier control types out items}
    (proof : Supported env returns modifier control (types := types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 => close proof (run proof fuel state)






end Solidity.Yul.LocalDefaultItems
