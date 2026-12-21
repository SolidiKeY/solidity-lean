import Solidity.Yul.LocalBoolItems

/-! Typed suffix restoration for scopes containing certified Boolean item lists.
Raw values are dropped by context position, never decoded or cleaned. -/
namespace Solidity.Yul.LocalBoolItemScope

def drop {env} : (count : Nat) → {types : Solidity.Source.RCtx} →
    LocalValues env types → LocalValues env (types.drop count)
  | 0, _, values => values
  | _+1, [], _ => ()
  | count+1, _ :: _, values => drop count values.2



theorem length_mono : ∀ (env : Solidity.Source.Env) (returns : List Solidity.Source.STy)
 (modifier : Bool) (control : Solidity.Source.SCtx) (types out : Solidity.Source.RCtx)
 (items : Solidity.Source.RItems env returns modifier control types out)
 (proof : Solidity.Yul.LocalBoolItems.Supported env returns modifier control items),
 types.length ≤ out.length := by
  intro env returns modifier control types out items proof
  induction proof with
  | nil => exact Nat.le_refl _
  | expression _ _ ih => exact ih
  | declaration _ _ ih =>
    simp only [List.length_cons] at ih
    omega








theorem suffix : ∀ (env : Solidity.Source.Env) (returns : List Solidity.Source.STy)
 (modifier : Bool) (control : Solidity.Source.SCtx) (types out : Solidity.Source.RCtx)
 (items : Solidity.Source.RItems env returns modifier control types out)
 (proof : Solidity.Yul.LocalBoolItems.Supported env returns modifier control items),
 out.drop (out.length - types.length) = types := by
  intro env returns modifier control types out items proof
  induction proof with
  | nil => simp only [Nat.sub_self,List.drop_zero]
  | expression _ _ ih => exact ih
  | @declaration types out init rest one tail ih =>
    have enough := Solidity.Yul.LocalBoolItemScope.length_mono env returns modifier control
      (.bool :: types) out rest tail
    have count : out.length - types.length =
        (out.length - (.bool :: types).length) + 1 := by
      simp only [List.length_cons] at enough ⊢
      omega
    rw [count,← List.drop_drop,ih] <;> rfl






def restore {env returns modifier control types out items}
    (proof : LocalBoolItems.Supported env returns modifier control (types := types) (out := out) items)
    (state : LocalState env out) : LocalState env types :=
  ⟨suffix env returns modifier control types out items proof ▸
      drop (out.length - types.length) state.1,state.2⟩

def close {env returns modifier control types out items}
    (proof : LocalBoolItems.Supported env returns modifier control (types := types) (out := out) items)
    (result : LocalBoolItems.Result env out) : LocalBoolItems.Result env types :=
  LocalBoolItems.Result.casesOn (motive := fun _ => LocalBoolItems.Result env types) result
    (fun next => .normal (restore proof next))
    (fun {_reached} halt next => .halted halt next)

def run {env returns modifier control types out items}
    (proof : LocalBoolItems.Supported env returns modifier control (types := types) (out := out) items)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 => close proof (LocalBoolItems.run proof fuel state)











end Solidity.Yul.LocalBoolItemScope
