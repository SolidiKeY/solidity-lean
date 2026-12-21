import Solidity.Yul.LocalDefaultItems

/-! Actual unchecked default-declaration scope followed by ordinary certified default items. -/
namespace Solidity.Yul.LocalDefaultUnchecked
def run {env returns modifier l types middle out inner rest}
    (inside : LocalDefaultItems.Supported env returns modifier ⟨l,true⟩
      (types := types) (out := middle) inner)
    (tail : LocalDefaultItems.Supported env returns modifier ⟨l,false⟩
      (types := types) (out := out) rest)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env out :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 =>
    LocalBoolItems.Result.casesOn (motive := fun _ => LocalBoolItems.Result env out)
      (LocalDefaultItems.close inside (LocalDefaultItems.run inside fuel state))
      (fun next => LocalDefaultItems.run tail fuel next)
      (fun {_reached} halt next => .halted halt next)
/-- Close the ordinary continuation as an enclosing block. -/

def blockRun {env returns modifier l types middle out inner rest}
    (inside : LocalDefaultItems.Supported env returns modifier ⟨l,true⟩
      (types := types) (out := middle) inner)
    (tail : LocalDefaultItems.Supported env returns modifier ⟨l,false⟩
      (types := types) (out := out) rest)
    (fuel : Nat) (state : LocalState env types) : LocalBoolItems.Result env types :=
  match fuel with
  | 0 => .halted .timeout state
  | fuel+1 => LocalDefaultItems.close tail (run inside tail fuel state)






end Solidity.Yul.LocalDefaultUnchecked
