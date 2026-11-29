import Solidity.Source.Machine

namespace Solidity.Source
open EM

mutual
def STy.containsCalldata : STy → Bool
  | .bytes .calldata | .string .calldata | .struct .calldata _ => true
  | .array loc element _ => loc == .calldata || element.containsCalldata
  | .tuple types => STy.listContainsCalldata types
  | _ => false

def STy.listContainsCalldata : List STy → Bool
  | [] => false
  | ty :: rest => ty.containsCalldata || STy.listContainsCalldata rest
end


abbrev withLibraryCalldata {E : Env} {Γ : RCtx} {α : Type}
    (known : Bool) (ty : STy) (action : EM E Γ α) : EM E Γ α :=
  Bool.casesOn known
    (if ty.containsCalldata then halt (.stuck "unsupported calldata observation") else action) action

theorem withLibraryCalldata_known {E : Env} {Γ : RCtx} {α : Type}
    (ty : STy) (action : EM E Γ α) : withLibraryCalldata true ty action = action := by
  rfl

theorem withLibraryCalldata_unavailable {E : Env} {Γ : RCtx} {α : Type}
    (ty : STy) (action : EM E Γ α) (unavailable : ty.containsCalldata = true) :
    withLibraryCalldata false ty action = halt (.stuck "unsupported calldata observation") := by
  simp only [withLibraryCalldata, unavailable, if_true]

theorem withLibraryCalldata_noncalldata {E : Env} {Γ : RCtx} {α : Type}
    (ty : STy) (action : EM E Γ α) (clean : ty.containsCalldata = false) :
    withLibraryCalldata false ty action = action := by
  simp only [withLibraryCalldata, clean, Bool.false_eq_true, if_false]

end Solidity.Source
