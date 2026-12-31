import Solidity.Syntax.Raw

/-! The fresh counter shared by program, surface and session elaboration. -/

namespace Solidity

/-- If a state name can spell a generated call parameter or return at this
seed or later, advance past all state names parsed by the active naming table.
The counter also serves other captures, so advancing must avoid moving one
of those captures onto another state name. -/
def callBinderSeed [FreshNames] (C : Contract) (seed : Nat) : Nat :=
  let (next, reserve) := C.vars.foldl (fun (next, reserve) (name, _) =>
    let v := Var.ofName name
    let reserve := reserve || (match v with
      | .fresh "se" i | .fresh "sp" i | .fresh "mv" i => seed ≤ i
      | _ => false)
    (max next (v.idx + 1), reserve)) (seed, false)
  if reserve then next else seed

end Solidity
