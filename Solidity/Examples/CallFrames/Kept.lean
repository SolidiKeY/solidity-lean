import Solidity.Calculus.CallFrames.Keep
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close

/-! # Facts kept over a call, computed from the callee's set

`credit(a, 4);` writes `balances[a]`, so `balances[c]` is kept where `c != a`:
`keep` writes that fact from the callee's set.  `put(ys, 3, 4);` writes
`ys[3]` through its storage parameter, so `ys[5]` and the length are kept. -/

namespace Solidity.Examples.CallFrames.Kept

open Solidity.CallFrames
open scoped Scoped

/-- Balances and an array. -/
def Bank : Contract := contract!{
  mapping(address => uint) balances;
  uint[] odds;
  function credit(address to, uint v) { balances[to] = v; }
  function put(uint[] storage xs, uint i, uint v) { xs[i] = v; }
}

local instance : InContract := ⟨Bank⟩

/-- `balances[k]`, `k` a local. -/
def entry {Γ : Ctx} (k : Idx Γ (.val .uint)) : (T : Ty) × LocPat Bank Γ T :=
  ⟨_, .index .map (.root "balances" rfl) (.local k)⟩

/-- `balances[c]` survives `credit(a, 4);` where `c` is not `a`. -/
theorem credit_other : ⊨ᶠ dl!{ ∀ uint a; ∀ uint c; (c != a → balances[c] == 7 →
    [ credit(a, 4); ] balances[c] == 7) } := by
  refine useContractFrame_of_valid (H := .pre (.pre (.all (.all .nil _ _) _ _) _) _)
    (A := [entry (.there .here)]) (F := keep _ _ [entry .here])
    (req := cdlIn![uint to, uint v]{ true }) (ens := cdlIn![uint to, uint v, old, oldNet]{ true })
    (keep_frame _ _ _) ?hc ?pre ?post (by rfl) (by rfl) (by rfl) (by rfl)
  all_goals sol_symex
  all_goals sol_close

/-- A set `balances[*]` covers every entry: `balances[c]` has no fact. -/
example {ps Γ : Ctx} (args : Args Bank Γ ps) (c : Idx Γ (.val .uint)) :
    keeps [⟨_, .all .map (.root "balances" rfl)⟩] args [entry c] = false := rfl

/-- `xs[i]`, the callee's set, with `xs` and `i` parameters of `put`. -/
def slot : LocSet Bank [.val .uint, .val .uint, .alias (.array (.prim .uint))] :=
  [⟨_, .index (.arr .dyn) (.alias (.there (.there .here))) (.local (.there .here))⟩]

/-- `put(ys, 3, 4);` keeps `ys[5]` and the length of `ys`, but has no fact for
the state variable `odds`, which `ys` may be. -/
example (x y z : Var) :
    let args : Args Bank [.alias (.array (.prim .uint))] _ :=
      .snoc (.snoc (.snocStorage .nil _ x (.alias .here)) .uint y (.simple (.lit 3 rfl)))
        .uint z (.simple (.lit 4 rfl))
    keeps slot args [⟨_, .index (.arr .dyn) (.alias .here) (.lit 5 rfl)⟩] = true ∧
      keeps slot args [⟨_, .alias .here⟩] = true ∧
      keeps slot args [⟨_, .root "odds" rfl⟩] = false :=
  ⟨rfl, rfl, rfl⟩

end Solidity.Examples.CallFrames.Kept
