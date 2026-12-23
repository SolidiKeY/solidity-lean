import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut
import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Leaves

/-!
# Refuting a walk's leaf past an invariant's havoc

`sol_refute` keeps the locals as they are at `{anon(xs)}` (`Fml.eval3C`), so it finds no
counterexample to a leaf that fails only at another loop head.  `LoopsDoWhileJumps.fails`
reads them at given values; here its verdict on a walk's leaf becomes `¬ ⊢`.
-/

namespace Solidity.Taclets.Remaining.LoopsDoWhile

open Solidity Solidity.Tools

variable {C : Contract}

open Lean Elab Term in
/-- `literal% f.problem`: the formula an import's obligation is, as a term with code. -/
elab "literal% " t:term : term => do Symex.evaluable (← elabTerm t none)

/-- The leaves `sol_prove (steps := 512)` meets, those it closes by itself among them, each
with its context in front. -/
def walkLeaves (φ : Fml C []) : List (Fml C []) :=
  (ComposedCallReceiver.leafFmls 512 φ).getD []

/-- A closed formula seen to fail (`LoopsDoWhileJumps.fails`) is not derivable. -/
theorem not_proves_of_fails {φ : Fml C []} (dom : TDom) (w : List (Nat × Semantics.CallValue))
    (σ : State C []) (h : LoopsDoWhileJumps.fails dom w σ φ = true) : ¬ Proves C .all [] .nil φ :=
  Proves.not_of_not_valid (LoopsDoWhileJumps.not_valid_of_fails dom w σ h)

/-- The value of a bound variable: `u` for a `uint`, the default otherwise. -/
def atUint (u : Int) : TDom
  | .bool => [false]
  | .uint => [PrimTy.ofIntD .uint u]
  | .int => [PrimTy.ofIntD .int 0]

/-- `sol_refute`'s first state: the default storage. -/
def σ₀ (C : Contract) : State C [] := ({ st := Storage.init C, args := [] } : Cand C).tstate _

end Solidity.Taclets.Remaining.LoopsDoWhile
