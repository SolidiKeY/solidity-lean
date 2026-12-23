import Solidity.Calculus.SpecPredicates.Rewrites
import Solidity.Examples.SpecPredicates.Calls

/-!
# Folding, unfolding and rewriting calls, and the state a call reads

The predicates are those of `Calls.lean`.
-/

namespace Solidity.Examples.SpecPredicates

open Solidity Solidity.SpecPred

/-! ## The checked rewrites -/

/-- `¬ mayAct(7)` -/
def refused : Form E [] := .not (mayAct.call { args := one (lit 7) })

/-- Unfold under the negation, then fold back. -/
example : (refused.unfoldAt? [0]).bind
    (·.foldAt? [0] mayAct ({ args := one (lit 7) } : Binding E [] _)) = some refused := by
  decide +kernel

/-- Refused: no call at the root, no second part of a negation, and a body
that is `mayAct(7)`'s does not fold to `mayAct(8)` or `isOwner(7)`. -/
example : refused.unfoldAt? [] = none ∧ refused.unfoldAt? [1] = none ∧
    (refused.unfoldAt? [0]).bind
      (·.foldAt? [0] mayAct ({ args := one (lit 8) } : Binding E [] _)) = none ∧
    (refused.unfoldAt? [0]).bind
      (·.foldAt? [0] isOwner ({ args := one (lit 7) } : Binding E [] _)) = none := by
  decide +kernel

/-- What `unfoldAt?` returns is a rewrite, so it keeps the meaning under any
core formula around it. -/
example {ψ : Form E []} (h : refused.unfoldAt? [0] = some ψ) (K : FCtxt E [] []) (σ : State E []) :
    holds σ (K.fill refused.toFml) ↔ holds σ (K.fill ψ.toFml) := by
  obtain ⟨_, _, K', P, θ, _, h₁, h₂⟩ := Form.unfoldAt?_iff.1 h
  rw [h₁, h₂]
  exact K.fill_congr (SpecTaclet.predUnfold K' P θ).sound σ

/-- `isOwner(a) && isOwner(a) ⇝ isOwner(a)` at `a = total`, under a negation,
`isOwner` closed. -/
example : SpecTaclet E (Γ := [])
    (.not (.and (isOwner.call { args := one (rootAt "total" rfl (.app0 .storage)) })
      (isOwner.call { args := one (rootAt "total" rfl (.app0 .storage)) })))
    (.not (isOwner.call { args := one (rootAt "total" rfl (.app0 .storage)) })) :=
  .lemmaRewrite (.not .here)
    (.and (isOwner.call { args := one (.pvV .here) }) (isOwner.call { args := one (.pvV .here) }))
    (isOwner.call { args := one (.pvV .here) })
    { args := one (rootAt "total" rfl (.app0 .storage)) }
    (fun _ => ⟨And.left, fun h => ⟨h, h⟩⟩)
    (fun _ => ⟨_, _, (_, ()), rfl, rfl, rfl, trivial⟩)

/-! ## The state a call reads -/

/-- `alone(7)` is `alone`'s body in the state whose local `a` is `7`. -/
example (σ : State E []) (n : PrimTy.uint.Denote) (h : (lit 7 : Tm E [] _).eval σ = some n) :
    holds σ (alone.call { args := one (lit 7) }).toFml ↔
      holds (frame (Δ := [.val .uint]) σ σ.storage σ.net (n, ())) alone.body.toFml :=
  alone.holds_call ⟨rfl, rfl, h, trivial⟩

/-- `\old(φ)` is `φ` in the state with the snapshots as storage and ledger. -/
example (φ : Form E Olds) (σ : State E Olds) :
    holds σ (φ.inst (.old (.there .here) .here)).toFml ↔
      holds (frame σ σ.env.2.1 σ.env.1 σ.env) φ.toFml :=
  φ.holds_old (.there .here) .here σ

end Solidity.Examples.SpecPredicates
