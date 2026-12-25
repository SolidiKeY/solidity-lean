import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Reached

/-!
# The non-call branch of `HoistEntryBelow`

At every expression that is no ordinary call, each invocation the production
traversal reaches is strictly below the entry at `ElabV3.weightedRank C p`, for
every potential `p` within `StructuralBounds`: inequalities about `p`, raw syntax
and one scope. `p` takes values in any well-founded transitive order.

This neither defines `rankV3` nor proves `Solidity.Goals.elabKernelTotal`, and
the `.call` branch stays open: a nested call's entry is bounded here, not what
that entry reaches. `OutputsWithin R k` is left to the knot; it is trivial for
the always-true `R`.
-/
namespace Solidity.ElabAgree.HoistStructuralDecreases
open Semantics HoistBuiltinDecreases
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {α : Type} [WellFoundedRelation α]
  {p : ElabV2.Call → ElabScope → α} {sc : ElabScope}

/-- The strict decreases a potential owes the structural traversal at one scope:
to the operands, to the call built from a named one, and to the statements
generated when `R` admits the hoisted values. Ordinary calls owe nothing here. -/
structure StructuralBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : ElabV2.Call → ElabScope → α) (sc : ElabScope) : Prop where
  operand : ∀ e, (∀ f args, e ≠ .call f args) → ∀ a ∈ operands e,
    WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)
  named : ∀ f ns args, WellFoundedRelation.rel
    (p (.hoist (namedCall C f ns args)) sc) (p (.hoist (.named f ns args)) sc)
  statement : ∀ e, (∀ f args, e ≠ .call f args) → ∀ s, Generated R e s →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)

/-- An entry together with everything below it is closed under structural steps. -/
theorem StructuralBounds.closed (B : StructuralBounds C R p sc)
    (trans : ∀ {a b c : α}, WellFoundedRelation.rel a b → WellFoundedRelation.rel b c →
      WellFoundedRelation.rel a c) (e : RawExpr) :
    StepClosed C R fun i => i = .hoist e ∨ WellFoundedRelation.rel (p i sc) (p (.hoist e) sc) :=
  have step {i j : ElabV2.Call} (h : WellFoundedRelation.rel (p i sc) (p j sc))
      (low : j = .hoist e ∨ WellFoundedRelation.rel (p j sc) (p (.hoist e) sc)) :
      i = .hoist e ∨ WellFoundedRelation.rel (p i sc) (p (.hoist e) sc) :=
    .inr (low.elim (fun same => same ▸ h) (trans h))
  { operand := fun e nc low a ha => step (B.operand e nc a ha) low
    named := fun f ns args => step (B.named f ns args)
    statement := fun e nc low s hs => step (B.statement e nc s hs) low }

/-- **The second branch of `HoistEntryBelow`**, at the entry's own rank and for
every reader, state and memo. -/
theorem hoistEntryBelow_structural [FreshNames] (B : StructuralBounds C R p sc)
    (trans : ∀ {a b c : α}, WellFoundedRelation.rel a b → WellFoundedRelation.rel b c →
      WellFoundedRelation.rel a c)
    {k : DecodeKnot C} (out : OutputsWithin R k) (e : RawExpr)
    (noncall : ∀ f args, e ≠ .call f args) (st : ECtx × Nat) (memo : CallMemo) :
    HoistConditional.HoistEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist e) sc) k e sc st memo := by
  have below (site : DecodeSite)
      (reached : DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site) :
      WellFoundedRelation.rel (ElabV3.weightedRank C p site.entry site.scope)
        (ElabV3.weightedRank C p (.hoist e) sc) :=
    reached_of_agree (fun i sc' => WellFoundedRelation.rel (ElabV3.weightedRank C p i sc')
        (ElabV3.weightedRank C p (.hoist e) sc))
      (fun K same => hoist_agree_closed (B.closed trans e) out
        (fun f args low => same _ sc (Prod.Lex.right _
          (low.resolve_left fun h => noncall f args (ElabV2.Call.hoist.inj h).symm)))
        (fun s low => same _ sc (Prod.Lex.right _ (low.resolve_left nofun))) e (.inl rfl) st memo)
      site reached
  cases e <;> first | exact below | exact (noncall _ _ rfl).elim

end Solidity.ElabAgree.HoistStructuralDecreases
