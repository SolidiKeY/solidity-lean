import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases

/-!
# Bounds in an arbitrary well-founded order

`BuiltinBounds` fixes potentials on natural numbers. None that also descends from
a loop to its body bounds the encoder's loops at every type (`encoding_unbounded`).
`BuiltinBoundsV2 Q G p` asks the same two inequalities of a potential `p` in any
well-founded type, for a relation `Q` of re-issued expressions and `G` of generated
statements, both on raw syntax. Each route owns its two relations;
version 1 is the instance at `Request` and `Generated R` on `Nat` (`boundsV2_iff`).

The structural requests are `MemberRequest C`, narrower than version 1's `Request` in
one case: a named construction requests exactly the call production builds, one
argument per struct member. `Request.named` admits any number of repeated arguments,
which no natural-number potential growing with the argument count can bound.
This defines no `rankV3` and does not prove
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics ElabCallHeight

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α}

/-- The strict decreases owed to the requests `Q` and the statements `G`, in one scope. -/
structure BuiltinBoundsV2 (Q : RawExpr → RawExpr → Prop) (G : RawExpr → RawStmt → Prop)
    (p : ElabV2.Call → ElabScope → α) : Prop where
  request : ∀ sc e a, Q e a → WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)
  statement : ∀ sc e s, G e s → WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)

/-- Version 1 is version 2 on natural numbers. -/
theorem boundsV2_iff {p : Potential} :
    BuiltinBoundsV2 Request (Generated R) p ↔ BuiltinBounds R p :=
  ⟨fun B => ⟨B.request, B.statement⟩, fun B => ⟨B.request, B.statement⟩⟩

/-- Transitivity of the order of the potential, which the traversal needs. -/
abbrev Transitive (α : Type) [WellFoundedRelation α] : Prop :=
  ∀ {a b c : α}, WellFoundedRelation.rel a b → WellFoundedRelation.rel b c →
    WellFoundedRelation.rel a c

/-- Every re-issued expression is lower than its source. -/
theorem request_height {e a : RawExpr} (h : Request e a) : height a < height e := by
  cases h with
  | operand h =>
    have := mem_height_le h
    cases e with
    | call f args =>
      have : 0 < cost f := by unfold cost; split <;> first | decide | (split <;> decide)
      simp only [operands, height] at *; omega
    | _ => simp only [operands, heights, height, List.not_mem_nil] at * <;> omega
  | named f ns args args' h =>
    have : heights args' ≤ max 1 (heights args) := by
      induction args' with
      | nil => exact Nat.zero_le _
      | cons a as ih =>
        have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
        have : height a ≤ max 1 (heights args) := by
          rcases h a List.mem_cons_self with h | rfl
          · exact Nat.le_trans (mem_height_le h) (Nat.le_max_right ..)
          · exact Nat.le_max_left ..
        simp only [heights]; omega
    simp only [height]; omega
  | ecrecover args =>
    have : cost "ecrecover" = 2 ∧ cost "abi.encode" = 1 := ⟨rfl, rfl⟩
    simp only [height]; omega

/-- The call a named construction becomes: one argument per struct member, zero where
the member is not given. -/
def memberCall (C : Contract) (f : String) (ns : List String) (args : List RawExpr) : RawExpr :=
  .call f (((C.structFields f).map (·.1)).map fun g => (lookupBy g (ns.zip args)).getD (.num 0))

/-- The expressions the structural hoister re-issues. -/
inductive MemberRequest (C : Contract) : RawExpr → RawExpr → Prop
  | operand {e a : RawExpr} (h : a ∈ operands e) : MemberRequest C e a
  | named (f : String) (ns : List String) (args : List RawExpr) :
      MemberRequest C (.named f ns args) (memberCall C f ns args)
  | ecrecover (args : List RawExpr) :
      MemberRequest C (.call "ecrecover" args) (.call "abi.encode" args)

/-- A named argument looked up by member is an argument or the zero default. -/
private theorem lookup_mem (g : String) : ∀ (ns : List String) (args : List RawExpr),
    (lookupBy g (ns.zip args)).getD (.num 0) ∈ args ∨
      (lookupBy g (ns.zip args)).getD (.num 0) = .num 0
  | [], _ | _ :: _, [] => .inr rfl
  | n :: ns, a :: args => by
    simp only [List.zip_cons_cons, lookupBy]
    split
    · exact .inl List.mem_cons_self
    · exact (lookup_mem g ns args).imp_left (List.mem_cons_of_mem _)

/-- Each is a request of version 1. -/
theorem MemberRequest.request {e a : RawExpr} : MemberRequest C e a → Request e a
  | .operand h => .operand h
  | .named f ns args => .named f ns args _ fun a ha => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
      exact lookup_mem g _ _
  | .ecrecover args => .ecrecover args

/-- The weighted rank a route must stay below, for a potential in any order. -/
abbrev LowerV2 (C : Contract) (p : ElabV2.Call → ElabScope → α) (e : RawExpr)
    (sc : ElabScope) (i : ElabV2.Call) (sc' : ElabScope) : Prop :=
  WellFoundedRelation.rel (ElabV3.weightedRank C p i sc')
    (ElabV3.weightedRank C p (.hoist e) sc)

/-- A re-issued expression at the same scope. -/
theorem lowerV2_hoist {e a : RawExpr} {sc : ElabScope}
    (h : WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)) :
    LowerV2 C p e sc (.hoist a) sc := Prod.Lex.right _ h

/-- A generated statement at the same scope. -/
theorem lowerV2_stmt {e : RawExpr} {s : RawStmt} {sc : ElabScope}
    (h : WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)) :
    LowerV2 C p e sc (.stmt s) sc := Prod.Lex.right _ h

end Solidity.ElabAgree.HoistBuiltinDecreases
