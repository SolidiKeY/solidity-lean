import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedBuiltinLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailAlignedRoute

/-!
# Comparisons at a rank with inserted components

The repairs of the old rank `pair (pair A B) q` put a component `D` before it (`EntryRawPrelude.ahead`),
put a component `S` between `A` and `B` (`EntryEnumNames.repaired`), or replace `q` by some `q'`. This file
treats them together, at `fronted D A S B q'`, which is `D` before `inserted A S B q'`. A comparison is
between a child `i` at `sc` and a parent `j` at `sc'`; the two scopes may differ.

* `Inserted`: the cases behind `D`. `A` drops; or `A` does not rise and `S` drops; or `S` does not rise,
  the old rank drops, and at this pair a drop of `q` is one of `q'`.
* `Front D T`: `D` drops, or `D` drops or is equal and `T` holds. In `Nat` that is "does not rise"
  (`front_nat`).
* `fronted_drops`: `Front D (Inserted …)` gives the strict drop of `fronted D A S B q'`. With `q'` for `q`
  the cases are also necessary (`fronted_iff`).
* `front_below` puts one more component before any rank, so it can be used again; `D` may take values in any
  type with a well-founded relation. `A`, `S`, `B`, `q` and `q'` are in `Nat`.
* `inserted_trans`, `fronted_trans`, `ahead_trans`: the orders are `Transitive`, as the routes ask.
* `scopedBounds`, `builtinBounds`, `decodeBounds`, `alignedTailBounds`: the four hoist bounds, if at each
  request of the relation the cases `T` hold, for any `T` that is `Below` the rank. They do not assume that
  an old rank meets the bounds. For some contracts it does not: `EntryEnumNames.rankV2_fails` for the decoder,
  `EntryTail.not_aligned` for the call tail. The slice route fails at `BuiltinSlicesClosed.rank` if
  `RawOpenAgrees` holds (`EntryRawPrelude.slices_fail`).

**Hypotheses, not proved here**: that one of the cases holds at each request, with a drop of `D`, `A`, `S` or
the old rank and no rise of the components that the case names before it; in the case `old`, that a drop of `q`
is one of `q'`; and, in `fronted_trans`, that the order of `D` is transitive.

Every component is a parameter: no final rank and no repair is chosen. The statement bounds are not treated,
and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RankTransfer
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases ElabAgree.HoistBuiltinDecreases.Decode
open RankPotential.LexLift (lex_trans)
open StatementLexLift (Stays rel_iff falls_nat_iff stays_nat_iff)
open StatementLexLift renaming pair → lex

variable {δ α : Type} [WellFoundedRelation δ] [WellFoundedRelation α] {D : Call → ElabScope → δ}
  {p : Call → ElabScope → α} {A S B q q' : Call → ElabScope → Nat} {i j : Call} {sc sc' : ElabScope}

/-! ## The shape and the cases -/

/-- The old rank `lex (lex A B) q` with `S` after `A`, and `q` for its last component. -/
abbrev inserted (A S B q : Call → ElabScope → Nat) : Call → ElabScope → ((Nat × Nat) × Nat) × Nat :=
  lex (lex (lex A S) B) q

/-- The same behind `D`. For `D` in `Nat` this is `EntryRawPrelude.ahead D (inserted A S B q)`. -/
abbrev fronted (D : Call → ElabScope → δ) (A S B q : Call → ElabScope → Nat) :
    Call → ElabScope → δ × ((Nat × Nat) × Nat) × Nat :=
  TailLexLift.pair D (inserted A S B q)

/-- A condition on a child `i` at `sc` and a parent `j` at `sc'`. -/
abbrev Cases := Call → ElabScope → Call → ElabScope → Prop

/-- **The cases behind `D`**, where `q` is the old last component and `q'` the new one. In `old` the
component `A` does not rise either, for the old rank starts with it. -/
inductive Inserted (A S B q q' : Call → ElabScope → Nat) (i : Call) (sc : ElabScope) (j : Call)
    (sc' : ElabScope) : Prop
  | lead (low : A i sc < A j sc')
  | component (le : A i sc ≤ A j sc') (low : S i sc < S j sc')
  | old (le : S i sc ≤ S j sc')
      (low : WellFoundedRelation.rel (lex (lex A B) q i sc) (lex (lex A B) q j sc'))
      (last : q i sc < q j sc' → q' i sc < q' j sc')

/-- **The cases with `D` in front of `T`**: `D` drops, or it `Stays` and `T` holds. -/
def Front (D : Call → ElabScope → δ) (T : Cases) : Cases := fun i sc j sc' =>
  WellFoundedRelation.rel (D i sc) (D j sc') ∨ Stays D i sc (D j sc') ∧ T i sc j sc'

/-- For `D` in `Nat`: it drops, or it does not rise and `T` holds. -/
theorem front_nat {D : Call → ElabScope → Nat} {T : Cases} :
    Front D T i sc j sc' ↔ D i sc < D j sc' ∨ D i sc ≤ D j sc' ∧ T i sc j sc' :=
  or_congr Iff.rfl (and_congr stays_nat_iff Iff.rfl)

/-- `T` is enough for a strict drop of `p`. -/
def Below (T : Cases) (p : Call → ElabScope → α) : Prop :=
  ∀ i sc j sc', T i sc j sc' → WellFoundedRelation.rel (p i sc) (p j sc')

/-! ## The transfer -/

/-- **The transfer behind `D`**: at the rank with `S` inserted and `q'` last. The insertion is
`EntryEnumNames.insert`. -/
theorem inserted_below : Below (Inserted A S B q q') (inserted A S B q') := fun _ _ _ _ h => by
  cases h with
  | lead low => exact rel_iff.mpr (.first (rel_iff.mpr (.first (rel_iff.mpr (.first low)))))
  | component le low => exact rel_iff.mpr (.first (rel_iff.mpr (.first (rel_iff.mpr (.of_le le low)))))
  | old le low last =>
    exact rel_iff.mpr ((rel_iff.mp (EntryEnumNames.insert low (.inr le))).imp_right
      fun h => ⟨h.1, last h.2⟩)

/-- **With `q'` for `q` the cases are exact**: no weaker condition gives the drop. -/
theorem inserted_iff : WellFoundedRelation.rel (inserted A S B q i sc) (inserted A S B q j sc') ↔
    Inserted A S B q q i sc j sc' := by
  refine ⟨fun low => ?_, inserted_below _ _ _ _⟩
  have old (a : A i sc = A j sc') (s : S i sc = S j sc')
      (low : B i sc < B j sc' ∨ B i sc = B j sc' ∧ q i sc < q j sc') : Inserted A S B q q i sc j sc' :=
    .old (Nat.le_of_eq s) (rel_iff.mpr <| low.imp (fun low => rel_iff.mpr (.inr ⟨a, low⟩))
      fun low => ⟨Prod.ext a low.1, low.2⟩) id
  rcases rel_iff.mp low with low | ⟨tie, low⟩
  · rcases rel_iff.mp low with low | ⟨tie, low⟩
    · exact (falls_nat_iff.mp (rel_iff.mp low)).elim .lead fun h => .component h.1 h.2
    · exact old (Prod.mk.inj tie).1 (Prod.mk.inj tie).2 (.inl low)
  · obtain ⟨tie, b⟩ := Prod.mk.inj tie
    exact old (Prod.mk.inj tie).1 (Prod.mk.inj tie).2 (.inr ⟨b, low⟩)

/-- **What a drop is with `D` before any rank `p`**, exactly. `EntryRawPrelude.ahead_iff` is about a `D` in
`Nat` where `p` drops. -/
theorem front_iff : WellFoundedRelation.rel (TailLexLift.pair D p i sc) (TailLexLift.pair D p j sc') ↔
    Front D (fun i sc j sc' => WellFoundedRelation.rel (p i sc) (p j sc')) i sc j sc' :=
  Prod.lex_def.trans ⟨fun h => h.imp_right fun h => ⟨.inr h.1, h.2⟩,
    fun h => h.elim .inl fun h => h.1.imp_right (⟨·, h.2⟩)⟩

/-- **One more component in front**, of any rank `p` with its cases `T`. -/
theorem front_below {T : Cases} (low : Below T p) : Below (Front D T) (TailLexLift.pair D p) :=
  fun i sc j sc' h => front_iff.mpr (h.imp_right fun h => ⟨h.1, low i sc j sc' h.2⟩)

/-- **The transfer to the whole shape**: `D` drops; or `D` does not rise and `A` drops; or `D` and `A` do
not rise and `S` drops; or `D` and `S` do not rise and the old rank drops, with a drop of `q` one of `q'`. -/
theorem fronted_drops (h : Front D (Inserted A S B q q') i sc j sc') :
    WellFoundedRelation.rel (fronted D A S B q' i sc) (fronted D A S B q' j sc') :=
  front_below inserted_below i sc j sc' h

/-- **With `q'` for `q` the cases are exact** for the whole shape too. -/
theorem fronted_iff : WellFoundedRelation.rel (fronted D A S B q i sc) (fronted D A S B q j sc') ↔
    Front D (Inserted A S B q q) i sc j sc' :=
  front_iff.trans (or_congr Iff.rfl (and_congr Iff.rfl inserted_iff))

/-! ## Transitivity -/

/-- The order behind `D`, which is that of `EntryEnumNames.repaired`. -/
theorem inserted_trans : Transitive (((Nat × Nat) × Nat) × Nat) :=
  lex_trans NestedBuiltinLift.nested_trans Nat.lt_trans

/-- **The order of the whole shape**, if that of `D` is transitive. -/
theorem fronted_trans (first : Transitive δ) : Transitive (δ × ((Nat × Nat) × Nat) × Nat) :=
  lex_trans first inserted_trans

/-- The instance at a count, as in `EntryRawPrelude.ahead`. -/
theorem ahead_trans : Transitive (Nat × ((Nat × Nat) × Nat) × Nat) := fronted_trans Nat.lt_trans

/-! ## The hoist bounds, request by request -/

section Bounds
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {T : Cases}

/-- **`ScopedEntryRoute.ScopedBounds`**, if the cases hold at each request and each statement. -/
theorem scopedBounds {Q : ElabScope → RawExpr → RawExpr → Prop} {G : ElabScope → RawExpr → RawStmt → Prop}
    (low : Below T p) (request : ∀ sc e a, Q sc e a → T (.hoist a) sc (.hoist e) sc)
    (statement : ∀ sc e s, G sc e s → T (.stmt s) sc (.hoist e) sc) :
    ScopedEntryRoute.ScopedBounds Q G p :=
  ⟨fun sc e a h => low _ _ _ _ (request sc e a h), fun sc e s h => low _ _ _ _ (statement sc e s h)⟩

/-- **`BuiltinBoundsV2`**, for any relations `Q` and `G`, those of the slices among them. -/
theorem builtinBounds {Q : RawExpr → RawExpr → Prop} {G : RawExpr → RawStmt → Prop}
    (low : Below T p) (request : ∀ sc e a, Q e a → T (.hoist a) sc (.hoist e) sc)
    (statement : ∀ sc e s, G e s → T (.stmt s) sc (.hoist e) sc) : BuiltinBoundsV2 Q G p :=
  have B := scopedBounds (Q := fun _ => Q) (G := fun _ => G) low request statement
  ⟨B.request, B.statement⟩

/-- **`DecodeLexLift.DecodeBounds`**, with its guards on the scope. -/
theorem decodeBounds [FreshNames] (low : Below T p)
    (request : ∀ sc e a, DecodeLexLift.Undeclared sc "abi.decode" → DecodeRequest C e a →
      T (.hoist a) sc (.hoist e) sc)
    (statement : ∀ sc e s, DecodeLexLift.Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      T (.stmt s) sc (.hoist e) sc) : DecodeLexLift.DecodeBounds C R p :=
  ⟨fun sc e a free h => low _ _ _ _ (request sc e a free h),
    fun sc e s free h => low _ _ _ _ (statement sc e s free h)⟩

/-- **`TailAlignedRoute.AlignedTailBounds`**, if the cases hold at each request whose arguments are
aligned. -/
theorem alignedTailBounds (low : Below T p)
    (request : ∀ sc f args i, TailLexLift.TailRequest C R sc f args i → TailAlignedRoute.Placed R args i →
      T i sc (.hoist (.call f args)) sc) : TailAlignedRoute.AlignedTailBounds C R p :=
  fun sc f args i r placed => low _ _ _ _ (request sc f args i r placed)

end Bounds

/-! ## The landed definitions have the shape -/

section Instances
open DispatchReserve (Scheme value)
open EntryEnumNames (repaired spread)
open EntryRawPrelude (ahead depth)
variable {d h u : ElabScope → String → Nat} {U V : ElabScope → Scheme} {C : Contract}
  {R : RawExpr → RawExpr → Prop}

/-- **At `EntryRawPrelude.ahead`**, with the count of opened slices in front. -/
example (cases : depth d h i sc < depth d h j sc' ∨
      depth d h i sc ≤ depth d h j sc' ∧ Inserted A S B q q' i sc j sc') :
    WellFoundedRelation.rel (ahead (depth d h) (inserted A S B q') i sc)
      (ahead (depth d h) (inserted A S B q') j sc') :=
  fronted_drops (front_nat.mpr cases)

/-- **At `EntryEnumNames.repaired`**, with the count of wide calls inserted and the last component
replaced. -/
example (le : spread u i sc ≤ spread u j sc') (last : q i sc < q j sc' → q' i sc < q' j sc')
    (low : WellFoundedRelation.rel (lex (lex (value U) (value V)) q i sc)
      (lex (lex (value U) (value V)) q j sc')) :
    WellFoundedRelation.rel (repaired U (spread u) V q' i sc) (repaired U (spread u) V q' j sc') :=
  inserted_below _ _ _ _ (.old le low last)

/-- Both at once with a further component `D` in front, at the bounds of the slices. -/
example (request : ∀ sc e a, SliceRequest R e a →
      Front D (Front (depth d h) (Inserted (value U) (spread u) (value V) q q')) (.hoist a) sc (.hoist e) sc)
    (statement : ∀ sc e s, SliceGenerated R e s →
      Front D (Front (depth d h) (Inserted (value U) (spread u) (value V) q q')) (.stmt s) sc (.hoist e) sc) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R)
      (TailLexLift.pair D (ahead (depth d h) (repaired U (spread u) V q'))) :=
  builtinBounds (front_below (front_below inserted_below)) request statement

/-- **The slice route at the whole shape**, for a count `D`: the cases of `fronted_drops` at each request
that it bounds, for the scoped structural relations and those of the slices. -/
example [FreshNames] {D : Call → ElabScope → Nat} {k : DecodeKnot C} (out : OutputsWithin R k)
    (operand : ∀ sc e a, ScopedEntryRoute.ScopedRequest C sc e a →
      Front D (Inserted A S B q q') (.hoist a) sc (.hoist e) sc)
    (generated : ∀ sc e s, ScopedEntryRoute.ScopedGenerated R sc e s →
      Front D (Inserted A S B q q') (.stmt s) sc (.hoist e) sc)
    (request : ∀ sc e a, SliceRequest R e a → Front D (Inserted A S B q q') (.hoist a) sc (.hoist e) sc)
    (statement : ∀ sc e s, SliceGenerated R e s → Front D (Inserted A S B q q') (.stmt s) sc (.hoist e) sc)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (selected : f ≠ "#array") (dedicated : Conversion.dedicated f args = true) :=
  have low := front_below (D := D) (inserted_below (A := A) (S := S) (B := B) (q := q) (q' := q'))
  ScopedEntryRoute.sliceEntry_below ahead_trans (scopedBounds low operand generated)
    (builtinBounds low request statement) out f args sc st memo selected dedicated

/-- **The bounds of the decoder and of the call tail at the whole shape.** -/
example [FreshNames]
    (request : ∀ sc e a, DecodeLexLift.Undeclared sc "abi.decode" → DecodeRequest C e a →
      Front D (Inserted A S B q q') (.hoist a) sc (.hoist e) sc)
    (statement : ∀ sc e s, DecodeLexLift.Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      Front D (Inserted A S B q q') (.stmt s) sc (.hoist e) sc)
    (tail : ∀ sc f args i, TailLexLift.TailRequest C R sc f args i → TailAlignedRoute.Placed R args i →
      Front D (Inserted A S B q q') i sc (.hoist (.call f args)) sc) :
    DecodeLexLift.DecodeBounds C R (fronted D A S B q') ∧
      TailAlignedRoute.AlignedTailBounds C R (fronted D A S B q') :=
  have low := front_below inserted_below
  ⟨decodeBounds low request statement, alignedTailBounds low tail⟩

end Instances

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.fronted_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fronted_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.fronted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fronted_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.front_below' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms front_below
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.fronted_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms fronted_trans
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.scopedBounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms scopedBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.builtinBounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms builtinBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.decodeBounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decodeBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankTransfer.alignedTailBounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms alignedTailBounds

end Solidity.ElabKnotLaws.RankClosed.RankTransfer
