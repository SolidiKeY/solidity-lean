import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude

/-!
# Strict drops of a rank with inserted and replaced components

The base rank is `lex (lex A B) q`, where `lex` is `TailLexLift.pair`. `inserted D A E B q'` has `D` in
front, `E` between `A` and `B`, and `q'` for `q`. The components are arbitrary functions of the call and
the scope, each in its own type with a well-founded relation. The parent `j` is at `sc'` and the child
`i` at `sc`; no theorem relates the scopes. `Low p i sc j sc'` is the strict drop, `Stays` a drop or a tie.

* **The transfer** (`inserted_iff`): a strict drop of the base rank is one of the changed rank exactly
  if `D` stays; `E` stays where `D` and `A` tie; and `q'` drops where the four before it tie.
  `inserted_of_first`, `inserted_of_second` and `inserted_of_last` have the condition by the component
  that decides the base drop.
* **One change**: `front_iff` (`D`, before any rank), `between_only_iff` (`E`) and `last_iff` (`q'`)
  follow from `inserted_iff`; `between_iff` has `E` and `q'` without `D`. The examples after them have
  `EntryRawPrelude.ahead_iff` and `EntryEnumNames.insert` as cases.
* **Its own drops**: a drop of `D` is always one of the changed rank (`inserted_of_front`); one of `E`
  exactly if `D` stays and `A` stays where `D` ties (`inserted_of_between`); one of `q'` exactly if each
  earlier component stays where those before it tie (`inserted_of_replaced`).
* **`D` added to `A`** (`added`, both in `Nat`): where neither `D` nor `A` rises, the sum drops exactly
  where `inserted` does (`added_iff_inserted`), so all of the above carries over. For a base drop with
  `D` not rising, `added_iff` has the same conditions on `E` and `q'`. That premise is necessary where
  `A` ties (`added_needs`). Where `A` drops, `D` may rise: if the sum still drops nothing more is asked,
  and if it ties the later components decide (`added_iff_lex`).
* **In `Nat`**: `inserted_nat_iff` spells the order out with `<` and `=`, for `omega`.
* **Decidable**: `insertedDecidable` and `addedDecidable`, for components whose orders are decidable and,
  for each but the last, whose equality is decidable too.

Nothing is claimed of a concrete component, no final rank is chosen, transitivity is not treated, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RankInsert
open ElabV2
open TailLexLift renaming pair → lex
open StatementLexLift (Stays stays_nat_iff)

variable {α β γ δ ε ζ : Type} [WellFoundedRelation α] [WellFoundedRelation β] [WellFoundedRelation γ]
  [WellFoundedRelation δ] [WellFoundedRelation ε] [WellFoundedRelation ζ]
  {A : Call → ElabScope → α} {B : Call → ElabScope → β} {q : Call → ElabScope → γ}
  {D : Call → ElabScope → δ} {E : Call → ElabScope → ε} {q' : Call → ElabScope → ζ}
  {i j : Call} {sc sc' : ElabScope}

/-! ## The order -/

/-- `p` drops strictly from the parent `j` at `sc'` to the child `i` at `sc`. -/
abbrev Low (p : Call → ElabScope → α) (i : Call) (sc : ElabScope) (j : Call) (sc' : ElabScope) : Prop :=
  WellFoundedRelation.rel (p i sc) (p j sc')

/-- **The changed rank**: `D` in front, `E` between `A` and `B`, and `q'` last. -/
abbrev inserted (D : Call → ElabScope → δ) (A : Call → ElabScope → α) (E : Call → ElabScope → ε)
    (B : Call → ElabScope → β) (q' : Call → ElabScope → ζ) :
    Call → ElabScope → δ × ((α × ε) × β) × ζ :=
  lex D (lex (lex (lex A E) B) q')

/-- The landed repairs, one before the other, have this shape. -/
example (S P : ElabScope → DispatchReserve.Scheme) (D E q : Call → ElabScope → Nat) :
    EntryRawPrelude.ahead D (EntryEnumNames.repaired S E P q) =
      inserted D (DispatchReserve.value S) E (DispatchReserve.value P) q := rfl

private theorem not_low {x y : α} (h : x = y) : ¬ WellFoundedRelation.rel x y :=
  h ▸ WellFoundedRelation.wf.induction (C := fun x => ¬ WellFoundedRelation.rel x x) x
    fun x ih low => ih x low low

/-- A pair drops exactly if its first component stays and, where that ties, the second drops. -/
theorem pair_iff : Low (lex A B) i sc j sc' ↔
    Stays A i sc (A j sc') ∧ (A i sc = A j sc' → Low B i sc j sc') := by
  refine Prod.lex_def.trans ⟨?_, fun ⟨stays, low⟩ => stays.imp_right fun tie => ⟨tie, low tie⟩⟩
  rintro (low | ⟨tie, low⟩)
  · exact ⟨.inl low, fun tie => (not_low tie low).elim⟩
  · exact ⟨.inr tie, fun _ => low⟩

/-- The same for a pair that stays. -/
theorem pair_stays_iff : Stays (lex A B) i sc (lex A B j sc') ↔
    Stays A i sc (A j sc') ∧ (A i sc = A j sc' → Stays B i sc (B j sc')) := by
  constructor
  · rintro (low | tie)
    · exact (pair_iff.mp low).imp_right fun low tie => .inl (low tie)
    · exact ⟨.inr (Prod.mk.inj tie).1, fun _ => .inr (Prod.mk.inj tie).2⟩
  · rintro ⟨low | tie, stays⟩
    · exact .inl (Prod.lex_def.mpr (.inl low))
    · exact (stays tie).imp (fun low => Prod.lex_def.mpr (.inr ⟨tie, low⟩)) fun tie' => Prod.ext tie tie'

/-- **The order of the changed rank**: each component stays where all before it tie, and the last drops
where all before it tie. -/
theorem inserted_lex : Low (inserted D A E B q') i sc j sc' ↔
    Stays D i sc (D j sc') ∧ (D i sc = D j sc' →
      Stays A i sc (A j sc') ∧ (A i sc = A j sc' →
        Stays E i sc (E j sc') ∧ (E i sc = E j sc' →
          Stays B i sc (B j sc') ∧ (B i sc = B j sc' → Low q' i sc j sc')))) := by
  simp only [inserted, pair_iff (B := lex _ _), pair_iff (B := q'), pair_stays_iff, Prod.mk.injEq,
    and_assoc, and_imp]
  grind

/-! ## The transfer of a drop of the base rank -/

/-- **The exact transfer.** A strict drop of the base rank is one of the changed rank just where `D`
stays, `E` stays if `D` and `A` tie, and `q'` drops if all before it tie. -/
theorem inserted_iff (low : Low (lex (lex A B) q) i sc j sc') :
    Low (inserted D A E B q') i sc j sc' ↔
      Stays D i sc (D j sc') ∧ (D i sc = D j sc' → A i sc = A j sc' →
        Stays E i sc (E j sc') ∧ (E i sc = E j sc' → B i sc = B j sc' → Low q' i sc j sc')) := by
  have ⟨stays, _⟩ := pair_iff.mp low
  have ⟨first, second⟩ := pair_stays_iff.mp stays
  rw [inserted_lex]
  grind

/-- Where `A` decides the base drop, only `D` is asked to stay. -/
theorem inserted_of_first (low : Low A i sc j sc') :
    Low (inserted D A E B q') i sc j sc' ↔ Stays D i sc (D j sc') := by
  rw [inserted_iff (q := q') (Prod.lex_def.mpr (.inl (Prod.lex_def.mpr (.inl low))))]
  exact and_iff_left fun _ tie => (not_low tie low).elim

/-- Where `B` decides it, `E` is also asked to stay, if `D` ties. -/
theorem inserted_of_second (tie : A i sc = A j sc') (low : Low B i sc j sc') :
    Low (inserted D A E B q') i sc j sc' ↔
      Stays D i sc (D j sc') ∧ (D i sc = D j sc' → Stays E i sc (E j sc')) := by
  rw [inserted_iff (q := q') (Prod.lex_def.mpr (.inl (Prod.lex_def.mpr (.inr ⟨tie, low⟩))))]
  have := fun tie => not_low tie low
  grind

/-- Where `q` decides it, `q'` is asked to drop if `D` and `E` tie. -/
theorem inserted_of_last (tie : A i sc = A j sc') (tie' : B i sc = B j sc') (low : Low q i sc j sc') :
    Low (inserted D A E B q') i sc j sc' ↔
      Stays D i sc (D j sc') ∧ (D i sc = D j sc' →
        Stays E i sc (E j sc') ∧ (E i sc = E j sc' → Low q' i sc j sc')) := by
  rw [inserted_iff (Prod.lex_def.mpr (.inr ⟨Prod.ext tie tie', low⟩))]
  grind

/-! ## One change at a time -/

private abbrev none : Call → ElabScope → Nat := fun _ _ => 0

/-- **Only `D`**, before a rank `A` of any shape: the transfer at constant `E`, `B` and `q`. -/
theorem front_iff (low : Low A i sc j sc') : Low (lex D A) i sc j sc' ↔ Stays D i sc (D j sc') := by
  rw [← inserted_of_first (E := none) (B := none) (q' := none) low, inserted_lex, pair_iff]
  have := fun tie => not_low tie low
  have : Stays A i sc (A j sc') := .inl low
  grind

/-- **Only `E` and `q'`**: the transfer at a constant `D`. -/
theorem between_iff (low : Low (lex (lex A B) q) i sc j sc') :
    Low (lex (lex (lex A E) B) q') i sc j sc' ↔ (A i sc = A j sc' →
      Stays E i sc (E j sc') ∧ (E i sc = E j sc' → B i sc = B j sc' → Low q' i sc j sc')) := by
  have := inserted_iff (D := none) (E := E) (q' := q') low
  rw [pair_iff] at this
  simpa [Stays] using this

/-- **Only `E`**: it stays where `A` ties. -/
theorem between_only_iff (low : Low (lex (lex A B) q) i sc j sc') :
    Low (lex (lex (lex A E) B) q) i sc j sc' ↔ (A i sc = A j sc' → Stays E i sc (E j sc')) :=
  (between_iff low).trans ⟨fun h tie => (h tie).1, fun h tie =>
    ⟨h tie, fun _ tie' => (pair_iff.mp low).2 (Prod.ext tie tie')⟩⟩

/-- **Only `q'`**: the transfer at constant `D` and `E`. -/
theorem last_iff (low : Low (lex (lex A B) q) i sc j sc') :
    Low (lex (lex A B) q') i sc j sc' ↔
      (A i sc = A j sc' → B i sc = B j sc' → Low q' i sc j sc') := by
  have := between_iff (E := none) (q' := q') low
  rw [pair_iff, pair_stays_iff, pair_stays_iff] at this
  rw [pair_iff, pair_stays_iff]
  simpa [Stays] using this

/-- `EntryRawPrelude.ahead_iff` is `front_iff` for `D` in `Nat`. -/
example {D : Call → ElabScope → Nat} (low : Low A i sc j sc') :
    Low (EntryRawPrelude.ahead D A) i sc j sc' ↔ D i sc ≤ D j sc' :=
  (front_iff low).trans stays_nat_iff

/-- `EntryEnumNames.insert` is one direction of `between_only_iff`. -/
example {A P D q : Call → ElabScope → Nat} (old : Low (lex (lex A P) q) i sc j sc')
    (keep : A i sc < A j sc' ∨ D i sc ≤ D j sc') :
    Low (lex (lex (lex A D) P) q) i sc j sc' :=
  (between_only_iff old).mpr fun tie => stays_nat_iff.mpr (keep.resolve_left (by omega))

/-! ## The drops of the new components -/

/-- **A drop of `D`** is one of the changed rank, whatever the others do. -/
theorem inserted_of_front (low : Low D i sc j sc') : Low (inserted D A E B q') i sc j sc' :=
  Prod.lex_def.mpr (.inl low)

/-- **A drop of `E`** is one of the changed rank just where `D` stays, and `A` stays if `D` ties. -/
theorem inserted_of_between (low : Low E i sc j sc') : Low (inserted D A E B q') i sc j sc' ↔
    Stays D i sc (D j sc') ∧ (D i sc = D j sc' → Stays A i sc (A j sc')) := by
  have := fun tie => not_low tie low
  have : Stays E i sc (E j sc') := .inl low
  rw [inserted_lex]
  grind

/-- **A drop of `q'`** is one of the changed rank just where each earlier component stays if those before
it tie. -/
theorem inserted_of_replaced (low : Low q' i sc j sc') : Low (inserted D A E B q') i sc j sc' ↔
    Stays D i sc (D j sc') ∧ (D i sc = D j sc' →
      Stays A i sc (A j sc') ∧ (A i sc = A j sc' →
        Stays E i sc (E j sc') ∧ (E i sc = E j sc' → Stays B i sc (B j sc')))) := by
  rw [inserted_lex]
  grind

/-! ## Added to the leading component -/

section Added
variable {A D : Call → ElabScope → Nat}

/-- **The variant**: `D` is added to `A`, with `E` and `q'` as before. -/
abbrev added (D A : Call → ElabScope → Nat) (E : Call → ElabScope → ε) (B : Call → ElabScope → β)
    (q' : Call → ElabScope → ζ) : Call → ElabScope → ((Nat × ε) × β) × ζ :=
  lex (lex (lex (fun i sc => A i sc + D i sc) E) B) q'

/-- Its order, without a premise. -/
theorem added_iff_lex : Low (added D A E B q') i sc j sc' ↔
    A i sc + D i sc ≤ A j sc' + D j sc' ∧ (A i sc + D i sc = A j sc' + D j sc' →
      Stays E i sc (E j sc') ∧ (E i sc = E j sc' →
        Stays B i sc (B j sc') ∧ (B i sc = B j sc' → Low q' i sc j sc'))) := by
  simp only [added, pair_iff (B := q'), pair_stays_iff, stays_nat_iff, Prod.mk.injEq, and_assoc, and_imp]
  grind

/-- **Where neither `D` nor `A` rises, the sum drops exactly where the rank with `D` in front does.** -/
theorem added_iff_inserted (new : D i sc ≤ D j sc') (old : A i sc ≤ A j sc') :
    Low (added D A E B q') i sc j sc' ↔ Low (inserted D A E B q') i sc j sc' := by
  rw [added_iff_lex, inserted_lex, stays_nat_iff, stays_nat_iff]
  have : A i sc + D i sc = A j sc' + D j sc' ↔ D i sc = D j sc' ∧ A i sc = A j sc' := by omega
  simp only [this, Nat.add_le_add old new, new, old, true_and, and_imp]

/-- **The transfer to the sum**, for a `D` that does not rise. -/
theorem added_iff (new : D i sc ≤ D j sc') (low : Low (lex (lex A B) q) i sc j sc') :
    Low (added D A E B q') i sc j sc' ↔ (D i sc = D j sc' → A i sc = A j sc' →
      Stays E i sc (E j sc') ∧ (E i sc = E j sc' → B i sc = B j sc' → Low q' i sc j sc')) :=
  (added_iff_inserted new (stays_nat_iff.mp (pair_stays_iff.mp (pair_iff.mp low).1).1)).trans <|
    (inserted_iff low).trans (and_iff_right (stays_nat_iff.mpr new))

/-- **The premise is needed where `A` ties.** -/
theorem added_needs (tie : A i sc = A j sc') (low : Low (added D A E B q') i sc j sc') :
    D i sc ≤ D j sc' := by have := (added_iff_lex.mp low).1; omega

/-- **A drop of `D`** is one of the sum where `A` does not rise. -/
theorem added_of_front (low : D i sc < D j sc') (old : A i sc ≤ A j sc') :
    Low (added D A E B q') i sc j sc' :=
  (added_iff_inserted (Nat.le_of_lt low) old).mpr (inserted_of_front low)

/-- `EntryRawPrelude.Drops.added` is a case of `added_iff`: one scope, no `E`, the same `q`. -/
example {B q : Call → ElabScope → Nat} (new : D i sc ≤ D j sc)
    (low : SliceRawBoundsReserved.Drops A B q sc i j) :
    SliceRawBoundsReserved.Drops (fun i sc => A i sc + D i sc) B q sc i j := by
  have order {A : Call → ElabScope → Nat} : Low (lex (lex A B) q) i sc j sc ↔
      SliceRawBoundsReserved.Drops A B q sc i j := by
    rw [pair_iff, pair_stays_iff, stays_nat_iff, stays_nat_iff, Prod.mk.injEq]
    change _ ∧ (_ → q i sc < q j sc) ↔ _
    dsimp only [SliceRawBoundsReserved.Drops]; omega
  have old := order.mpr low
  have := (added_iff (E := none) (q' := q) new old).mpr fun _ tie =>
    ⟨.inr rfl, fun _ tie' => (pair_iff.mp old).2 (Prod.ext tie tie')⟩
  rw [added_iff_lex] at this
  refine order.mp (pair_iff.mpr ?_)
  rw [pair_stays_iff, stays_nat_iff, Prod.mk.injEq]
  grind

end Added

/-! ## In `Nat`, and decidable -/

/-- **The changed rank in `Nat`**, with every tie written out. -/
theorem inserted_nat_iff {D A E B q' : Call → ElabScope → Nat} :
    Low (inserted D A E B q') i sc j sc' ↔ D i sc < D j sc' ∨ D i sc = D j sc' ∧
      (A i sc < A j sc' ∨ A i sc = A j sc' ∧ (E i sc < E j sc' ∨ E i sc = E j sc' ∧
        (B i sc < B j sc' ∨ B i sc = B j sc' ∧ q' i sc < q' j sc'))) := by
  simp only [inserted_lex, stays_nat_iff]
  change (_ ∧ (_ → _ ∧ (_ → _ ∧ (_ → _ ∧ (_ → q' i sc < q' j sc'))))) ↔ _
  omega

section Decidable
variable [DecidableEq δ] [DecidableEq α] [DecidableEq ε] [DecidableEq β]
  [DecidableRel (WellFoundedRelation.rel (α := δ))] [DecidableRel (WellFoundedRelation.rel (α := α))]
  [DecidableRel (WellFoundedRelation.rel (α := ε))] [DecidableRel (WellFoundedRelation.rel (α := β))]
  [DecidableRel (WellFoundedRelation.rel (α := ζ))]

/-- **The order of `inserted` is decidable** if the orders of all five components are and equality is
decidable in the first four (`D`, `A`, `E` and `B`). Instance search for all five components at once exceeds its size limit,
so a user supplies this with `letI`. -/
abbrev insertedDecidable : DecidableRel (WellFoundedRelation.rel (α := δ × ((α × ε) × β) × ζ)) :=
  letI : DecidableRel (WellFoundedRelation.rel (α := ((α × ε) × β) × ζ)) := inferInstance
  inferInstance

/-- **The order of `added` is decidable** if the orders of `E`, `B` and `q'` are and equality is decidable
in `E` and `B`; the sum is in `Nat`. -/
abbrev addedDecidable : DecidableRel (WellFoundedRelation.rel (α := ((Nat × ε) × β) × ζ)) :=
  inferInstance

/-- Components in `Nat` need no premise. -/
example : DecidableRel (WellFoundedRelation.rel (α := Nat × ((Nat × Nat) × Nat) × Nat)) :=
  insertedDecidable
end Decidable

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.inserted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.front_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms front_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.between_only_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms between_only_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.last_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.inserted_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_of_between
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.inserted_of_replaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_of_replaced
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.added_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms added_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.inserted_nat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_nat_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.insertedDecidable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms insertedDecidable
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.inserted_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_of_second
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.inserted_of_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_of_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.inserted_of_front' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_of_front
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.added_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms added_needs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.added_of_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms added_of_front
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RankInsert.addedDecidable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms addedDecidable
end Solidity.ElabKnotLaws.RankClosed.RankInsert
