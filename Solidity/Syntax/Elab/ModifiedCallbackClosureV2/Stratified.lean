import Solidity.Syntax.Elab.MeasureV2

/-!
# Closing a functional level by level

`Stratified.close level F` is a fixed point of `F : Knot ι β → Knot ι β`
(`close_eq`) under one premise on `F` alone (`Steps`): at a query, `F` refines
when the knot agrees exactly at lower levels and refines at the same level.  At
each level it is the least fixed point over the lower ones, in the order whose
bottom is the refusal `diverged`; no rank of the queries inside a level is
needed.  A run whose recursion does not return is that refusal, so the equation
does not say that `F`'s recursion terminates.
-/

namespace Solidity.Stratified

open ElabV2 Lean.Order

variable {ι : Type} {β : ι → Type} {α : Type}

/-- The refusal of a run whose recursion at its own level does not return. -/
def diverged : String := "internal: the elaboration of this construct does not terminate"

/-- `y` is `x`, or `x` is the divergence refusal. -/
def Below {γ : Type} (x y : Except String γ) : Prop := x = .error diverged ∨ x = y

theorem Below.antisymm {γ : Type} {x y : Except String γ} (h : Below x y) (h' : Below y x) :
    x = y := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact h.trans h'.symm
    · exact h'.symm
  · exact h

/-- Complete runs in a scope: from every state and memo. -/
abbrev Run (β : ι → Type) (i : ι) := (st : ECtx × Nat) → (m : CallMemo) →
  FlatOrder (α := Except String ((β i × (ECtx × Nat)) × CallMemo)) (.error diverged)

/-- The premise on a functional: exact agreement below a query's level and
refinement at it give refinement of the query. -/
def Steps [WellFoundedRelation α] (level : ι → ElabScope → α) (F : Knot ι β → Knot ι β) : Prop :=
  ∀ (K K' : Knot ι β) (i : ι) (sc : ElabScope),
    (∀ j sc', WellFoundedRelation.rel (level j sc') (level i sc) → K j sc' = K' j sc') →
    (∀ j sc', level j sc' = level i sc → ∀ st m, Below (K j sc' st m) (K' j sc' st m)) →
    ∀ st m, Below (F K i sc st m) (F K' i sc st m)

variable [WellFoundedRelation α] (level : ι → ElabScope → α) (F : Knot ι β → Knot ι β)

open Classical in
/-- The knot of `X` over the entries `low` already closed below level `a`. -/
noncomputable def over (a : α)
    (low : (i : ι) → (sc : ElabScope) → WellFoundedRelation.rel (level i sc) a → Run β i)
    (X : (i : ι) → ElabScope → Run β i) : Knot ι β :=
  fun i sc => if h : WellFoundedRelation.rel (level i sc) a then low i sc h else X i sc

open Classical in
/-- One pass at level `a`; the other levels are not read. -/
noncomputable def pass (a : α)
    (low : (i : ι) → (sc : ElabScope) → WellFoundedRelation.rel (level i sc) a → Run β i)
    (X : (i : ι) → ElabScope → Run β i) : (i : ι) → ElabScope → Run β i :=
  fun i sc st m => if level i sc = a then F (over level a low X) i sc st m else .error diverged

variable {level F}

theorem Below.of_rel {γ : Type} {x y : Except String γ}
    (h : FlatOrder.rel (b := (.error diverged : Except String γ)) x y) : Below x y := by
  cases h with
  | bot => exact .inl rfl
  | refl => exact .inr rfl

theorem irrefl (a : α) : ¬WellFoundedRelation.rel a a :=
  fun h => (WellFoundedRelation.wf.apply a).rec (motive := fun x _ => ¬WellFoundedRelation.rel x x)
    (fun x _ ih h => ih x h h) h

theorem pass_monotone (hF : Steps level F) (a : α)
    (low : (i : ι) → (sc : ElabScope) → WellFoundedRelation.rel (level i sc) a → Run β i) :
    monotone (pass level F a low) := by
  intro X Y h i sc st m
  unfold pass
  split
  · next he =>
    have := hF (over level a low X) (over level a low Y) i sc
      (fun j sc' hj => by unfold over; rw [he] at hj; rw [dif_pos hj, dif_pos hj])
      (fun j sc' hj st m => by
        have hn : ¬WellFoundedRelation.rel (level j sc') a := by rw [hj, he]; exact irrefl a
        unfold over
        rw [dif_neg hn, dif_neg hn]
        exact .of_rel (h j sc' st m)) st m
    rcases this with h | h
    · rw [h]; exact .bot
    · rw [h]; exact .refl
  · exact .refl

/-- The closed runs, by recursion on the level. -/
noncomputable def runs (hF : Steps level F) (a : α) : (i : ι) → ElabScope → Run β i :=
  Lean.Order.fix (pass level F a fun i sc _ => runs hF (level i sc) i sc)
    (pass_monotone hF a _)
termination_by a
decreasing_by all_goals assumption

theorem runs_eq (hF : Steps level F) (a : α) :
    runs hF a = pass level F a (fun i sc _ => runs hF (level i sc) i sc) (runs hF a) := by
  have e : runs hF a = Lean.Order.fix (pass level F a fun i sc _ => runs hF (level i sc) i sc)
      (pass_monotone hF a _) := by rw [runs]
  exact e.trans ((Lean.Order.fix_eq _).trans (by rw [← e]))

/-- **The closed knot** of a functional that steps along `level`. -/
noncomputable def close (hF : Steps level F) : Knot ι β := fun i sc => runs hF (level i sc) i sc

/-- **The closure equation**, for every entry, scope, state and memo. -/
theorem close_eq (hF : Steps level F) : close hF = F (close hF) := by
  funext i sc st m
  have e : close hF i sc st m = F (over level (level i sc) (fun i sc _ => close hF i sc)
      (runs hF (level i sc))) i sc st m := by
    exact (congrFun (congrFun (congrFun (congrFun (runs_eq hF (level i sc)) i) sc) st) m).trans
      (if_pos rfl)
  rw [e]
  have same (j : ι) (sc' : ElabScope)
      (h : WellFoundedRelation.rel (level j sc') (level i sc) ∨ level j sc' = level i sc) :
      over level (level i sc) (fun i sc _ => close hF i sc) (runs hF (level i sc)) j sc' =
        close hF j sc' := by
    unfold over
    split
    · rfl
    · next hn =>
      have h := h.resolve_left hn
      unfold close
      rw [h]
  exact Below.antisymm
    (hF _ _ i sc (fun j sc' h => same j sc' (.inl h))
      (fun j sc' h st m => .inr (by rw [same j sc' (.inr h)])) st m)
    (hF _ _ i sc (fun j sc' h => (same j sc' (.inl h)).symm)
      (fun j sc' h st m => .inr (by rw [same j sc' (.inr h)])) st m)

end Solidity.Stratified
