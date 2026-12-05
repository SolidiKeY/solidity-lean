import Solidity.Syntax.Elab.NarrowPreprocessingTraversal
import Solidity.Syntax.Elab.NarrowBounds
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-!
# Narrow preprocessing: arbitrary fresh names versus the default results

The default results `ElabCallHeight.narrowWrapNode_height` and
`ElabCallHeight.narrowPure_height` are stated at the default `FreshNames`
instance with the literal constants `10` and `11`; the arbitrary-name exports
in `ElabNarrowBounds` use `wrapOverhead`. The first lemmas restate those
exports in the default shapes (literal `10` and `11`) for every instance; at the
default instance they coincide with the default results. The default-only
node-count bound `ElabV3.narrowPure_height_of_wrap` (`22 * e.nodes`), which the
MeasureV3 byte/narrow compositions use, gets its arbitrary-instance counterpart
`narrowPure_nodes_height_any`. No existing declaration is changed.
-/

namespace Solidity.ElabNarrowCompat
open ElabCallHeight ElabNarrowBounds

/-- The overhead constant of the arbitrary-name exports is the default ten. -/
theorem wrapOverhead_eq : wrapOverhead = 10 := rfl

private theorem bindOk {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

variable [FreshNames]

/-- `narrowWrapNode_height` in its default shape, for every fresh-name instance. -/
theorem narrowWrapNode_height_any (C : Contract) (unc : Bool) (Γ : ECtx) (e out : RawExpr)
    (success : narrowWrapNode C unc Γ e = .ok out) : height out ≤ height e + 10 :=
  narrowWrapNode_height_le C unc Γ e out success

/-- `narrowPure_height` in its default shape, for every fresh-name instance. -/
theorem narrowPure_height_any (C : Contract) (unc : Bool) (Γ : ECtx) (e out : RawExpr)
    (success : narrowPure C unc Γ e = .ok out) : height out ≤ 11 * height e :=
  narrowPure_height_of_wrap_fresh C unc Γ (narrowWrapNode_height_any C unc Γ) e out success

/-- The argument-list bound with the default factor, for every fresh-name instance. -/
theorem narrowPure_heights_any (C : Contract) (unc : Bool) (Γ : ECtx)
    (es outs : List RawExpr) (success : es.mapM (narrowPure C unc Γ) = .ok outs) :
    heights outs ≤ 11 * heights es :=
  narrowPure_heights_le C unc Γ es outs success

/-- `ElabV3.narrowPure_height_of_wrap` (twenty-two height units per source node)
for every fresh-name instance, with the wrapper bound discharged. -/
theorem narrowPure_nodes_height_any (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ 22 * e.nodes := by
  have hw := narrowWrapNode_height_any C unc Γ
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr)
      (hb : narrowPure C unc Γ a = .ok b) := narrowPure_nodes_height_any C unc Γ a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  case num n | name x | bool b | env k | tuple args | assign l r | opAssign op l r =>
    first
      | rw [num] at h
      | rw [name] at h
      | rw [bool] at h
      | rw [env] at h
      | rw [tuple] at h
      | rw [assign] at h
      | rw [opAssign] at h
    cases h
    apply Nat.le_trans (ElabV3.height_nodes _) ?_
    omega
  case binop op a b =>
    rw [narrowPure_binop] at h
    obtain ⟨a', ea, h⟩ := bindOk h
    obtain ⟨b', eb, h⟩ := bindOk h
    have ha := ih a (by omega) a' ea
    have hb := ih b (by omega) b' eb
    have hn := hw _ _ h
    simp only [height, RawExpr.nodes] at hn ⊢
    omega
  case unop op a =>
    rw [narrowPure_unop] at h
    obtain ⟨a', ea, h⟩ := bindOk h
    have ha := ih a (by omega) a' ea
    have hn := hw _ _ h
    simp only [height, RawExpr.nodes] at hn ⊢
    omega
  case index a b =>
    rw [narrowPure_index] at h
    extract_lets finish at h
    have hfinish (u : PUnit) (hr : finish u = .ok out) :
        height out ≤ 22 * (RawExpr.index a b).nodes := by
      dsimp only [finish] at hr
      obtain ⟨a', ea, hr⟩ := bindOk hr
      obtain ⟨b', eb, hr⟩ := bindOk hr
      have ha := ih a (by omega) a' ea
      have hb := ih b (by omega) b' eb
      cases hr
      simp only [height, RawExpr.nodes]
      omega
    repeat' first
      | exact hfinish PUnit.unit h
      | simp only [pure_bind] at h
      | split at h
      | (obtain ⟨u, _, h⟩ := bindOk h; exact hfinish u h)
      | cases h
  case call f args | named f ns args =>
    first | rw [narrowPure_call] at h | rw [narrowPure_named] at h
    obtain ⟨outs, hs, h⟩ := bindOk h
    have hm := ElabV3.mapM_height_limit (narrowPure C unc Γ) args outs
      (22 * RawExpr.nodesList args) (by
        intro a ha b hb
        have hn := RawExpr.nodes_lt_of_mem ha
        have hi := ih a (by omega) b hb
        omega) hs
    have hc := ElabV3.call_cost_le f
    cases h
    simp only [height, RawExpr.nodes]
    omega
  all_goals
    first
      | rw [narrowPure_field] at h
      | rw [narrowPure_ternary] at h
      | rw [narrowPure_incDec] at h
      | rw [narrowPure_newArr] at h
      | rw [narrowPure_modular] at h
    repeat' (obtain ⟨b, eb, h⟩ := bindOk h; have hn := ih _ (by omega) b eb)
    cases h
    simp only [height, RawExpr.nodes]
    omega
termination_by e.nodes
decreasing_by assumption

end Solidity.ElabNarrowCompat
