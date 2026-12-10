import Solidity.Syntax.Elab.NarrowPreprocessingTraversal
import Solidity.Syntax.Elab.NarrowBounds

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
`narrowPure_nodes_height_any`, proved here without importing MeasureV3. No existing declaration is changed.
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

private theorem costLe (f : String) : cost f ≤ 9 := by
  unfold cost
  split <;> first | decide | (split <;> decide)

private theorem heightsLimit {α : Type} (F : α → Except String RawExpr)
    (args : List α) (out : List RawExpr) (n : Nat)
    (hf : ∀ a, a ∈ args → ∀ b, F a = .ok b → height b ≤ n)
    (h : args.mapM F = .ok out) : heights out ≤ n := by
  induction args generalizing out with
  | nil => cases h; exact Nat.zero_le _
  | cons a args ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bindOk h
    obtain ⟨bs, hs, h⟩ := bindOk h
    cases h
    have := hf a (List.mem_cons_self ..) b hb
    have := ih bs (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y hy) hs
    simp only [heights]
    omega

private theorem heightsNodes (args : List RawExpr)
    (h : ∀ a ∈ args, height a ≤ 12 * a.nodes) :
    heights args ≤ 12 * RawExpr.nodesList args := by
  induction args with
  | nil => simp [heights, RawExpr.nodesList]
  | cons a args ih =>
    have ha := h a (List.mem_cons_self ..)
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [heights, RawExpr.nodesList]
    omega

/-- Static weighted height is at most twelve per source node. -/
private theorem heightNodes (e : RawExpr) : height e ≤ 12 * e.nodes := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) := heightNodes a
  have hs (args : List RawExpr) (ha : RawExpr.nodesList args < e.nodes) :
      heights args ≤ 12 * RawExpr.nodesList args :=
    heightsNodes args (fun a hm => ih a (by have := RawExpr.nodes_lt_of_mem hm; omega))
  cases e <;> simp only [height, RawExpr.nodes] at *
  all_goals try omega
  case field a f | unop op a | incDec op a | newArr T a =>
    have := ih a (by omega)
    omega
  case index a b | binop op a b | assign a b | opAssign op a b =>
    have := ih a (by omega)
    have := ih b (by omega)
    omega
  case ternary a b c | modular op a b c =>
    have := ih a (by omega)
    have := ih b (by omega)
    have := ih c (by omega)
    omega
  case call f args | named f ns args =>
    have := hs args (by omega)
    have := costLe f
    omega
  case tuple args =>
    have := hs args (by omega)
    omega
termination_by e.nodes
decreasing_by assumption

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
    apply Nat.le_trans (heightNodes _) ?_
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
    have hm := heightsLimit (narrowPure C unc Γ) args outs
      (22 * RawExpr.nodesList args) (by
        intro a ha b hb
        have hn := RawExpr.nodes_lt_of_mem ha
        have hi := ih a (by omega) b hb
        omega) hs
    have hc := costLe f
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
