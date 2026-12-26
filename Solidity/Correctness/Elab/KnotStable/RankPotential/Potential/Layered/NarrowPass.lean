import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.NarrowNode
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Congr

/-! `narrowPure`, the last pass, is a `Pass` of factor 7 (`narrowPure_pass`). A potential in
`Nat` has no such room: `narrow_conflict` excludes a transitive output relation that admits this pass. Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N P : Nat}

/-- A node over operands that a pass left, itself rewritten. -/
private theorem Wrap.pass {e m out : RawExpr} (w : Wrap C 6 m out)
    (h : ∀ N, nest e ≤ N → nest m ≤ N ∧ layer C N m + 6 ≤ 7 * layer C N e ∨ nest m < N)
    (k : codec m ≤ codec e) :
    Pass C 7 e out := by
  intro N low
  rcases h N low with ⟨hm, hl⟩ | hm
  · have := w.1; have := w.2 N hm; omega
  · have := w.1; have := w.2 (N - 1) (by omega)
    have : nest out < N := by omega
    rw [layer_low this]; omega

variable [FreshNames]

/-- **Narrowing** nests nothing deeper and multiplies the weight at the deepest level by at most 7. -/
theorem narrowPure_pass (C : Contract) (unc : Bool) (Γ : ECtx) (e out : RawExpr)
    (h : narrowPure C unc Γ e = .ok out) : Pass C 7 e out := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :
      Pass C 7 a b := narrowPure_pass C unc Γ a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  case num | name | bool | env | tuple | assign | opAssign =>
    first
      | rw [num] at h | rw [name] at h | rw [bool] at h | rw [env] at h | rw [tuple] at h
      | rw [assign] at h | rw [opAssign] at h
    cases h
    intro N low
    exact ⟨low, Nat.le_refl _, by omega⟩
  case index a b =>
    have h : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ b))) = .ok out := by
      rw [narrowPure_index] at h
      split at h
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok h; exact h
        · simpa only [pure_bind] using h
      · simpa only [pure_bind] using h
    obtain ⟨a', ha, h⟩ := bind_ok h
    obtain ⟨b', hb, h⟩ := bind_ok h
    cases h
    exact (ih a (by omega) a' ha).index (by decide) (ih b (by omega) b' hb)
  case binop op a b =>
    rw [narrowPure_binop] at h
    obtain ⟨a', ha, h⟩ := bind_ok h
    obtain ⟨b', hb, h⟩ := bind_ok h
    have ca := (ih a (by omega) a' ha).codecs_le
    have cb := (ih b (by omega) b' hb).codecs_le
    refine (binop_wrap unc Γ op a' b' out h).pass (fun N low => ?_) (by simp only [codec_eqs]; omega)
    simp only [nest] at low
    have la := (ih a (by omega) a' ha).at (N := N) (by omega)
    have lb := (ih b (by omega) b' hb).at (N := N) (by omega)
    have real : outer op b' = true → outer op b = true := by
      intro r
      cases op <;> first | rfl | cases r | skip
      cases b <;> first | rfl | skip
      rw [num] at hb; cases hb; exact r
    have := layer_facts C N a'
    have := layer_facts C N b'
    clear ih ha hb h
    rw [show nest (.binop op a' b') = (if outer op b' then 1 else 0) + max (nest a') (nest b') by rw [nest]]
    cases r' : outer op b' <;> cases r : outer op b <;>
      simp only [r, r', layer, gate, Bool.false_eq_true, if_false, if_true, true_implies] at * <;>
      by_cases d : op = .div <;> (try simp only [d, if_true, if_false]) <;> repeat' split
    all_goals omega
  case unop op a =>
    rw [narrowPure_unop] at h
    obtain ⟨a', ha, h⟩ := bind_ok h
    refine (unop_wrap unc Γ op a' out h).pass (fun N low => ?_)
      (by simpa only [codec_eqs] using (ih a (by omega) a' ha).codecs_le)
    simp only [nest] at low
    have la := (ih a (by omega) a' ha).at (N := N) (by omega)
    have := layer_facts C N a'
    weigh
  case field a f | incDec op a | newArr T a =>
    first | rw [narrowPure_field] at h | rw [narrowPure_incDec] at h | rw [narrowPure_newArr] at h
    obtain ⟨a', ha, h⟩ := bind_ok h
    cases h
    have ha := ih a (by omega) a' ha
    first
      | exact ha.field (by decide) _ | exact ha.incDec (by decide) _ | exact ha.newArr (by decide) _
  case ternary c a b | modular op c a b =>
    first | rw [narrowPure_ternary] at h | rw [narrowPure_modular] at h
    obtain ⟨c', hc, h⟩ := bind_ok h
    obtain ⟨a', ha, h⟩ := bind_ok h
    obtain ⟨b', hb, h⟩ := bind_ok h
    cases h
    have hc := ih c (by omega) c' hc
    have ha := ih a (by omega) a' ha
    have hb := ih b (by omega) b' hb
    first | exact hc.ternary (by decide) ha hb | exact hc.modular (by decide) ha hb _
  case call f args | named f ns args =>
    first | rw [narrowPure_call] at h | rw [narrowPure_named] at h
    obtain ⟨outs, hs, h⟩ := bind_ok h
    cases h
    have l : Args C 7 args outs := pass_list args outs (fun a ha b hb =>
      ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b hb) hs
    first | exact l.call (by decide) f | exact l.named (by decide) f ns
termination_by e.nodes
decreasing_by assumption
end Solidity.ElabKnotLaws.RankPotential
