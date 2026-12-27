import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Named
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-! The parts of `fnPure`, the second pass: receivers and fields.
Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N P : Nat} [FreshNames]

omit [FreshNames] in
/-- A numeric literal satisfies `Pass C 1` from any input expression. -/
theorem num_pass (e : RawExpr) (k : Nat) : Pass C 1 e (.num k) := by
  refine .of (Nat.zero_le _) fun N low => ?_
  have := layer_facts C N e
  have := layer_pos (C := C) (N := N) (e := e)
  weigh

omit [FreshNames] in
private theorem Pass.one {a b c : RawExpr} (h : Pass C 1 a b) (k : Pass C 1 b c) : Pass C 1 a c := h.trans k

/-- The receiver of an external member. -/
theorem receiver_pass {Γ : ECtx} {e r : RawExpr} {g : String}
    (h : extMember? C Γ e = some (r, g)) : ∃ a, e = .field a g ∧ Pass C 1 a r := by
  unfold extMember? at h
  split at h
  · split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r', hr, rfl, rfl⟩ := h
      refine ⟨_, rfl, ?_⟩
      unfold extRecv? at hr
      split at hr
      · cases hr
        exact .of (Nat.le_refl _) fun N low => by weigh
      · cases hr
        first | exact .refl _ | (exact .of (Nat.le_refl _) fun N low => by weigh)
      · split at hr
        · cases hr; exact .refl _
        · cases hr
    · cases h
  · cases h

omit [FreshNames] in
/-- The words a member of an external function value is read from. -/
private theorem member_pass {e b : RawExpr} (h : Pass C 1 e b) (m : String) (s k : Nat) :
    Pass C 1 (.field e m) b ∧ Pass C 1 (.field e m) (.binop .div b (.num s)) ∧
    Pass C 1 (.field e m) (.binop .sub b (.binop .mul (.binop .div b (.num s)) (.num s))) ∧
    Pass C 1 (.field e m) (.binop .add (.binop .mul b (.num s)) (.num k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (have := h.codecs_le
     refine .of (by ranks) fun N low => ?_
     simp only [nest] at low
     have hb := h.at low
     have := layer_facts C N b
     have := layer_facts C N e
     weigh)

theorem field_pass (C : Contract) (Γ : ECtx) (e out : RawExpr) (m : String)
    (ih : ∀ a, a.nodes < (RawExpr.field e m).nodes → ∀ b, fnPure C Γ a = .ok b → Pass C 1 a b)
    (h : fnPure C Γ (.field e m) = .ok out) : Pass C 1 (.field e m) out := by
  have he (b : RawExpr) (hb : fnPure C Γ e = .ok b) : Pass C 1 e b :=
    ih e (by simp only [RawExpr.nodes]; omega) b hb
  rw [fnPure_field] at h
  extract_lets base typed at h
  have hbase (u : PUnit) (hb : base u = .ok out) : Pass C 1 (.field e m) out := by
    dsimp -zeta only [base] at hb
    split at hb
    · rename_i r g hm
      have size := extMember?_nodes hm
      obtain ⟨a, eq, hr⟩ := receiver_pass hm
      cases eq
      split at hb
      · obtain ⟨b, eb, hb⟩ := bind_ok hb
        cases hb
        exact (member_pass (hr.one (ih r (by omega) b eb)) _ _ _).2.2.2
      · cases hb
    · obtain ⟨b, eb, hb⟩ := bind_ok hb
      cases hb
      exact (he b eb).field (by decide) m
  have htyped (u : Unit) (hb : typed u = .ok out) : Pass C 1 (.field e m) out := by
    dsimp -zeta only [typed] at hb
    split at hb
    · split at hb
      · obtain ⟨b, eb, hb⟩ := bind_ok hb
        have hn := member_pass (he b eb) m selShift 0
        split at hb <;> cases hb
        · exact hn.2.2.1
        · exact hn.2.1
      · simp only [pure_bind] at hb
        exact hbase PUnit.unit hb
    · simp only [pure_bind] at hb
      exact hbase PUnit.unit hb
  split at h
  · split at h
    · rename_i r g hm
      extract_lets selector at h
      have hselector (u : PUnit) (hb : selector u = .ok out) : Pass C 1 (.field e m) out := by
        dsimp -zeta only [selector] at hb
        split at hb
        · cases hb; exact num_pass _ _
        · cases hb
      split at h
      · obtain ⟨b, eb, h⟩ := bind_ok h
        have size := extMember?_nodes hm
        obtain ⟨a, rfl, hr⟩ := receiver_pass hm
        cases h
        have hb := hr.one (ih r (by simp only [RawExpr.nodes] at *; omega) _ eb)
        exact (member_pass (member_pass hb g 0 0).1 m 0 0).1
      · simp only [pure_bind] at h
        exact hselector PUnit.unit h
    · simp only [pure_bind] at h
      exact htyped () h
  · simp only [pure_bind] at h
    exact hbase PUnit.unit h
end Solidity.ElabKnotLaws.RankPotential
