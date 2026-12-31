import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.FnCall
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-! `index_pass` bounds successful `bytesPure` index rewrites under factor-3 operand hypotheses.
`toBytesAt_near` bounds a successful operand conversion `toBytesAt? C Γ n o a = .ok b`
by `Near C o b` under `Pass C 3 o a`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N : Nat}

/-- `bytesPure` and the conversion of its result: factor 3, and 2 more for the conversion. -/
def Near (C : Contract) (e e' : RawExpr) : Prop :=
  codec e' ≤ codec e ∧ ∀ N, nest e ≤ N → nest e' ≤ N ∧ layer C N e' ≤ 3 * layer C N e + 2

theorem Near.at {e e' : RawExpr} (h : Near C e e') (low : nest e ≤ N) :
    nest e' ≤ nest e ∧ layer C N e' ≤ 3 * layer C N e + 2 :=
  ⟨(h.2 _ (Nat.le_refl _)).1, (h.2 N low).2⟩

/-- An implicit conversion writes a cast and a shift. -/
theorem toBytesAt_near [FreshNames] {Γ : ECtx} {n : Option Nat} {o a b : RawExpr} (h : Pass C 3 o a)
    (hb : toBytesAt? C Γ n o a = .ok b) : Near C o b := by
  have same : Near C o a :=
    ⟨h.codecs_le, fun N low => ⟨(h N low).1, Nat.le_add_right_of_le (h N low).2.2⟩⟩
  unfold toBytesAt? at hb
  cases n with
  | none => cases hb; exact same
  | some n =>
    dsimp only [toBytesAt] at hb
    split at hb
    · obtain ⟨k, _, hb⟩ := bind_ok hb
      cases hb
      refine ⟨Nat.zero_le _, fun N low => ?_⟩
      have := num_pass (C := C) o k N low
      omega
    · simp only [pure_bind] at hb
      split at hb
      · split at hb
        · cases hb; exact same
        · split at hb
          · cases hb
            have cast := cast_width .uint (.inr rfl) (8 * n)
            refine ⟨by simp only [widenBytes, codec_eqs, codecs_eqs, opRank, cast_rank cast]; have := h.codecs_le; omega,
              fun N low => ?_⟩
            have ha := h.at low
            have := layer_facts C N a
            have := layer_facts C N o
            simp only [widenBytes, nest, nests, layer, layers, cast, gate, outer, Bool.true_or,
              Bool.false_eq_true, if_false, if_true, Nat.max_zero, Nat.zero_add] at *
            repeat' split
            all_goals omega
          · cases hb
      · cases hb; exact same

section
variable {a b c a' b' c' : RawExpr}

theorem near_binop (ha : Near C a a') (hb : Near C b b') (op : BinOp)
    (plain : ∀ e, outer op e = false) : Pass C 3 (.binop op a b) (.binop op a' b') := by
  have := ha.1
  have := hb.1
  refine .of (by simp only [codec_eqs]; omega) fun N low => ?_
  simp only [nest, layer, plain, Bool.false_eq_true, if_false] at *
  have := ha.at (N := N) (by omega)
  have := hb.at (N := N) (by omega)
  simp only [gate]; repeat' split
  all_goals omega

theorem near_assign (ha : Pass C 3 a a') (hb : Near C b b') :
    Pass C 3 (.assign a b) (.assign a' b') := by
  have := ha.codecs_le
  have := hb.1
  refine .of (by simp only [codec_eqs]; omega) fun N low => ?_
  simp only [nest, layer] at *
  have := ha.at (N := N) (by omega)
  have := hb.at (N := N) (by omega)
  simp only [gate]; repeat' split
  all_goals omega

theorem near_opAssign (ha : Pass C 3 a a') (hb : Near C b b') (op : BinOp) :
    Pass C 3 (.opAssign op a b) (.opAssign op a' b') := by
  have := ha.codecs_le
  have := hb.1
  refine .of (by simp only [codec_eqs]; omega) fun N low => ?_
  simp only [nest, layer] at *
  have := ha.at (N := N) (by omega)
  have := hb.at (N := N) (by omega)
  simp only [gate]; repeat' split
  all_goals omega

theorem near_ternary (hc : Pass C 3 c c') (ha : Near C a a') (hb : Near C b b') :
    Pass C 3 (.ternary c a b) (.ternary c' a' b') := by
  have := hc.codecs_le
  have := ha.1
  have := hb.1
  refine .of (by simp only [codec_eqs]; omega) fun N low => ?_
  simp only [nest, layer] at *
  have := hc.at (N := N) (by omega)
  have := ha.at (N := N) (by omega)
  have := hb.at (N := N) (by omega)
  simp only [gate]; repeat' split
  all_goals omega

private theorem near_index (ha : Pass C 3 a a') (hb : Near C b b') :
    Pass C 3 (.index a b) (.index a' b') := by
  have := ha.codecs_le
  have := hb.1
  refine .of (by simp only [codec_eqs]; omega) fun N low => ?_
  simp only [nest, layer] at *
  have := ha.at (N := N) (by omega)
  have := hb.at (N := N) (by omega)
  simp only [gate]; repeat' split
  all_goals omega
end

/-- Hashing adds no nesting to the key before rebuilding the index. -/
private theorem key_pass {b i b' i' : RawExpr} (hb : Pass C 3 b b') (hi : Pass C 3 i i') :
    Pass C 3 (.index b i) (.index b' (.call "keccak256" [i'])) := by
  have name : castName "keccak256" = false ∧ hashName "keccak256" = true := keccak_hash
  have := hb.codecs_le
  have := hi.codecs_le
  refine .of (by simp only [codec_eqs, codecs_eqs, hash_rank name.2]; omega) fun N low => ?_
  have := layer_facts C N b'
  have := layer_facts C N i'
  simp only [nest, nests, layer, layers, name, Bool.or_true, if_true] at *
  have := hb.at (N := N) (by omega)
  have := hi.at (N := N) (by omega)
  simp only [gate, Bool.false_eq_true, if_false]; repeat' split
  all_goals omega

/-- Reading a byte of a `bytesN` satisfies the factor-3 bound for the index. -/
private theorem byte_pass {n : Nat} {b i b' i' out : RawExpr} (hb : Pass C 3 b b')
    (hi : Pass C 3 i i') (h : bytesAt n b' i' = .ok out) : Pass C 3 (.index b i) out := by
  have cast : castName "uint8" = true := cast_width .uint (.inr rfl) 8
  have := hb.codecs_le
  have := hi.codecs_le
  unfold bytesAt at h
  split at h
  · split at h
    · cases h
      refine .of (by simp only [codec_eqs, codecs_eqs, opRank, cast_rank cast]; omega) fun N low => ?_
      have := layer_facts C N b'
      simp only [nest, nests, layer, layers, cast, outer, Bool.true_or, Bool.false_eq_true, if_false,
        if_true] at *
      have := hb.at (N := N) (by omega)
      simp only [gate]; repeat' split
      all_goals omega
    · cases h
  · cases h
    have name : Ranks.call bytesIndexName = 0 := Ranks.free rfl
    refine .of (by simp only [codec_eqs, codecs_eqs, cast_rank cast, name]; omega) fun N low => ?_
    have := layer_facts C N b'
    have := layer_facts C N i'
    simp only [nest, nests, layer, layers, cast, index_plain, seat, Bool.true_or, Bool.or_self,
      Bool.false_eq_true, if_false, if_true] at *
    have := hb.at (N := N) (by omega)
    have := hi.at (N := N) (by omega)
    simp only [gate]; repeat' split
    all_goals omega

theorem index_pass [FreshNames] (Γ : ECtx) (b i out : RawExpr)
    (hb : ∀ b', bytesPure C Γ b = .ok b' → Pass C 3 b b')
    (hi : ∀ i', bytesPure C Γ i = .ok i' → Pass C 3 i i')
    (h : bytesPure C Γ (.index b i) = .ok out) : Pass C 3 (.index b i) out := by
  rw [bytesPure_index] at h
  obtain ⟨b', eb, h⟩ := bind_ok h
  obtain ⟨i', ei, h⟩ := bind_ok h
  have hb := hb b' eb
  have hi := hi i' ei
  extract_lets body at h
  have hbody (u : PUnit) (h : body u = .ok out) : Pass C 3 (.index b i) out := by
    dsimp -zeta only [body] at h
    split at h <;> extract_lets go at h
    all_goals
      have hgo (u : PUnit) (h : go u = .ok out) : Pass C 3 (.index b i) out := by
        dsimp only [go] at h
        obtain ⟨k, ek, h⟩ := bind_ok h
        cases h
        exact near_index hb (toBytesAt_near hi ek)
      split at h
      · cases h; exact key_pass hb hi
      · simp only [pure_bind] at h
        exact hgo PUnit.unit h
  split at h
  · split at h
    · cases h
    · simp only [pure_bind] at h
      obtain ⟨k, ek, h⟩ := bind_ok h
      cases h
      exact byte_pass hb hi ek
  · simp only [pure_bind] at h
    exact hbody PUnit.unit h
end Solidity.ElabKnotLaws.RankPotential
