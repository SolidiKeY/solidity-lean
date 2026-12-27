import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Layer

/-! From `Pass` at the parts of a node to `Pass` at the node, one lemma for each constructor with parts.
The factor is the same and at least one, and the node keeps its constructor, operator, names and number
of arguments. `Pass.binop` also asks that a numeric right operand (`.num k`) is unchanged because `nest` distinguishes numeric divisors. Factors multiply along a chain (`Pass.trans`). Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N P : Nat}

theorem Pass.refl (e : RawExpr) : Pass C 1 e e := fun _ h => ⟨h, Nat.le_refl _, by omega⟩

theorem Pass.mono {Q : Nat} {e e' : RawExpr} (h : Pass C P e e') (q : P ≤ Q) : Pass C Q e e' :=
  fun N low => ⟨(h N low).1, (h N low).2.1, Nat.le_trans (h N low).2.2 (Nat.mul_le_mul_right _ q)⟩

theorem Pass.trans {Q : Nat} {a b c : RawExpr} (h : Pass C P a b) (k : Pass C Q b c) :
    Pass C (Q * P) a c := fun N low =>
  have ⟨n, c, l⟩ := h N low
  have ⟨n', c', l'⟩ := k N n
  ⟨n', Nat.le_trans c' c, Nat.le_trans l' (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ l)⟩

theorem Pass.at {e e' : RawExpr} (h : Pass C P e e') {N : Nat} (low : nest e ≤ N) :
    nest e' ≤ nest e ∧ layer C N e' ≤ P * layer C N e := ⟨(h _ (Nat.le_refl _)).1, (h N low).2.2⟩

theorem Pass.codecs_le {e e' : RawExpr} (h : Pass C P e e') : codec e' ≤ codec e :=
  (h _ (Nat.le_refl _)).2.1

theorem Pass.of {e e' : RawExpr} (c : codec e' ≤ codec e)
    (h : ∀ N, nest e ≤ N → nest e' ≤ N ∧ layer C N e' ≤ P * layer C N e) : Pass C P e e' :=
  fun N low => ⟨(h N low).1, c, (h N low).2⟩

omit [Ranks] in
/-- What a node adds, it adds `P` times to `P` times the weight. -/
private theorem spread (hP : 1 ≤ P) (c x : Nat) : c + P * x ≤ P * (c + x) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left c hP) _

omit [Ranks] in
/-- A node whose parts a pass left, from the nesting and the weight of the parts. -/
private theorem node (hP : 1 ≤ P) {n n' N x x' : Nat} (c : Nat) (hn : n' ≤ n) (low : n ≤ N)
    (hx : x' ≤ P * x) {K : Prop} (k : K) : n' ≤ N ∧ K ∧ gate N n' (c + x') ≤ P * gate N n (c + x) := by
  have := spread hP c x
  refine ⟨by omega, k, ?_⟩
  unfold gate
  split <;> split <;> omega

omit [Ranks] in
private theorem max2 {a b a' b' : Nat} (ha : a' ≤ P * a) (hb : b' ≤ P * b) :
    max a' b' ≤ P * max a b := by rw [← Nat.mul_max_mul_left]; omega

theorem codecs_le {args : List RawExpr} {n : Nat} : codecs args ≤ n ↔ ∀ a ∈ args, codec a ≤ n :=
  ⟨fun h _ ha => Nat.le_trans (ElabV3.argument_le _ ha) h, ElabV3.potentials_le _ _ _⟩

/-- `Pass` for the arguments of a node: as many, and each measure of the list within its bound. -/
def Args (C : Contract) (P : Nat) (args outs : List RawExpr) : Prop :=
  nests outs ≤ nests args ∧ outs.length = args.length ∧ codecs outs ≤ codecs args ∧
    ∀ N, nests args ≤ N → layers C N outs ≤ P * layers C N args

theorem Args.cons {a a' : RawExpr} {args outs : List RawExpr} (ha : Pass C P a a')
    (h : Args C P args outs) : Args C P (a :: args) (a' :: outs) := by
  obtain ⟨n, l, k, w⟩ := h
  refine ⟨?_, by simp only [List.length_cons, l], ?_, fun N low => ?_⟩
  · have := (ha _ (Nat.le_refl _)).1
    simp only [nests]; omega
  · have := ha.codecs_le
    simp only [codecs_eqs]; omega
  · simp only [nests, layers] at *
    exact max2 (ha.at (by omega)).2 (w N (by omega))

/-- `Args` for the outputs of a function, from `Pass` at each argument. -/
theorem pass_list {F : RawExpr → Except String RawExpr} (args outs : List RawExpr)
    (hf : ∀ a ∈ args, ∀ b, F a = .ok b → Pass C P a b) (h : args.mapM F = .ok outs) :
    Args C P args outs := by
  induction args generalizing outs with
  | nil => cases h; exact ⟨Nat.le_refl _, rfl, Nat.le_refl _, fun _ _ => Nat.zero_le _⟩
  | cons a args ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hs, h⟩ := bind_ok h
    cases h
    exact .cons (hf a List.mem_cons_self b hb) (ih bs (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hs)

omit [Ranks] in
/-- Preserving numeric right operands prevents an operator from gaining an outer layer. -/
theorem outer_of_preserves_num (op : BinOp) {b b' : RawExpr}
    (num : ∀ k, b = .num k → b' = .num k) :
    outer op b' = true → outer op b = true := by
  intro r
  cases op <;> first | rfl | cases r | skip
  cases b <;> first | rfl | skip
  rw [num _ rfl] at r
  exact r

section
variable (hP : 1 ≤ P)
include hP

private theorem unaryNode {a a' : RawExpr} (ha : Pass C P a a') (c : Nat) :
    ∀ N, nest a ≤ N → nest a' ≤ N ∧ codec a' ≤ codec a ∧
      gate N (nest a') (c + layer C N a') ≤ P * gate N (nest a) (c + layer C N a) :=
  fun _ low => node hP c (ha.at low).1 low (ha.at low).2 ha.codecs_le

theorem Pass.field {a a' : RawExpr} (ha : Pass C P a a') (f : String) :
    Pass C P (.field a f) (.field a' f) := by
  simpa only [Pass, nest, layer, codec_eqs] using unaryNode hP ha 8

theorem Pass.unop {a a' : RawExpr} (ha : Pass C P a a') (op : UnOp) :
    Pass C P (.unop op a) (.unop op a') := by
  simpa only [Pass, nest, layer, codec_eqs] using unaryNode hP ha 1

theorem Pass.incDec {a a' : RawExpr} (ha : Pass C P a a') (op : IncDec) :
    Pass C P (.incDec op a) (.incDec op a') := by
  simpa only [Pass, nest, layer, codec_eqs] using unaryNode hP ha 1

theorem Pass.newArr {a a' : RawExpr} (ha : Pass C P a a') (T : RawTy) :
    Pass C P (.newArr T a) (.newArr T a') := by
  simpa only [Pass, nest, layer, codec_eqs] using unaryNode hP ha 1

private theorem binaryNode {a b a' b' : RawExpr} (ha : Pass C P a a') (hb : Pass C P b b')
    (c rank : Nat) :
    ∀ N, 1 + max (nest a) (nest b) ≤ N →
      1 + max (nest a') (nest b') ≤ N ∧
      rank + max (codec a') (codec b') ≤ rank + max (codec a) (codec b) ∧
      gate N (1 + max (nest a') (nest b')) (c + max (layer C N a') (layer C N b')) ≤
        P * gate N (1 + max (nest a) (nest b)) (c + max (layer C N a) (layer C N b)) :=
  fun N low => by
    have := ha.codecs_le
    have := hb.codecs_le
    have ha := ha.at (N := N) (by omega)
    have hb := hb.at (N := N) (by omega)
    exact node hP c (by omega) low (max2 ha.2 hb.2) (by omega)

theorem Pass.index {a b a' b' : RawExpr} (ha : Pass C P a a') (hb : Pass C P b b') :
    Pass C P (.index a b) (.index a' b') := by
  simpa only [Pass, nest, layer, codec_eqs, Nat.zero_add] using binaryNode hP ha hb 8 0

theorem Pass.assign {a b a' b' : RawExpr} (ha : Pass C P a a') (hb : Pass C P b b') :
    Pass C P (.assign a b) (.assign a' b') := by
  simpa only [Pass, nest, layer, codec_eqs, Nat.zero_add] using binaryNode hP ha hb (4096 ^ 2) 0

theorem Pass.opAssign {a b a' b' : RawExpr} (ha : Pass C P a a') (hb : Pass C P b b') (op : BinOp) :
    Pass C P (.opAssign op a b) (.opAssign op a' b') := by
  simpa only [Pass, nest, layer, codec_eqs] using binaryNode hP ha hb (4096 ^ 4) (opRank op)

theorem Pass.modular {a b c a' b' c' : RawExpr} (ha : Pass C P a a') (hb : Pass C P b b')
    (hc : Pass C P c c') (op : ModOp) : Pass C P (.modular op a b c) (.modular op a' b' c') :=
  fun N low => by
    have := ha.codecs_le
    have := hb.codecs_le
    have := hc.codecs_le
    simp only [nest, codec_eqs, layer] at *
    have ha := ha.at (N := N) (by omega)
    have hb := hb.at (N := N) (by omega)
    have hc := hc.at (N := N) (by omega)
    exact node hP _ (by omega) low (max2 ha.2 (max2 hb.2 hc.2)) (by omega)

theorem Pass.ternary {a b c a' b' c' : RawExpr} (ha : Pass C P a a') (hb : Pass C P b b')
    (hc : Pass C P c c') : Pass C P (.ternary a b c) (.ternary a' b' c') := fun N low => by
  have := ha.codecs_le
  have := hb.codecs_le
  have := hc.codecs_le
  simp only [nest, codec_eqs, layer, Nat.mul_add] at *
  have ha := ha.at (N := N) (by omega)
  have hb := hb.at (N := N) (by omega)
  have hc := hc.at (N := N) (by omega)
  refine node hP _ (by omega) low ?_ (by omega)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (max2 ha.2 (max2 hb.2 hc.2))

/-- An operator, if a literal right operand is unchanged. -/
theorem Pass.binop {a b a' b' : RawExpr} (ha : Pass C P a a') (hb : Pass C P b b') (op : BinOp)
    (num : ∀ k, b = .num k → b' = .num k) : Pass C P (.binop op a b) (.binop op a' b') :=
  fun N low => by
    have := ha.codecs_le
    have := hb.codecs_le
    simp only [nest, codec_eqs, layer] at *
    have real := outer_of_preserves_num op num
    have ha := ha.at (N := N) (by omega)
    have hb := hb.at (N := N) (by omega)
    have hm := max2 ha.2 hb.2
    generalize max (layer C N a') (layer C N b') = x' at hm ⊢
    generalize max (layer C N a) (layer C N b) = x at hm ⊢
    cases r' : outer op b' <;> cases r : outer op b <;>
      simp only [r, r', Bool.false_eq_true, if_false, if_true, false_implies, true_implies] at *
    · exact node hP _ (by omega) low hm (by omega)
    · refine ⟨by omega, by omega, ?_⟩
      rw [gate, if_pos (by omega)]
      exact Nat.zero_le _
    · exact node hP _ (by omega) low hm (by omega)

theorem Args.call {args outs : List RawExpr} (h : Args C P args outs) (f : String) :
    Pass C P (.call f args) (.call f outs) := fun N low => by
  simp only [nest, codec_eqs, layer] at *
  obtain ⟨n, l, k, w⟩ := h
  have w := w N (by omega)
  rw [l]
  cases c : castName f <;> cases d : hashName f <;>
    simp only [c, d, Bool.or_true, Bool.or_false, Bool.or_self, Bool.false_eq_true, if_false, if_true,
      Nat.mul_add] at * <;>
    refine node hP _ (by omega) low ?_ (by omega) <;> first
      | exact w
      | (rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ w)

theorem Args.named {args outs : List RawExpr} (h : Args C P args outs) (f : String)
    (ns : List String) : Pass C P (.named f ns args) (.named f ns outs) := fun N low => by
  simp only [nest, codec_eqs, layer] at *
  have := h.1
  have := h.2.2.1
  exact node hP _ (by omega) low (h.2.2.2 N (by omega)) (by omega)

theorem Args.tuple {args outs : List RawExpr} (h : Args C P args outs) :
    Pass C P (.tuple args) (.tuple outs) := fun N low => by
  simp only [nest, codec_eqs, layer] at *
  have := h.2.2.1
  exact node hP _ (by have := h.1; omega) low (h.2.2.2 N (by omega)) (by omega)
end
end Solidity.ElabKnotLaws.RankPotential
