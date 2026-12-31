import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Layer
import Solidity.Semantics.Ops

/-! The conversions `narrowPure`, the last pass, writes around an operator over operands it has
rewritten (`unop_wrap`, `binop_wrap`). Nothing here proves `Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics
variable [Ranks] {C : Contract} {N : Nat}

omit [Ranks] in
/-- The word of an operand, as `narrowWrapNode` writes it. -/
def wordOf (a : RawExpr) : RawExpr :=
  match a.litVal? with
  | some v => .num (Semantics.wordOf v)
  | none => .call "uint" [a]

private theorem word_codec (a : RawExpr) : codec (wordOf a) ≤ codec a := by
  unfold wordOf; split <;> ranks

omit [Ranks] in
private theorem word_low (a : RawExpr) (N : Nat) (h : nest a ≤ N) :
    nest (wordOf a) ≤ N ∧ layer C N (wordOf a) ≤ layer C N a + 1 := by
  have := layer_facts C N a
  unfold wordOf
  split <;> weigh

/-- A cast around a plain operator, over operands no heavier than words. -/
private theorem cast_wrap {op op' : BinOp} {a b a' b' : RawExpr} (n : Nat)
    (plain : ∀ x, outer op' x = false)
    (ca : codec a' ≤ codec a ∧ codec b' ≤ codec b)
    (ha : ∀ N, nest a ≤ N → nest a' ≤ N ∧ layer C N a' ≤ layer C N a + 1)
    (hb : ∀ N, nest b ≤ N → nest b' ≤ N ∧ layer C N b' ≤ layer C N b + 1) :
    Wrap C 6 (.binop op a b) (.call (tyName .int n) [.binop op' a' b']) := by
  refine ⟨by have := outer_rank (plain a'); ranks, fun N h => ?_⟩
  have a0 := layer_facts C N a
  have b0 := layer_facts C N b
  have a1 := layer_facts C N a'
  have b1 := layer_facts C N b'
  have low : nest a ≤ N ∧ nest b ≤ N := by simp only [nest] at h; omega
  have := ha N low.1
  have := hb N low.2
  simp only [nest, nests, layer, layers, plain]
  weigh

private theorem neg_wrap (a : RawExpr) (n : Nat) : Wrap C 6 (.unop .neg a)
    (.call (tyName .int n) [.binop .subW (.num 0) (.call "uint" [a])]) := by
  refine ⟨by ranks, fun N h => ?_⟩
  have := layer_facts C N a
  weigh

private theorem mod_wrap (e : RawExpr) (n : Nat) : Wrap C 6 e (.binop .mod e (.num n)) := by
  refine ⟨by ranks, fun N h => ?_⟩
  have := layer_facts C N e
  weigh

private theorem not_wrap (a : RawExpr) (n : Nat) :
    Wrap C 6 (.unop .bnot a) (.binop .subW (.num n) a) := by
  refine ⟨by ranks, fun N h => ?_⟩
  have := layer_facts C N a
  weigh

omit [Ranks] in
private theorem outer_div_of_not_literal {b : RawExpr} (lit : b.litVal? = none) :
    outer .div b = true := by cases b <;> first | rfl | cases lit

/-- A signed quotient, whose divisor is repeated below the `/`. -/
private theorem div_wrap (a b : RawExpr) (n : Nat) (lit : b.litVal? = none) :
    Wrap C 6 (.binop .div a b) (.call "int" [.binop .mulW
      (.call "uint" [.binop .div a (.ternary (.binop .eqB b (.unop .neg (.num 1))) (.unop .neg b) b)])
      (.ternary (.binop .eqB b (.unop .neg (.num 1))) (.num n) (.num 1))]) := by
  have real := outer_div_of_not_literal lit
  refine ⟨by ranks, fun N h => ?_⟩
  have := layer_facts C N a
  have := layer_facts C N b
  rw [nest, real] at h
  simp only [layer, real]
  weigh

private theorem div_neg (a b : RawExpr) (n : Nat) : Wrap C 6 (.binop .div a b)
    (.call (tyName .int n) [.binop .subW (.num 0) (.call "uint" [a])]) := by
  refine ⟨by ranks, fun N h => ?_⟩
  have := layer_facts C N a
  have := layer_facts C N b
  weigh

private theorem div_narrow (a b : RawExpr) (n : Nat) (lit : b.litVal? = none) :
    Wrap C 6 (.binop .div a b)
      (.call (tyName .int n) [.binop .div (.call "int" [a]) (.call "int" [b])]) := by
  have real := outer_div_of_not_literal lit
  refine ⟨by ranks, fun N h => ?_⟩
  have := layer_facts C N a
  have := layer_facts C N b
  rw [nest, real] at h
  simp only [layer, real]
  weigh

omit [Ranks] in
private theorem num_low (b : RawExpr) (k N : Nat) :
    nest (.num k) ≤ N ∧ layer C N (.num k) ≤ layer C N b + 1 := by
  have := layer_facts C N b
  weigh

variable [FreshNames]

private theorem untyped {unc : Bool} {Γ : ECtx} {e out : RawExpr} (ty : intTyOf C Γ e = none)
    (h : narrowWrapNode C unc Γ e = .ok out) : Wrap C 6 e out := by
  simp [narrowWrapNode, ty, pure, Except.pure] at h
  exact h ▸ wrap_refl _ _

theorem unop_wrap (unc : Bool) (Γ : ECtx) (op : UnOp) (a out : RawExpr)
    (h : narrowWrapNode C unc Γ (.unop op a) = .ok out) : Wrap C 6 (.unop op a) out := by
  cases ty : intTyOf C Γ (.unop op a) with
  | none => exact untyped ty h
  | some t =>
    obtain ⟨p, n⟩ := t
    cases p <;> cases op <;> cases unc <;> by_cases wide : 256 ≤ n <;>
      simp [narrowWrapNode, ty, wide, pure, Except.pure, bind, Except.bind] at h
    all_goals try (cases lit : a.isLit <;> simp [lit] at h)
    all_goals
      rw [← h]
      first
        | with_reducible exact wrap_refl _ _ | with_reducible exact neg_wrap _ _
        | with_reducible exact not_wrap _ _

private theorem word_wrap (unc : Bool) (Γ : ECtx) (op : BinOp) (a b out : RawExpr) (n : Nat)
    (arm : op = .addW ∨ op = .subW ∨ op = .mulW)
    (ty : intTyOf C Γ (.binop op a b) = some (.int, n))
    (h : narrowWrapNode C unc Γ (.binop op a b) = .ok out) : Wrap C 6 (.binop op a b) out := by
  rcases arm with rfl | rfl | rfl <;> cases unc <;>
    simp [narrowWrapNode, ty, pure, Except.pure] at h
  all_goals repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
  all_goals
    cases lit : b.litVal? with
    | none =>
      simp only [lit, Except.ok.injEq] at h
      rw [← h]
      refine cast_wrap n (fun _ => rfl) ⟨word_codec a, by ranks⟩ (word_low a) ?_
      have := word_low (C := C) b
      simpa only [wordOf, lit] using this
    | some v =>
      by_cases neg : v < 0 <;> simp only [lit, neg, if_true, if_false, Except.ok.injEq] at h <;>
        rw [← h] <;> refine cast_wrap n ?_ ?_ ?_ ?_
      all_goals first
        | exact ⟨word_codec a, Nat.zero_le _⟩
        | exact fun _ => rfl | exact fun N _ => num_low b _ N | exact word_low _

private theorem left_word_wrap (op : BinOp) (a b : RawExpr) (n : Nat)
    (plain : ∀ x, outer op x = false) :
    Wrap C 6 (.binop op a b) (.call (tyName .int n) [.binop op (wordOf a) b]) :=
  cast_wrap n plain ⟨word_codec a, Nat.le_refl _⟩ (word_low a) fun _ h => ⟨h, Nat.le_succ _⟩

private theorem powW_wrap (unc : Bool) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (ty : intTyOf C Γ (.binop .powW a b) = some (.int, n))
    (h : narrowWrapNode C unc Γ (.binop .powW a b) = .ok out) : Wrap C 6 (.binop .powW a b) out := by
  have bound := left_word_wrap (C := C) .powW a b n (fun _ => rfl)
  cases lit : a.litVal? with
  | none =>
    cases unc <;> simp [narrowWrapNode, ty, lit, pure, Except.pure, bind, Except.bind] at h <;>
      rw [← h] <;> simpa [wordOf, lit] using bound
  | some v =>
    cases unc <;> by_cases fits : (intRange .int n).fst ≤ v ∧ v ≤ (intRange .int n).snd <;>
      simp [narrowWrapNode, ty, lit, fits, pure, Except.pure, bind, Except.bind] at h
    all_goals
      rw [← h]
      simpa [wordOf, lit] using bound

private theorem shl_wrap (unc : Bool) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (ty : intTyOf C Γ (.binop .shl a b) = some (.int, n))
    (h : narrowWrapNode C unc Γ (.binop .shl a b) = .ok out) : Wrap C 6 (.binop .shl a b) out := by
  have bound := left_word_wrap (C := C) .shl a b n (fun _ => rfl)
  cases unc <;> by_cases narrow : n < 256 <;>
    simp [narrowWrapNode, ty, narrow, Nat.le_of_not_gt,
      pure, Except.pure, bind, Except.bind] at h <;> rw [← h]
  all_goals first | (simpa [wordOf] using bound) | exact wrap_refl _ _

private theorem quotient_wrap (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (ty : intTyOf C Γ (.binop .div a b) = some (.int, n))
    (h : narrowWrapNode C true Γ (.binop .div a b) = .ok out) : Wrap C 6 (.binop .div a b) out := by
  have full := div_wrap (C := C) a b (2 ^ 256 - 1)
  cases lit : b.litVal? with
  | none =>
    cases effects : (a.hasIncDec || b.hasIncDec) <;> by_cases narrow : n < 256 <;>
      simp [narrowWrapNode, ty, lit, effects, narrow, pure, Except.pure,
        bind, Except.bind] at h
    all_goals
      rw [← h]
      first | with_reducible exact div_narrow a b n lit | simpa using full lit
  | some v =>
    rcases v with k | (_ | k) <;>
      simp [narrowWrapNode, ty, lit, pure, Except.pure] at h <;> rw [← h]
    all_goals first | with_reducible exact wrap_refl _ _ | with_reducible exact div_neg a b n

private theorem unsigned_wrap (unc : Bool) (Γ : ECtx) (op : BinOp) (a b out : RawExpr) (p : PrimTy)
    (n : Nat) (signed : (p == .int) = false) (ty : intTyOf C Γ (.binop op a b) = some (p, n))
    (h : narrowWrapNode C unc Γ (.binop op a b) = .ok out) : Wrap C 6 (.binop op a b) out := by
  by_cases wide : 256 ≤ n
  · simp [narrowWrapNode, ty, signed, wide, pure, Except.pure, bind, Except.bind] at h
    exact h ▸ wrap_refl _ _
  · cases op <;> simp [narrowWrapNode, ty, signed, wide, pure, Except.pure] at h
    all_goals
      repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
      cases h
      first | exact wrap_refl _ _ | exact mod_wrap _ _

private theorem other_wrap (unc : Bool) (Γ : ECtx) (op : BinOp) (a b out : RawExpr) (n : Nat)
    (add : op ≠ .addW) (sub : op ≠ .subW) (mul : op ≠ .mulW) (pow : op ≠ .powW) (shift : op ≠ .shl)
    (division : unc = true → op ≠ .div) (ty : intTyOf C Γ (.binop op a b) = some (.int, n))
    (h : narrowWrapNode C unc Γ (.binop op a b) = .ok out) : Wrap C 6 (.binop op a b) out := by
  cases unc <;> cases op <;> try contradiction
  all_goals try (have := division rfl; contradiction)
  all_goals
    by_cases wide : 256 ≤ n <;> simp [narrowWrapNode, ty, wide, pure, Except.pure] at h
  all_goals
    repeat' (obtain ⟨_, _, h⟩ := bind_ok h)
    cases h
    exact wrap_refl _ _

theorem binop_wrap (unc : Bool) (Γ : ECtx) (op : BinOp) (a b out : RawExpr)
    (h : narrowWrapNode C unc Γ (.binop op a b) = .ok out) : Wrap C 6 (.binop op a b) out := by
  cases ty : intTyOf C Γ (.binop op a b) with
  | none => exact untyped ty h
  | some t =>
    obtain ⟨p, n⟩ := t
    by_cases signed : (p == .int) = false
    · exact unsigned_wrap unc Γ op a b out p n signed ty h
    obtain rfl : p = .int := by cases p <;> first | rfl | exact absurd rfl signed
    by_cases word : op = .addW ∨ op = .subW ∨ op = .mulW
    · exact word_wrap unc Γ op a b out n word ty h
    by_cases power : op = .powW
    · subst power; exact powW_wrap unc Γ a b out n ty h
    by_cases shift : op = .shl
    · subst shift; exact shl_wrap unc Γ a b out n ty h
    by_cases division : unc = true ∧ op = .div
    · obtain ⟨rfl, rfl⟩ := division; exact quotient_wrap Γ a b out n ty h
    exact other_wrap unc Γ op a b out n (fun h => word (.inl h)) (fun h => word (.inr (.inl h)))
      (fun h => word (.inr (.inr h))) power shift (fun h h' => division ⟨h, h'⟩) ty h

end Solidity.ElabKnotLaws.RankPotential
