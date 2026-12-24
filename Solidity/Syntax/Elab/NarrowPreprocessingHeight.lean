import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabCallHeight

open Semantics

/-- A call of weight at most `c` adds at most `c` layers. -/
private theorem call_height_le {f : String} {x : RawExpr} {k : Nat} (c : Nat) (hc : cost f ≤ c)
    (hx : height x ≤ k) : height (.call f [x]) ≤ k + c := by
  simp only [height, heights, Nat.max_zero]
  exact Nat.add_comm k c ▸ Nat.add_le_add hc hx

private theorem binop_height_le {op : BinOp} {x y : RawExpr} {k : Nat} (hx : height x ≤ k)
    (hy : height y ≤ k) : height (.binop op x y) ≤ k + 1 := by
  simp only [height]
  exact Nat.add_comm k 1 ▸ Nat.add_le_add_left (Nat.max_le.mpr ⟨hx, hy⟩) 1

private theorem ternary_height_le {c x y : RawExpr} {k : Nat} (hc : height c ≤ k)
    (hx : height x ≤ k) (hy : height y ≤ k) : height (.ternary c x y) ≤ k + 1 := by
  simp only [height]
  exact Nat.add_comm k 1 ▸
    Nat.add_le_add_left (Nat.max_le.mpr ⟨hc, Nat.max_le.mpr ⟨hx, hy⟩⟩) 1

/-- The operands of a binary node are strictly below it. -/
private theorem operands_lt (op : BinOp) (a b : RawExpr) :
    height a + 1 ≤ height (.binop op a b) ∧ height b + 1 ≤ height (.binop op a b) := by
  simp only [height, Nat.add_comm 1]
  exact ⟨Nat.succ_le_succ (Nat.le_max_left ..), Nat.succ_le_succ (Nat.le_max_right ..)⟩

/-- The full-width signed quotient, built from operands below `k`. -/
private theorem fullIntDiv_height_le {a b : RawExpr} {k : Nat} (ha : height a + 1 ≤ k)
    (hb : height b + 1 ≤ k) :
    height (.call "int" [.binop .mulW (.call "uint" [.binop .div a
      (.ternary (.binop .eqB b (.unop .neg (.num 1))) (.unop .neg b) b)])
      (.ternary (.binop .eqB b (.unop .neg (.num 1))) (.num (2 ^ 256 - 1)) (.num 1))]) ≤ k + 6 := by
  have h1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left ..) ha
  have hb0 : height b ≤ k := Nat.le_of_succ_le hb
  have hm : height (.unop .neg (.num 1)) ≤ k :=
    Nat.le_trans (Nat.succ_le_succ (height_pos b)) hb
  have hn : height (.unop .neg b) ≤ k + 1 := by
    simp only [height, Nat.add_comm 1]; exact Nat.le_succ_of_le hb
  have ht := binop_height_le (op := .eqB) hb0 hm
  have up {x j : Nat} (h : x ≤ k) : x ≤ k + j := Nat.le_trans h (Nat.le_add_right ..)
  exact call_height_le 1 (Nat.le_refl _) <| binop_height_le
    (call_height_le 1 (Nat.le_refl _) <| binop_height_le (up (Nat.le_of_succ_le ha))
      (ternary_height_le ht hn (up hb0)))
    (Nat.le_trans (ternary_height_le ht (up h1) (up h1)) (Nat.le_add_right (k + 2) 2))

/-- Duplicating the denominator in the unchecked signed-division expansion
adds at most six levels to the weighted maximum height. -/
theorem narrowWrapNode_fullIntDiv_height (C : Contract) (Γ : ECtx)
    (a b out : RawExpr) (n : Nat) (wide : 256 ≤ n)
    (typed : intTyOf C Γ (.binop .div a b) = some (.int, n))
    (nonliteral : b.litVal? = none)
    (effectFree : (a.hasIncDec || b.hasIncDec) = false)
    (success : narrowWrapNode C true Γ (.binop .div a b) = .ok out) :
    height out ≤ height (.binop .div a b) + 6 := by
  have hn : ¬ n < 256 := Nat.not_lt_of_ge wide
  simp [narrowWrapNode, typed, nonliteral, effectFree, hn, pure, Except.pure] at success
  simp only [bind, Except.bind, Except.ok.injEq] at success
  rw [← success]
  exact fullIntDiv_height_le (operands_lt .div a b).1 (operands_lt .div a b).2

/-- All successful unchecked signed-division rewrites fit the maximum of the
full-width expansion budget and the budget for a generated signed cast. -/
theorem narrowWrapNode_intDiv_height (C : Contract) (Γ : ECtx)
    (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .div a b) = some (.int, n))
    (success : narrowWrapNode C true Γ (.binop .div a b) = .ok out) :
    height out ≤ height (.binop .div a b) + max 6 (1 + cost (tyName .int n)) := by
  have intCost : cost "int" = 1 := rfl
  have uintCost : cost "uint" = 1 := rfl
  cases literal : b.litVal? with
  | none =>
    cases effects : (a.hasIncDec || b.hasIncDec) with
    | true =>
      simp [narrowWrapNode, typed, literal, effects, pure, Except.pure,
        bind, Except.bind, throw, MonadExceptOf.throw, instMonadExceptOfExcept] at success
    | false =>
      by_cases narrow : n < 256
      · simp [narrowWrapNode, typed, literal, effects, narrow, pure, Except.pure,
          bind, Except.bind] at success
        rw [← success]
        simp only [height, heights, intCost, Nat.max_zero]
        omega
      · have := narrowWrapNode_fullIntDiv_height C Γ a b out n
          (Nat.le_of_not_gt narrow) typed literal effects success
        omega
  | some value =>
    cases value with
    | ofNat k =>
      simp [narrowWrapNode, typed, literal, pure, Except.pure, bind, Except.bind] at success
      rw [← success]
      omega
    | negSucc k =>
      cases k with
      | zero =>
        simp [narrowWrapNode, typed, literal, pure, Except.pure, bind, Except.bind] at success
        rw [← success]
        simp only [height, heights, uintCost, Nat.max_zero]
        omega
      | succ k =>
        simp [narrowWrapNode, typed, literal, pure, Except.pure, bind, Except.bind] at success
        rw [← success]
        omega

end Solidity.ElabCallHeight

/-! Uniform bounds for arbitrary fresh-name spellings. -/
namespace Solidity.ElabNarrowBounds
open ElabCallHeight
def Obs {α : Type} (x : Except String α) (Q : α → Prop) : Prop :=
  ∀ a, x = .ok a → Q a

theorem obs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    Obs (pure a) Q := by
  intro b he
  cases he
  exact h

theorem obs_bind {α β : Type} {x : Except String α} {f : α → Except String β}
    {P : α → Prop} {Q : β → Prop} (hx : Obs x P)
    (hf : ∀ a, P a → Obs (f a) Q) : Obs (x >>= f) Q := by
  intro b h
  cases he : x with
  | error err => simp only [he, bind, Except.bind] at h; cases h
  | ok a =>
    simp only [he, bind, Except.bind] at h
    exact hf a (hx a he) b h

theorem obs_any {α β : Type} {x : Except String α} {f : α → Except String β}
    {Q : β → Prop} (hf : ∀ a, Obs (f a) Q) : Obs (x >>= f) Q := by
  intro b h
  cases he : x with
  | error err => simp only [he, bind, Except.bind] at h; cases h
  | ok a =>
    simp only [he, bind, Except.bind] at h
    exact hf a b h

private theorem obs_throw {α : Type} {err : String} {Q : α → Prop} :
    Obs (throw err : Except String α) Q := by
  intro a h
  cases h

private theorem obs_throw_bind {α β : Type} {err : String}
    {f : α → Except String β} {Q : β → Prop} :
    Obs ((throw err : Except String α) >>= f) Q := by
  intro a h
  cases h

private theorem obs_ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {Q : α → Prop}
    (hx : Obs x Q) (hy : Obs y Q) : Obs (if c then x else y) Q := by
  split
  · exact hx
  · exact hy

private theorem cost_le (f : String) : cost f ≤ 9 := by
  unfold cost
  split <;> first | decide | (split <;> decide)

private theorem cost_uint : cost "uint" = 1 := rfl
private theorem cost_int : cost "int" = 1 := rfl

/-- Ten layers suffice: a type-name call costs at most nine, and the
word conversion adds one beyond the original arithmetic constructor. -/
def wrapOverhead : Nat := 10

variable [FreshNames]

omit [FreshNames] in
/-- An operand's word: a literal's residue or a `uint` cast. -/
private theorem word_height_le (l : RawExpr) : height (match l.litVal? with
    | some v => .num (v % ((2 ^ 256 : Nat) : Int)).toNat
    | none => .call "uint" [l]) ≤ height l + 1 := by
  split
  · exact Nat.le_add_left ..
  · exact call_height_le 1 (Nat.le_of_eq cost_uint) (Nat.le_refl _)

/-- The bound at every node. Each continuation of `narrowWrapNode` is proved once, for an
arbitrary operator, and each result is bounded one layer at a time. -/
private theorem wrap_node (C : Contract) (unc : Bool) (Γ : ECtx) (e : RawExpr) :
    Obs (narrowWrapNode C unc Γ e) (fun out => height out ≤ height e + wrapOverhead) := by
  have hsame : Obs (pure e : Except String RawExpr)
      (fun out => height out ≤ height e + wrapOverhead) := obs_pure (Nat.le_add_right ..)
  have hcast (n : Nat) (x : RawExpr) (hx : height x ≤ height e + 1) :
      Obs (pure (.call (tyName .int n) [x]) : Except String RawExpr)
        (fun out => height out ≤ height e + wrapOverhead) :=
    obs_pure (call_height_le 9 (cost_le _) hx)
  have hnode (op : BinOp) (x y : RawExpr) (hx : height x ≤ height e) (hy : height y ≤ height e) :
      Obs (pure (.binop op x y) : Except String RawExpr)
        (fun out => height out ≤ height e + wrapOverhead) :=
    obs_pure (Nat.le_trans (binop_height_le hx hy) (Nat.add_le_add_left (by decide) _))
  have h1 := height_pos e
  unfold narrowWrapNode
  split
  · extract_lets ret plain wide shift word signed neg m1
    have hword (l : RawExpr) (hl : height l + 1 ≤ height e) : height (word l) ≤ height e :=
      Nat.le_trans (word_height_le l) hl
    have hplain : ∀ u, Obs (plain u) (fun out => height out ≤ height e + wrapOverhead) := by
      intro u
      simp -zeta only [plain]
      split
      · rename_i op a b _
        extract_lets reduce
        have hr : ∀ u, Obs (reduce u)
            (fun out => height out ≤ height (.binop op a b) + wrapOverhead) := fun _ =>
          obs_ite (hnode _ _ _ (Nat.le_refl _) h1) (obs_any fun _ => hsame)
        exact obs_ite (obs_any fun _ => hr ⟨⟩) (obs_any fun _ => obs_any fun _ => hr ⟨⟩)
      · exact hnode _ _ _ h1 (Nat.le_add_left ..)
      · exact hsame
    have hwide : ∀ u, Obs (wide u) (fun out => height out ≤ height e + wrapOverhead) := fun _ =>
      obs_ite hsame (obs_any fun _ => hplain ⟨⟩)
    have hshift : ∀ u, Obs (shift u) (fun out => height out ≤ height e + wrapOverhead) := by
      refine fun u => obs_ite ?_ (obs_any fun _ => hwide ⟨⟩)
      split
      · rename_i a b _
        have h := operands_lt .shl a b
        exact hcast _ _ (binop_height_le (hword _ h.1) (Nat.le_of_succ_le h.2))
      · exact obs_any fun _ => hwide ⟨⟩
    have hsigned : ∀ u, Obs (signed u) (fun out => height out ≤ height e + wrapOverhead) := by
      intro u
      simp -zeta only [signed]
      split
      · rename_i op a b _
        have h := operands_lt op a b
        have hb := Nat.le_of_succ_le h.2
        extract_lets w rest wa power
        have hw : height w ≤ height (.binop op a b) + 1 := by
          simp -zeta only [w]
          split <;> (try split) <;>
            first
            | exact binop_height_le (hword _ h.1) (hword _ h.2)
            | exact binop_height_le (hword _ h.1) h1
        have hrest : ∀ u, Obs (rest u)
            (fun out => height out ≤ height (.binop op a b) + wrapOverhead) := fun _ =>
          obs_ite (obs_any fun _ => hcast _ _ hw) (obs_any fun _ => hshift ⟨⟩)
        have hpower : ∀ u, Obs (power u)
            (fun out => height out ≤ height (.binop op a b) + wrapOverhead) := fun _ =>
          hcast _ _ (binop_height_le (hword _ h.1) hb)
        refine obs_ite ?_ (obs_any fun _ => hrest ⟨⟩)
        split
        · exact obs_ite (obs_any fun _ => hpower ⟨⟩) (obs_any fun _ => hpower ⟨⟩)
        · exact obs_any fun _ => hpower ⟨⟩
      · exact obs_any fun _ => hshift ⟨⟩
    have hneg (a : RawExpr) (ha : height a + 1 ≤ height e) :
        Obs (pure (neg a) : Except String RawExpr)
          (fun out => height out ≤ height e + wrapOverhead) :=
      hcast _ _ (binop_height_le h1 (Nat.le_trans (call_height_le 1 (Nat.le_of_eq cost_uint) (Nat.le_refl _)) ha))
    refine obs_ite ?_ (obs_any fun _ => hsigned ⟨⟩)
    split
    · exact obs_ite hsame (hneg _ (Nat.le_of_eq (Nat.add_comm ..)))
    · rename_i a b _
      have h := operands_lt .div a b
      split
      · exact hneg _ h.1
      · exact hsame
      · refine obs_ite obs_throw_bind (obs_any fun _ => obs_ite ?_ (obs_any fun _ => ?_))
        · exact hcast _ _ (binop_height_le
            (Nat.le_trans (call_height_le 1 (Nat.le_of_eq cost_uint) (Nat.le_refl _)) h.1)
            (Nat.le_trans (call_height_le 1 (Nat.le_of_eq cost_uint) (Nat.le_refl _)) h.2))
        · exact obs_pure (Nat.le_trans (fullIntDiv_height_le h.1 h.2)
            (Nat.add_le_add_left (by decide) _))
    · exact obs_any fun _ => hsigned ⟨⟩
  · exact hsame

-- The bound at each constructor, instances of `wrap_node`.
local macro "wrap_binary " name:ident op:term : command =>
  `(private theorem $name (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
      Obs (narrowWrapNode C unc Γ (.binop $op a b))
        (fun out => height out ≤ height (.binop $op a b) + wrapOverhead) :=
    wrap_node C unc Γ (.binop $op a b))

wrap_binary wrap_add .add
wrap_binary wrap_sub .sub
wrap_binary wrap_mul .mul
wrap_binary wrap_pow .pow
wrap_binary wrap_div .div
wrap_binary wrap_mod .mod
wrap_binary wrap_lt .lt
wrap_binary wrap_gt .gt
wrap_binary wrap_le .le
wrap_binary wrap_ge .ge
wrap_binary wrap_eqB .eqB
wrap_binary wrap_neB .neB
wrap_binary wrap_and .and
wrap_binary wrap_or .or
wrap_binary wrap_band .band
wrap_binary wrap_bor .bor
wrap_binary wrap_bxor .bxor
wrap_binary wrap_shl .shl
wrap_binary wrap_shr .shr
wrap_binary wrap_addW .addW
wrap_binary wrap_subW .subW
wrap_binary wrap_mulW .mulW
wrap_binary wrap_powW .powW

private theorem wrap_unop (C : Contract) (unc : Bool) (Γ : ECtx)
    (op : UnOp) (a : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.unop op a))
      (fun out => height out ≤ height (.unop op a) + wrapOverhead) :=
  wrap_node C unc Γ (.unop op a)

private theorem wrap_other (C : Contract) (unc : Bool) (Γ : ECtx) (e : RawExpr)
    (hb : ∀ op a b, e ≠ .binop op a b) (hu : ∀ op a, e ≠ .unop op a) :
    Obs (narrowWrapNode C unc Γ e) (fun out => height out ≤ height e + wrapOverhead) :=
  wrap_node C unc Γ e

/-- Every successful node rewrite has bounded extra weighted height,
including the operand duplication in full-width signed division. -/
theorem narrowWrapNode_height_le_fresh (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (h : narrowWrapNode C unc Γ e = .ok out) :
    height out ≤ height e + wrapOverhead :=
  wrap_node C unc Γ e out h

end Solidity.ElabNarrowBounds
