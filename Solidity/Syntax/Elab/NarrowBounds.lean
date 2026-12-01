import Solidity.Syntax.Elab.Values
import Solidity.Syntax.Elab.CallMeasure

/-! Context-independent height bounds for the existing narrow preprocessing. -/
namespace Solidity.ElabNarrowBounds
open ElabCallHeight

private def Obs {α : Type} (x : Except String α) (Q : α → Prop) : Prop :=
  ∀ a, x = .ok a → Q a

private theorem obs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    Obs (pure a) Q := by
  intro b he
  cases he
  exact h

private theorem obs_bind {α β : Type} {x : Except String α} {f : α → Except String β}
    {P : α → Prop} {Q : β → Prop} (hx : Obs x P)
    (hf : ∀ a, P a → Obs (f a) Q) : Obs (x >>= f) Q := by
  intro b h
  cases he : x with
  | error err => simp only [he, bind, Except.bind] at h; cases h
  | ok a =>
    simp only [he, bind, Except.bind] at h
    exact hf a (hx a he) b h

private theorem obs_any {α β : Type} {x : Except String α} {f : α → Except String β}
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

private theorem cost_le (f : String) : cost f ≤ 9 := by
  unfold cost
  split <;> first | decide | (split <;> decide)

private theorem cost_uint : cost "uint" = 1 := rfl
private theorem cost_int : cost "int" = 1 := rfl

/-- Ten layers suffice: a type-name call costs at most nine, and the
word conversion adds one beyond the original arithmetic constructor. -/
def wrapOverhead : Nat := 10

local macro "bound_node " c:term:max g:term:max e:term:max : tactic => `(tactic|
  (unfold narrowWrapNode
   cases ht : intTyOf $c $g $e with
   | none =>
     with_reducible apply obs_pure
     omega
   | some pn =>
     rcases pn with ⟨p, n⟩
     have hc := cost_le (tyName .int n)
     dsimp only
     simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false,
       Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_bind]
     repeat' first
       | split
       | contradiction
       | (with_reducible apply obs_pure
          simp_all only [RawExpr.unop.injEq, RawExpr.binop.injEq, height, heights, cost_uint, cost_int, wrapOverhead]
          omega)
       | (with_reducible exact obs_throw)
       | (with_reducible exact obs_throw_bind)
       | (with_reducible apply obs_any; intro value)
       ))

variable [FreshNames]

private theorem wrap_add (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .add a b))
      (fun out => height out ≤ height (.binop .add a b) + wrapOverhead) := by
  bound_node C Γ (.binop .add a b)

private theorem wrap_sub (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .sub a b))
      (fun out => height out ≤ height (.binop .sub a b) + wrapOverhead) := by
  bound_node C Γ (.binop .sub a b)

private theorem wrap_mul (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .mul a b))
      (fun out => height out ≤ height (.binop .mul a b) + wrapOverhead) := by
  bound_node C Γ (.binop .mul a b)

private theorem wrap_pow (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .pow a b))
      (fun out => height out ≤ height (.binop .pow a b) + wrapOverhead) := by
  bound_node C Γ (.binop .pow a b)

private theorem wrap_div (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .div a b))
      (fun out => height out ≤ height (.binop .div a b) + wrapOverhead) := by
  bound_node C Γ (.binop .div a b)

private theorem wrap_mod (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .mod a b))
      (fun out => height out ≤ height (.binop .mod a b) + wrapOverhead) := by
  bound_node C Γ (.binop .mod a b)

private theorem wrap_lt (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .lt a b))
      (fun out => height out ≤ height (.binop .lt a b) + wrapOverhead) := by
  bound_node C Γ (.binop .lt a b)

private theorem wrap_gt (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .gt a b))
      (fun out => height out ≤ height (.binop .gt a b) + wrapOverhead) := by
  bound_node C Γ (.binop .gt a b)

private theorem wrap_le (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .le a b))
      (fun out => height out ≤ height (.binop .le a b) + wrapOverhead) := by
  bound_node C Γ (.binop .le a b)

private theorem wrap_ge (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .ge a b))
      (fun out => height out ≤ height (.binop .ge a b) + wrapOverhead) := by
  bound_node C Γ (.binop .ge a b)

private theorem wrap_eqB (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .eqB a b))
      (fun out => height out ≤ height (.binop .eqB a b) + wrapOverhead) := by
  bound_node C Γ (.binop .eqB a b)

private theorem wrap_neB (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .neB a b))
      (fun out => height out ≤ height (.binop .neB a b) + wrapOverhead) := by
  bound_node C Γ (.binop .neB a b)

private theorem wrap_and (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .and a b))
      (fun out => height out ≤ height (.binop .and a b) + wrapOverhead) := by
  bound_node C Γ (.binop .and a b)

private theorem wrap_or (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .or a b))
      (fun out => height out ≤ height (.binop .or a b) + wrapOverhead) := by
  bound_node C Γ (.binop .or a b)

private theorem wrap_band (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .band a b))
      (fun out => height out ≤ height (.binop .band a b) + wrapOverhead) := by
  bound_node C Γ (.binop .band a b)

private theorem wrap_bor (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .bor a b))
      (fun out => height out ≤ height (.binop .bor a b) + wrapOverhead) := by
  bound_node C Γ (.binop .bor a b)

private theorem wrap_bxor (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .bxor a b))
      (fun out => height out ≤ height (.binop .bxor a b) + wrapOverhead) := by
  bound_node C Γ (.binop .bxor a b)

private theorem wrap_shl (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .shl a b))
      (fun out => height out ≤ height (.binop .shl a b) + wrapOverhead) := by
  bound_node C Γ (.binop .shl a b)

private theorem wrap_shr (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .shr a b))
      (fun out => height out ≤ height (.binop .shr a b) + wrapOverhead) := by
  bound_node C Γ (.binop .shr a b)

private theorem wrap_addW (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .addW a b))
      (fun out => height out ≤ height (.binop .addW a b) + wrapOverhead) := by
  bound_node C Γ (.binop .addW a b)

private theorem wrap_subW (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .subW a b))
      (fun out => height out ≤ height (.binop .subW a b) + wrapOverhead) := by
  bound_node C Γ (.binop .subW a b)

private theorem wrap_mulW (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .mulW a b))
      (fun out => height out ≤ height (.binop .mulW a b) + wrapOverhead) := by
  bound_node C Γ (.binop .mulW a b)

private theorem wrap_powW (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.binop .powW a b))
      (fun out => height out ≤ height (.binop .powW a b) + wrapOverhead) := by
  bound_node C Γ (.binop .powW a b)

private theorem wrap_unop (C : Contract) (unc : Bool) (Γ : ECtx)
    (op : UnOp) (a : RawExpr) :
    Obs (narrowWrapNode C unc Γ (.unop op a))
      (fun out => height out ≤ height (.unop op a) + wrapOverhead) := by
  bound_node C Γ (.unop op a)

private theorem wrap_other (C : Contract) (unc : Bool) (Γ : ECtx) (e : RawExpr)
    (hb : ∀ op a b, e ≠ .binop op a b) (hu : ∀ op a, e ≠ .unop op a) :
    Obs (narrowWrapNode C unc Γ e) (fun out => height out ≤ height e + wrapOverhead) := by
  cases e with
  | binop op a b => exact False.elim (hb op a b rfl)
  | unop op a => exact False.elim (hu op a rfl)
  | _ =>
    unfold narrowWrapNode
    split <;> (try simp only [pure_bind, ite_self]) <;>
      (with_reducible apply obs_pure; omega)

/-- Every successful node rewrite has bounded extra weighted height,
including the operand duplication in full-width signed division. -/
theorem narrowWrapNode_height_le (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (h : narrowWrapNode C unc Γ e = .ok out) :
    height out ≤ height e + wrapOverhead := by
  suffices hh : Obs (narrowWrapNode C unc Γ e)
      (fun out => height out ≤ height e + wrapOverhead) from hh out h
  cases e with
  | binop op a b =>
    cases op with
    | add => exact wrap_add C unc Γ a b
    | sub => exact wrap_sub C unc Γ a b
    | mul => exact wrap_mul C unc Γ a b
    | pow => exact wrap_pow C unc Γ a b
    | div => exact wrap_div C unc Γ a b
    | mod => exact wrap_mod C unc Γ a b
    | lt => exact wrap_lt C unc Γ a b
    | gt => exact wrap_gt C unc Γ a b
    | le => exact wrap_le C unc Γ a b
    | ge => exact wrap_ge C unc Γ a b
    | eqB => exact wrap_eqB C unc Γ a b
    | neB => exact wrap_neB C unc Γ a b
    | and => exact wrap_and C unc Γ a b
    | or => exact wrap_or C unc Γ a b
    | band => exact wrap_band C unc Γ a b
    | bor => exact wrap_bor C unc Γ a b
    | bxor => exact wrap_bxor C unc Γ a b
    | shl => exact wrap_shl C unc Γ a b
    | shr => exact wrap_shr C unc Γ a b
    | addW => exact wrap_addW C unc Γ a b
    | subW => exact wrap_subW C unc Γ a b
    | mulW => exact wrap_mulW C unc Γ a b
    | powW => exact wrap_powW C unc Γ a b
  | unop op a => exact wrap_unop C unc Γ op a
  | _ =>
    with_reducible apply wrap_other
    all_goals intro op a; first | (intro b h; cases h) | (intro h; cases h)

mutual
private theorem traversal (C : Contract) (unc : Bool) (Γ : ECtx) (e : RawExpr) :
    Obs (narrowPure C unc Γ e) (fun out => height out ≤ 11 * height e) := by
  cases e with
  | binop op a b =>
    rw [narrowPure_binop]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal C unc Γ b)
    intro b' hb out hout
    have hw := narrowWrapNode_height_le C unc Γ (.binop op a' b') out hout
    simp only [height, wrapOverhead] at hw ⊢
    omega
  | unop op a =>
    rw [narrowPure_unop]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha out hout
    have hw := narrowWrapNode_height_le C unc Γ (.unop op a') out hout
    simp only [height, wrapOverhead] at hw ⊢
    omega
  | call f args =>
    rw [narrowPure_call]
    with_reducible apply obs_bind (traversal_list C unc Γ args)
    intro args' hs
    with_reducible apply obs_pure
    simp only [height]
    omega
  | named f ns args =>
    rw [narrowPure_named]
    with_reducible apply obs_bind (traversal_list C unc Γ args)
    intro args' hs
    with_reducible apply obs_pure
    simp only [height]
    omega
  | field a f =>
    rw [narrowPure_field]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_pure
    simp only [height]
    omega
  | incDec op a =>
    rw [narrowPure_incDec]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_pure
    simp only [height]
    omega
  | newArr t a =>
    rw [narrowPure_newArr]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_pure
    simp only [height]
    omega
  | ternary c a b =>
    rw [narrowPure_ternary]
    with_reducible apply obs_bind (traversal C unc Γ c)
    intro c' hc
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal C unc Γ b)
    intro b' hb
    with_reducible apply obs_pure
    simp only [height]
    omega
  | modular op a b k =>
    rw [narrowPure_modular]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal C unc Γ b)
    intro b' hb
    with_reducible apply obs_bind (traversal C unc Γ k)
    intro k' hk
    with_reducible apply obs_pure
    simp only [height]
    omega
  | index a b =>
    rw [narrowPure_index]
    have hp : Obs (do pure (.index (← narrowPure C unc Γ a)
        (← narrowPure C unc Γ b)))
        (fun out => height out ≤ 11 * height (.index a b)) := by
      with_reducible apply obs_bind (traversal C unc Γ a)
      intro a' ha
      with_reducible apply obs_bind (traversal C unc Γ b)
      intro b' hb
      with_reducible apply obs_pure
      simp only [height]
      omega
    repeat' first
      | exact hp
      | (with_reducible apply obs_any; intro value)
      | split
  | num n | name n | bool n | env n | tuple n =>
    rw [narrowPure] <;> first
      | (with_reducible apply obs_pure; omega)
      | (intros; contradiction)
  | assign a b | opAssign op a b =>
    rw [narrowPure] <;> first
      | (with_reducible apply obs_pure; omega)
      | (intros; contradiction)
termination_by sizeOf e

private theorem traversal_list (C : Contract) (unc : Bool) (Γ : ECtx) (es : List RawExpr) :
    Obs (es.mapM (narrowPure C unc Γ)) (fun outs => heights outs ≤ 11 * heights es) := by
  cases es with
  | nil =>
    rw [List.mapM_nil]
    with_reducible apply obs_pure
    simp only [heights, Nat.mul_zero, Nat.le_refl]
  | cons a args =>
    rw [List.mapM_cons]
    with_reducible apply obs_bind (traversal C unc Γ a)
    intro a' ha
    with_reducible apply obs_bind (traversal_list C unc Γ args)
    intro args' hs
    with_reducible apply obs_pure
    simp only [heights]
    omega
termination_by sizeOf es
end

/-- The actual bottom-up traversal multiplies weighted height by at most eleven. -/
theorem narrowPure_height_le (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ (wrapOverhead + 1) * height e :=
  traversal C unc Γ e out h

/-- Argument traversal bounds the maximum, including empty and duplicated lists. -/
theorem narrowPure_heights_le (C : Contract) (unc : Bool) (Γ : ECtx)
    (es outs : List RawExpr) (h : es.mapM (narrowPure C unc Γ) = .ok outs) :
    heights outs ≤ (wrapOverhead + 1) * heights es :=
  traversal_list C unc Γ es outs h

end Solidity.ElabNarrowBounds
