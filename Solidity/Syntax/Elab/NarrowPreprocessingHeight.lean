import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabCallHeight

open Semantics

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
  have hb := height_pos b
  have intCost : cost "int" = 1 := rfl
  have uintCost : cost "uint" = 1 := rfl
  simp only [height, heights, intCost, uintCost, Nat.max_zero]
  omega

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

-- Keep each constructor proof separate so its checking budget stays local.
local macro "wrap_binary " name:ident op:term : command => `(command|
  private theorem $name (C : Contract) (unc : Bool) (Γ : ECtx) (a b : RawExpr) :
      Obs (narrowWrapNode C unc Γ (.binop $op a b))
        (fun out => height out ≤ height (.binop $op a b) + wrapOverhead) := by
    bound_node C Γ (.binop $op a b))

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
theorem narrowWrapNode_height_le_fresh (C : Contract) (unc : Bool) (Γ : ECtx)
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

end Solidity.ElabNarrowBounds
