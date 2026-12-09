import Solidity.Frontend.SolcJson.Body

/-!
# A total `constVal`

`ConstValTotal.constVal` follows the `partial def constVal` of `Body.lean` node
kind by node kind, but terminates by `sizeOf`: every recursive call is on an
object field or on the single tuple component of its argument. The literal,
unary and binary steps are the separate total functions `constLiteral`,
`constUnary` and `constBinary`. Each node kind has its defining equation, and
every successful result is canonical: `0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1`,
the unfolded form of `Interfaces.FrontendValidation.Canonical`.

Nothing imports this module yet; the swap step moves it into `Body.lean` under
the public name and removes the duplicated bit helpers.
-/

namespace Solidity.Frontend.SolcJson.ConstValTotal

open Lean (Json)

/-- Infinite two's-complement operations before contextual Solidity widths. -/
def constAnd : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def constOr : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))
  | .ofNat a, .negSucc b => .negSucc (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

def constXor : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

/-- A child reached through an object field is smaller than its parent. -/
theorem getObjVal_sizeOf_lt {j v : Json} {k : String} (h : j.getObjVal? k = .ok v) :
    sizeOf v < sizeOf j := by
  have tree : ∀ {t : Std.DTreeMap.Internal.Impl String (fun _ => Json)},
      Std.DTreeMap.Internal.Impl.Const.get? t k = some v → sizeOf v < sizeOf t := by
    intro t
    induction t with
    | leaf => simp [Std.DTreeMap.Internal.Impl.Const.get?]
    | inner _ _ _ _ _ ihl ihr =>
      simp only [Std.DTreeMap.Internal.Impl.Const.get?]
      split
      · intro h; have := ihl h; simp; omega
      · intro h; have := ihr h; simp; omega
      · intro h; cases h; simp; omega
  cases j with
  | obj kvs =>
    simp only [Json.getObjVal?] at h
    split at h
    · rename_i hv
      cases h
      have := tree (t := kvs.inner.inner) hv
      cases kvs with | mk inner => cases inner with | mk i => simp at this ⊢; omega
    · cases h
  | _ => simp [Json.getObjVal?] at h <;> cases h

/-- An element of the array at a field is smaller than the node. -/
theorem arr_sizeOf_lt {j c : Json} {k : String} {xs : Array Json} (h : J.arr? j k = some xs)
    (hm : c ∈ xs) : sizeOf c < sizeOf j := by
  simp only [J.arr?, J.opt, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, ha⟩ := h
  have := Array.sizeOf_lt_of_mem hm
  split at hv
  · cases hv
  · rename_i w _ hw; cases hv
    have := getObjVal_sizeOf_lt hw
    cases v <;> simp [Json.getArr?, Except.toOption, pure, Except.pure] at ha
    subst ha; simp at *; omega
  · cases hv

/-- The only component of a one-element `components` array. -/
def constComponent? (j : Json) : Option Json :=
  (J.arr? j "components").bind fun xs => if xs.size = 1 then xs[0]? else none

/-- `constComponent?` is the `some #[c]` pattern of the partial definition. -/
theorem constComponent?_eq (j : Json) :
    constComponent? j = match J.arr? j "components" with
      | some #[c] => some c
      | _ => none := by
  unfold constComponent?
  cases J.arr? j "components" with
  | none => rfl
  | some xs =>
    obtain ⟨l⟩ := xs
    rcases l with _ | ⟨c, _ | ⟨d, t⟩⟩ <;> rfl

/-- The only component is smaller than its tuple. -/
theorem constComponent_sizeOf_lt {j c : Json} (h : constComponent? j = some c) :
    sizeOf c < sizeOf j := by
  simp only [constComponent?, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hx, hc⟩ := h
  split at hc
  · exact arr_sizeOf_lt hx (Array.mem_of_getElem? hc)
  · cases hc

/-- The value of a `Literal` node, scaled by its subdenomination. -/
def constLiteral (j : Json) : Option Q := do
  let v ← J.str? j "value"
  let q ← parseRational v
  match J.opt j "subdenomination" with
  | some (.str u) => Q.mul q (Q.ofInt (← unitFactor? u))
  | _ => pure q

/-- A unary operator applied to a constant operand. -/
def constUnary (op : Option String) (a : Q) : Option Q :=
  match op with
  | some "-" => pure { a with num := - a.num }
  | some "~" => do pure (Q.ofInt (- (← a.int?) - 1))
  | _ => none

/-- A binary operator applied to constant operands, with rational remainder
taking the dividend's sign. -/
def constBinary (op : Option String) (a b : Q) : Option Q :=
  let nat (q : Q) : Option Nat := do
    let n ← q.int?
    if n < 0 then none else pure n.toNat
  match op with
  | some "+" => a.add b
  | some "-" => a.sub b
  | some "*" => a.mul b
  | some "/" => a.div b
  | some "%" =>
    if b.num == 0 then none else
      Q.make ((a.num * b.den).tmod (b.num * a.den)) (a.den * b.den)
  | some "**" => a.pow b
  | some "&" => do pure (Q.ofInt (constAnd (← a.int?) (← b.int?)))
  | some "|" => do pure (Q.ofInt (constOr (← a.int?) (← b.int?)))
  | some "^" => do pure (Q.ofInt (constXor (← a.int?) (← b.int?)))
  | some "<<" => do
    let x ← a.int?
    let k ← nat b
    if k ≥ 2 ^ 32 then none
    else if x == 0 then pure (Q.ofInt 0)
    else if k > 4096 then none else pure (Q.ofInt (x * 2 ^ k))
  | some ">>" => do
    let x ← a.int?
    let k ← nat b
    if k ≥ 2 ^ 32 then none
    else if k ≥ Nat.log2 x.natAbs + 1 then pure (Q.ofInt (if x < 0 then -1 else 0))
    else pure (Q.ofInt (x >>> k))
  | _ => none

/-- Solc's exact literal arithmetic, including signed bit operations and
rational remainder with the dividend's sign. Total: every recursive call is on
a part of `j` (a field or the single tuple component), so it terminates by
`sizeOf`. -/
def constVal (j : Json) : Option Q :=
  match J.kind j with
  | "Literal" => constLiteral j
  | "TupleExpression" =>
    match h : constComponent? j with
    | some c =>
      have := constComponent_sizeOf_lt h
      constVal c
    | none => none
  | "UnaryOperation" =>
    match h : j.getObjVal? "subExpression" with
    | .ok s =>
      have := getObjVal_sizeOf_lt h
      (constVal s).bind (constUnary (J.str? j "operator"))
    | .error _ => none
  | "BinaryOperation" =>
    match hl : j.getObjVal? "leftExpression" with
    | .ok l =>
      have := getObjVal_sizeOf_lt hl
      (constVal l).bind fun a =>
        match hr : j.getObjVal? "rightExpression" with
        | .ok r =>
          have := getObjVal_sizeOf_lt hr
          (constVal r).bind (constBinary (J.str? j "operator") a)
        | .error _ => none
    | .error _ => none
  | _ => none
termination_by sizeOf j

/-! ## Defining equations -/

theorem constVal_literal {j : Json} (h : J.kind j = "Literal") :
    constVal j = constLiteral j := by
  rw [constVal]; simp [h]

theorem constVal_tuple {j : Json} (h : J.kind j = "TupleExpression") :
    constVal j = (constComponent? j).bind constVal := by
  rw [constVal]; simp only [h]; split <;> simp_all <;> split <;> simp_all

theorem constVal_unary {j : Json} (h : J.kind j = "UnaryOperation") :
    constVal j = ((j.getObjVal? "subExpression").toOption.bind constVal).bind
      (constUnary (J.str? j "operator")) := by
  rw [constVal]; simp only [h]
  split <;> simp_all [Except.toOption] <;> split <;> simp_all

theorem constVal_binary {j : Json} (h : J.kind j = "BinaryOperation") :
    constVal j = ((j.getObjVal? "leftExpression").toOption.bind constVal).bind fun a =>
      ((j.getObjVal? "rightExpression").toOption.bind constVal).bind
        (constBinary (J.str? j "operator") a) := by
  rw [constVal]; simp only [h]
  split <;> simp_all [Except.toOption] <;> split <;> simp_all
  congr; funext a; split <;> simp_all

theorem constVal_other {j : Json} (hl : J.kind j ≠ "Literal")
    (ht : J.kind j ≠ "TupleExpression") (hu : J.kind j ≠ "UnaryOperation")
    (hb : J.kind j ≠ "BinaryOperation") : constVal j = none := by
  rw [constVal]; split <;> simp_all

/-! ## Canonical results -/

/-- `Q.make` refuses a zero denominator and otherwise reduces. -/
theorem make_canonical {n d : Int} {q : Q} (h : Q.make n d = some q) :
    d ≠ 0 ∧ 0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  unfold Q.make at h
  split at h
  · cases h
  · rename_i hd
    cases h
    have hd : d ≠ 0 := by simpa using hd
    have hpos : 0 < Nat.gcd n.natAbs d.natAbs :=
      Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hd)
    have hdvd : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ (if d < 0 then -1 else 1) * n := by
      exact Int.dvd_trans (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)) (Int.dvd_mul_left _ _)
    refine ⟨hd, ?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Nat.gcd_dvd_right _ _)) hpos
    · rw [Int.natAbs_ediv_of_dvd hdvd, Int.natAbs_mul, Int.natAbs_natCast]
      have hs : (if d < 0 then (-1 : Int) else 1).natAbs = 1 := by split <;> rfl
      rw [hs, Nat.one_mul]
      exact Nat.coprime_div_gcd_div_gcd hpos

theorem ofInt_canonical (n : Int) :
    0 < (Q.ofInt n).den ∧ Nat.gcd (Q.ofInt n).num.natAbs (Q.ofInt n).den = 1 :=
  ⟨Nat.one_pos, Nat.gcd_one_right _⟩

/-- A power of a canonical base is canonical; a negative power reduces. -/
theorem pow_canonical {a e q : Q} (ha : 0 < a.den ∧ Nat.gcd a.num.natAbs a.den = 1)
    (h : Q.pow a e = some q) : 0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  simp only [Q.pow, bind, Option.bind] at h
  split at h
  · cases h
  · simp only [pure] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (cases h; exact ofInt_canonical _)
      | exact (make_canonical h).2
      | (cases h
         exact ⟨Nat.pow_pos ha.1, by rw [Int.natAbs_pow]; exact Nat.Coprime.pow _ _ ha.2⟩)

/-- An invariant of each step holds after a string fold. -/
theorem foldlAux_inv {α : Type} (P : α → Prop) (f : α → Char → α)
    (hf : ∀ a c, P a → P (f a c)) (s : String) (stop i : String.Pos) (a : α) (ha : P a) :
    P (String.foldlAux f s stop i a) := by
  fun_induction String.foldlAux f s stop i a with
  | case1 i a _ _ ih => exact ih (hf _ _ ha)
  | case2 => exact ha

/-- Every literal value is reduced. -/
theorem parseRational_canonical {s : String} {q : Q} (h : parseRational s = some q) :
    0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  unfold parseRational at h
  dsimp only at h
  split at h
  · have := foldlAux_inv (fun acc : Option Q => ∀ a, acc = some a → a.den = 1) _
      (fun acc c hacc a ha => by
        cases acc with
        | none => cases ha
        | some x =>
          simp only [bind, Option.bind, pure] at ha
          repeat' split at ha
          all_goals first | cases ha; rfl | cases ha)
      _ _ _ _ (fun a ha => by cases ha; rfl) q h
    exact ⟨by omega, by rw [this]; exact Nat.gcd_one_right _⟩
  · simp only [bind, Option.bind, pure] at h
    repeat' ((try dsimp only at h); split at h)
    all_goals first
      | cases h; done
      | (cases h; exact ofInt_canonical _)
      | exact (make_canonical h).2

theorem constLiteral_canonical {j : Json} {q : Q} (h : constLiteral j = some q) :
    0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  simp only [constLiteral, bind, Option.bind, pure] at h
  repeat' ((try dsimp only at h); split at h)
  all_goals first
    | cases h; done
    | exact (make_canonical h).2
    | (cases h; exact parseRational_canonical (by assumption))

theorem constUnary_canonical {op : Option String} {a q : Q}
    (ha : 0 < a.den ∧ Nat.gcd a.num.natAbs a.den = 1) (h : constUnary op a = some q) :
    0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  simp only [constUnary, bind, Option.bind, pure] at h
  repeat' ((try dsimp only at h); split at h)
  all_goals first
    | cases h; done
    | (cases h; exact ofInt_canonical _)
    | (cases h; simpa [Int.natAbs_neg] using ha)

theorem constBinary_canonical {op : Option String} {a b q : Q}
    (ha : 0 < a.den ∧ Nat.gcd a.num.natAbs a.den = 1) (h : constBinary op a b = some q) :
    0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  simp only [constBinary, bind, Option.bind, pure] at h
  repeat' ((try dsimp only at h); split at h)
  all_goals first
    | cases h; done
    | (cases h; exact ofInt_canonical _)
    | exact (make_canonical h).2
    | exact pow_canonical ha h

/-- Every compile-time constant solc's JSON yields is in lowest terms with a
positive denominator. -/
theorem constVal_canonical {j : Json} {q : Q} (h : constVal j = some q) :
    0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 := by
  revert q
  fun_induction constVal j <;> intro q h
  all_goals first
    | cases h; done
    | exact constLiteral_canonical h
    | (rename_i ih; exact ih h)
    | (rename_i ih
       obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
       exact constUnary_canonical (ih ha) h)
    | (rename_i ihl ihr
       obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
       split at h
       · obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.mp h
         exact constBinary_canonical (ihl ha) h
       · cases h)

end Solidity.Frontend.SolcJson.ConstValTotal
