import Solidity.Frontend.SolcJson.Body

/-!
# `constVal` is total and canonical

The defining equation of `Frontend.constVal` for each node kind, and the proof
that every successful result is in lowest terms with a positive denominator:
`0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1`, the unfolded form of
`Interfaces.FrontendValidation.Canonical` (clause 7 of its `RationalChecks`).
The helper definitions live in `Body.lean` under `Frontend.ConstVal`.
-/

namespace Solidity.Frontend.ConstVal

open Lean (Json)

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

end Solidity.Frontend.ConstVal
