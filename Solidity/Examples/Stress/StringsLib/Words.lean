import Solidity.Semantics.AllocBytes
import Solidity.Semantics.RunAccel

/-!
# `uint` operators, evaluated on natural numbers

For the direct proofs about the strings of the StringsLib stress test: an operator on two words
below `2^256` gives the word of the natural number its result is (`ev_op`, `ev_cmp`).
-/

namespace Solidity.StringsLib
variable {C : Contract} {Γ : Ctx}

/-- `n` as a word. -/
abbrev U (n : Nat) : PrimTy.uint.Denote := uintOfNat n

theorem U_toNat {n : Nat} (h : n < 2 ^ 256) : (U n).1.toNat = n := by rw [uintOfNat_val h]; rfl

theorem word_U (w : PrimTy.uint.Denote) : w = U w.1.toNat ∧ w.1.toNat < 2 ^ 256 := by
  have h := w.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  have h2 : w.1.toNat < 2 ^ 256 := by omega
  exact ⟨Subtype.ext (by rw [uintOfNat_val h2]; omega), h2⟩

theorem ofInt_U {z : Int} {n : Nat} (hn : n < 2 ^ 256) (e : z = n) :
    PrimTy.uint.ofInt? z = some (U n) := by
  subst e
  have h : PrimTy.uint.inRange (n : Int) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  rw [PrimTy.ofInt?, dif_pos h]
  exact congrArg some (Subtype.ext (uintOfNat_val hn).symm)

theorem ev_lit {σ : State C Γ} (n : Nat) {z : Int} {h : PrimTy.uint.inRange z = true} (e : z = n) :
    (Val.simple (.lit z h) : Val C Γ .uint).evalT σ = .ok (U n) := by
  subst e
  have : n < 2 ^ 256 := by simp only [PrimTy.inRange, decide_eq_true_eq] at h; omega
  exact congrArg Except.ok (Subtype.ext (uintOfNat_val this).symm)

theorem ev_op {σ : State C Γ} {op : BinOp} {h : op.accepts .uint = true} {hq : op.ret .uint = .uint}
    {a b : Val C Γ .uint} {x y : Nat} {z : Int} (n : Nat) (ha : a.evalT σ = .ok (U x))
    (hb : b.evalT σ = .ok (U y)) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hz : op.arithInt x y = some z) (e : z = n) (hn : n < 2 ^ 256) :
    (Val.binop op h hq a b).evalT σ = .ok (U n) := by
  cases op <;> first
    | exact absurd hq (by decide)
    | (show (a.evalT σ >>= _) = _
       rw [ha]
       show (b.evalT σ >>= _) = _
       rw [hb]
       simp only [bind, Except.bind, BinOp.evalT, BinOp.evalNum, uintOfNat_val hx, uintOfNat_val hy,
         hz, Option.bind_some, ofInt_U hn e, TRes.ofOpt])

/-- A `uint` local, a numeral and an operator, their checks decided. -/
abbrev loc (i : Idx Γ (.val .uint)) : Val C Γ .uint := .simple (.local i)
abbrev num (n : Int) (h : PrimTy.uint.inRange n = true := by rfl) : Val C Γ .uint := .simple (.lit n h)
abbrev bin (o : BinOp) (a b : Val C Γ .uint) (h : o.accepts .uint = true := by rfl)
    (hq : o.ret .uint = .uint := by rfl) : Val C Γ .uint := .binop o h hq a b
abbrev cmp (o : BinOp) (a b : Val C Γ .uint) (h : o.accepts .uint = true := by rfl)
    (hq : o.ret .uint = .bool := by rfl) : Val C Γ .bool := .binop o h hq a b

theorem wrap_eq {z : Int} {n : Nat} (hn : n < 2 ^ 256) (e : z = n) : z % Semantics.uintBound = n := by
  subst e
  have hb : Semantics.uintBound = ((2 ^ 256 : Nat) : Int) := rfl
  exact Int.emod_eq_of_lt (by omega) (by rw [hb]; exact Int.ofNat_lt.2 hn)

theorem ev_cmp {σ : State C Γ} {a b : Val C Γ .uint} {x y : Nat}
    (ha : a.evalT σ = .ok (U x)) (hb : b.evalT σ = .ok (U y)) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (cmp .ge a b).evalT σ = .ok (decide (y ≤ x) : Bool) ∧
      (cmp .gt a b).evalT σ = .ok (decide (y < x) : Bool) ∧
      (cmp .lt a b).evalT σ = .ok (decide (x < y) : Bool) ∧
      (cmp .neB a b).evalT σ = .ok (!decide (x = y) : Bool) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (show (a.evalT σ >>= _) = _; rw [ha]; show (b.evalT σ >>= _) = _; rw [hb]
     simp only [bind, Except.bind, BinOp.evalT, BinOp.evalNum, uintOfNat_val hx, uintOfNat_val hy,
       TRes.ofOpt, Int.ofNat_le, Int.ofNat_lt, Int.ofNat_inj])

end Solidity.StringsLib
