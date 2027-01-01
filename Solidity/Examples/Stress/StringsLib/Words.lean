import Solidity.Calculus.LoopFrames.Programs
import Solidity.Examples.TotalSpecs.SliceCopy
import Solidity.Semantics.AllocBytes
import Solidity.Semantics.RunAccel

/-!
# `uint` operators, evaluated on natural numbers

For the direct proofs about the strings of the StringsLib stress test: an operator on two words
below `2^256` gives the word of the natural number its result is (`ev_op`, `ev_cmp`).
-/

namespace Solidity.StringsLib
export LoopFrames (num loc)
variable {C : Contract} {Γ : Ctx}

/-- `n` as a word. -/
abbrev U (n : Nat) : PrimTy.uint.Denote := uintOfNat n

theorem U_toNat {n : Nat} (h : n < 2 ^ 256) : (U n).1.toNat = n := by rw [uintOfNat_val h]; rfl

theorem word_U (w : PrimTy.uint.Denote) : w = U w.1.toNat ∧ w.1.toNat < 2 ^ 256 := by
  have h := w.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at h
  have h2 : w.1.toNat < 2 ^ 256 := by omega
  exact ⟨Subtype.ext (by rw [uintOfNat_val h2]; omega), h2⟩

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
         hz, Option.bind_some, Examples.TotalSpecs.SliceCopy.ofInt?_nat e hn, TRes.ofOpt])

/-- A comparison on `uint`, its checks decided. -/
abbrev cmp (o : BinOp) (a b : Val C Γ .uint) (h : o.accepts .uint = true := by rfl)
    (hq : o.ret .uint = .bool := by rfl) : Val C Γ .bool := .binop o h hq a b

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
