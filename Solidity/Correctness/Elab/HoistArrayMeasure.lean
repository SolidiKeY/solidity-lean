import Solidity.Correctness.Elab.HoistArrayCongruence
import Solidity.Syntax.Elab.MeasureV2

/-! Loop counts and V2 heights of the exact production array callbacks.
These bounds do not assert strict V2 descent or stability of the knot. -/
namespace Solidity.ElabAgree
open ElabLoopMeasure ElabCallHeight ElabV2

private theorem writes_count (xs : List (RawExpr × Nat)) (x : String) :
    listCount (xs.map fun (a, i) => .assign (.index (.name x) (.num i)) a) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, listCount, stmtCount, Nat.zero_add, ih]

private theorem writes_height (xs : List (RawExpr × Nat)) (x : String) (n : Nat)
    (hn : 2 ≤ n) (ha : ∀ a ∈ xs, height a.1 ≤ n) :
    listHeight (xs.map fun (a, i) => .assign (.index (.name x) (.num i)) a) ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have head := ha a (by simp)
    have tail := ih (fun b hb => ha b (by simp [hb]))
    simp only [List.map_cons, listHeight, stmtHeight, RawStmt.exprs, heights, height] at *
    omega

/-- The fixed allocation and every indexed write contain no source loops. -/
theorem inlineArrayBody_loopCount (T : RawTy) (args : List RawExpr) (x : String) :
    listCount (inlineArrayBody T args x) = 0 := by
  simpa only [inlineArrayBody, listCount, stmtCount, Nat.zero_add] using
    writes_count args.zipIdx x

/-- The index target has height two; the operands retain their original heights. -/
theorem inlineArrayBody_height (T : RawTy) (args : List RawExpr) (x : String) :
    listHeight (inlineArrayBody T args x) ≤ max 2 (heights args) := by
  have hw := writes_height args.zipIdx x (max 2 (heights args)) (Nat.le_max_left _ _)
    (fun a ha => Nat.le_trans (mem_height_le (List.fst_mem_of_mem_zipIdx ha))
      (Nat.le_max_right _ _))
  simpa only [inlineArrayBody, listHeight, stmtHeight, RawStmt.exprs, Option.toList,
    heights, Nat.zero_max] using hw

/-- Dynamic allocation and literal indexed writes contain no source loops. -/
theorem bytesLiteralBody_loopCount (bs : List Nat) (x : String) :
    listCount (bytesLiteralBody bs x) = 0 := by
  have h : ∀ xs : List (Nat × Nat),
      listCount (xs.map fun (b, i) => .assign (.index (.name x) (.num i)) (.num b)) = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, listCount, stmtCount, Nat.zero_add, ih]
  simpa only [bytesLiteralBody, listCount, stmtCount, Nat.zero_add] using h bs.zipIdx

/-- The allocation already has height two, including for the empty recognized literal. -/
theorem bytesLiteralBody_height (bs : List Nat) (x : String) :
    listHeight (bytesLiteralBody bs x) = 2 := by
  have h : ∀ xs : List (Nat × Nat),
      listHeight (xs.map fun (b, i) => .assign (.index (.name x) (.num i)) (.num b)) ≤ 2 := by
    intro xs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      simp only [List.map_cons, listHeight, stmtHeight, RawStmt.exprs, heights, height] at *
      omega
  have hw := h bs.zipIdx
  simp only [bytesLiteralBody, listHeight, stmtHeight, RawStmt.exprs, Option.toList,
    heights, height] at *
  omega

end Solidity.ElabAgree
