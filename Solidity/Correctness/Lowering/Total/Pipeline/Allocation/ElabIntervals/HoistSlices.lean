import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-! Counter floors of the byte, slice and array arms of `hoistWith`
(`#bytesIndex`, `#sliceIndex`, `#sliceAt`, `#sliceLength`, `#sliceDecode`,
`#sliceCopy`, `#array`) from the floors of only the two record fields they call,
`rc.hoist` and `rc.elabStmtsP` (`SliceFloors`). The framework's
`hoistWith_*_above` for these heads assume all of `HoistFloors`; these exports
narrow that premise and keep the folded-head premise. The callback floors stay
local obligations: discharging them for the tied recursion belongs to the
allocation lane. `sliceElementCopy` is reused through the framework's
`sliceElementCopy_above`, proved from its implementation. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Semantics

/-- The floors of the record fields the seven byte, slice and array arms call. -/
structure SliceFloors [FreshNames] (C : Contract) (n : Nat) (rc : ElabRec C) : Prop where
  hoist : ∀ e, Above n (rc.hoist e)
  elabStmtsP : ∀ ss, Above n (rc.elabStmtsP ss)

theorem HoistFloors.toSliceFloors [FreshNames] {C : Contract} {n : Nat} {rc : ElabRec C}
    (hr : HoistFloors C n rc) : SliceFloors C n rc :=
  ⟨hr.hoist, hr.elabStmtsP⟩

-- One `Above` step over the arm's `do` block: a trimmed copy of the framework's
-- `above_one`, which is `local` there, restricted to the helpers these arms
-- call (`k1`…`k5` are unhygienic).
set_option linter.tactic.unusedName false
namespace HoistSlicesTactics
scoped syntax "slice_one" : tactic
set_option hygiene false in
scoped macro_rules | `(tactic| slice_one) => `(tactic| (first
  | (extract_lets +onlyGivenNames jp
     first
     | (first | have kjp2 := kjp | skip
        have kjp : ∀ y, Above n (jp y) := by
          intro y; dsimp -zeta -zetaHave only [jp]; clear jp; repeat' slice_one
        clear_value jp; revert jp; intro _ kjp)
     | (dsimp -zeta -zetaHave only [jp]; clear jp))
  | with_reducible exact above_pure _ _ | with_reducible exact above_throw _ _
  | with_reducible apply kjp | with_reducible apply kjp2
  | with_reducible refine above_read fun sc => ?_
  | with_reducible refine above_bind ?_ fun _ => ?_
  | with_reducible refine above_ite (fun _ => ?_) (fun _ => ?_)
  | with_reducible intro _
  | with_reducible exact above_of_keeps (keeps_freshCapture _) _
  | with_reducible exact above_of_keeps (keeps_lift _) _
  | with_reducible exact ctx_above _ | with_reducible exact nctx_above _
  | with_reducible apply k1 | with_reducible apply k2 | with_reducible apply k3
  | with_reducible apply k4 | with_reducible apply k5
  | split | dsimp -zeta -zetaHave only))

-- A literal-headed call arm: `split` decides the string match; the other
-- alternatives' equations are contradictory.
set_option hygiene false in
scoped macro "slice_arm" : tactic => `(tactic| (
  have k1 := hr.hoist; have k2 := hr.elabStmtsP; have k3 := captureExpr_above C n
  have k4 := checkIn_above C n; have k5 := sliceElementCopy_above n
  unfold hoistWith
  refine above_liftM_bind fun s0 hs0 => ?_
  rw [he] at hs0; cases hs0
  split
  all_goals (first
    | (rename_i hq; simp at hq; done)
    | (exfalso; injection ‹RawExpr.call _ _ = RawExpr.call _ _› with h1 h2; subst h1 h2
       solve_by_elim)
    | repeat' slice_one)))

end HoistSlicesTactics

open scoped HoistSlicesTactics

section
variable [FreshNames] (C : Contract) (n : Nat) (rc : ElabRec C)

/-- `b[i]` of a `bytesN`: held base and index, bounds check, shifted byte. -/
theorem hoistWith_bytesIndex_slice_above (hr : SliceFloors C n rc) (e : RawExpr) (b i : RawExpr) (k : Nat)
    (he : e.foldConst = .ok (.call "#bytesIndex" [b, i, .num k])) :
    Above n (hoistWith C rc e) := by
  slice_arm
/-- A slice read: a direct index, or one captured in a fresh `uint`. -/
theorem hoistWith_sliceIndex_slice_above (hr : SliceFloors C n rc) (e : RawExpr) (o l k p : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceIndex" [o, l, k, p])) :
    Above n (hoistWith C rc e) := by
  slice_arm
/-- An inline view opened at a fresh name, its prelude, then the read. -/
theorem hoistWith_sliceAt_slice_above (hr : SliceFloors C n rc) (e : RawExpr) (v k : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceAt" [v, k])) :
    Above n (hoistWith C rc e) := by
  slice_arm
theorem hoistWith_sliceLength_slice_above (hr : SliceFloors C n rc) (e : RawExpr) (v : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceLength" [v])) :
    Above n (hoistWith C rc e) := by
  slice_arm
theorem hoistWith_sliceDecode_slice_above (hr : SliceFloors C n rc) (e : RawExpr) (v : RawExpr) (r : List RawExpr)
    (he : e.foldConst = .ok (.call "#sliceDecode" (v :: r))) :
    Above n (hoistWith C rc e) := by
  slice_arm
/-- A slice copy: shape refusals, three fresh names, a fresh array and the
element copies (`sliceElementCopy`), all as one generated block. -/
theorem hoistWith_sliceCopy_slice_above (hr : SliceFloors C n rc) (e : RawExpr) (v : RawExpr)
    (he : e.foldConst = .ok (.call "#sliceCopy" [v])) :
    Above n (hoistWith C rc e) := by
  slice_arm
/-- An inline array: its element type, a fresh fixed array, its writes. -/
theorem hoistWith_array_slice_above (hr : SliceFloors C n rc) (e : RawExpr) (as : List RawExpr)
    (he : e.foldConst = .ok (.call "#array" as)) :
    Above n (hoistWith C rc e) := by
  slice_arm

/-- The seven heads these exports cover, exactly as `hoistWith` matches them. -/
def SliceArm (s : RawExpr) : Prop :=
  (∃ b i k, s = .call "#bytesIndex" [b, i, .num k]) ∨
  (∃ o l k p, s = .call "#sliceIndex" [o, l, k, p]) ∨
  (∃ v k, s = .call "#sliceAt" [v, k]) ∨ (∃ v, s = .call "#sliceLength" [v]) ∨
  (∃ v r, s = .call "#sliceDecode" (v :: r)) ∨ (∃ v, s = .call "#sliceCopy" [v]) ∨
  (∃ as, s = .call "#array" as)

/-- **Every byte, slice and array arm keeps a floor `rc.hoist` and
`rc.elabStmtsP` keep.** -/
theorem hoistWith_sliceArm_above (hr : SliceFloors C n rc) (e s : RawExpr) (he : e.foldConst = .ok s)
    (hs : SliceArm s) : Above n (hoistWith C rc e) := by
  rcases hs with ⟨b, i, k, rfl⟩ | ⟨o, l, k, p, rfl⟩ | ⟨v, k, rfl⟩ | ⟨v, rfl⟩ | ⟨v, r, rfl⟩ |
    ⟨v, rfl⟩ | ⟨as, rfl⟩
  · exact hoistWith_bytesIndex_slice_above C n rc hr e b i k he
  · exact hoistWith_sliceIndex_slice_above C n rc hr e o l k p he
  · exact hoistWith_sliceAt_slice_above C n rc hr e v k he
  · exact hoistWith_sliceLength_slice_above C n rc hr e v he
  · exact hoistWith_sliceDecode_slice_above C n rc hr e v r he
  · exact hoistWith_sliceCopy_slice_above C n rc hr e v he
  · exact hoistWith_array_slice_above C n rc hr e as he

end

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
