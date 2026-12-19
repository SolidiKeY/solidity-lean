import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistSlices

/-! Controls of the byte, slice and array arms of the production `hoistWith`
with instrumented callbacks (`hoist` is the identity; `elabStmtsP` declares
each `decl`). Each `#guard` names the counter after the run, from 4, and the
result name or the exact refusal. They check routing and allocation, not the
whole-run induction for the partial knot. The kernel controls instantiate the
exports at a record that breaks `HoistFloors` yet keeps `SliceFloors`, and once
through `HoistFloors.toSliceFloors`. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistSlices

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

private def C : Contract := { vars := [] }

private def Γ0 : ECtx :=
  [("prims", .mem (.array (.prim .uint))),
   ("rows", .mem (.array (.ref (.fixed (.prim .uint) 2)))),
   ("nested", .mem (.array (.ref (.array (.prim .uint))))),
   ("flag", .val .bool 1), ("b4", .val .uint 4), ("u", .val .uint 256), ("u8", .val .uint 8)]

private def rc : ElabRec C :=
  { (default : ElabRec C) with
    hoist := fun e => pure ([], e)
    elabStmtsP := fun ss => do
      for s in ss do
        if let .decl _ x _ := s then
          modify fun (Γ, k) => ((x, .val .uint 32) :: Γ, k)
      pure [] }

private def observe (e : RawExpr) : String :=
  match run (hoistWith C rc e) { funs := [] } (Γ0, 4) {} with
  | .error msg => msg
  | .ok (((_, r), (_, k)), _) => s!"{k} {match r with | .name x => x | _ => "_"}"

private def desc (b : String) : RawExpr := .call "#sliceDesc" [.name b, .num 1, .num 3]

-- Fresh allocations: an inline array, a slice copy (`L`, `j`, the result),
-- and a fixed-row element copy (two more names per `sliceElementCopy`).
#guard observe (.call "#array" [.num 1, .num 2]) == "5 mv4"
#guard observe (.call "#sliceCopy" [desc "prims"]) == "8 mv7"
#guard observe (.call "#sliceCopy" [desc "rows"]) == "10 mv7"
-- Opened views: one fresh name each (the result is the recursive `hoist`'s).
#guard observe (.call "#sliceAt" [desc "prims", .num 1]) == "5 _"
#guard observe (.call "#sliceLength" [desc "prims"]) == "5 _"
#guard observe (.call "#sliceDecode" [desc "prims", .name "uint"]) == "5 _"
-- A literal or `uint256` name index is read directly; another is captured once.
#guard observe (.call "#sliceIndex" [.num 1, .num 2, .num 1, .num 9]) == "4 _"
#guard observe (.call "#sliceIndex" [.num 1, .num 2, .name "u", .num 9]) == "4 _"
#guard observe (.call "#sliceIndex" [.num 1, .num 2, .name "u8", .num 9]) == "5 _"
#guard observe (.call "#sliceIndex" [.num 1, .num 2, .binop .add (.num 0) (.name "q"), .num 9]) == "5 _"
-- `b[i]` of a `bytesN` holds its non-literal base once.
#guard observe (.call "#bytesIndex" [.name "b4", .num 1, .num 4]) == "5 _"
-- Refusals: shape and type errors of these arms and of `sliceElementCopy`.
#guard observe (.call "#array" []) == "an inline array is nonempty"
#guard observe (.call "#sliceCopy" [desc "nested"]) ==
  "sliceReferenceCopyUnsupported: a slice reference element needs a fixed primitive row; other reference shapes are refused"
#guard observe (.call "#sliceCopy" [desc "flag"]) == "a slice copy needs a dynamic calldata array"
#guard observe (.call "#sliceCopy" [.name "prims"]) == "internal: a slice descriptor"
#guard observe (.call "#sliceAt" [.name "prims", .num 1]) == "internal: a slice descriptor"
#guard observe (.call "#bytesIndex" [.name "b4", .name "flag", .num 4]) == "operator < does not take bool"

/-- Keeps the slice floors, but its `elabCall` lowers the counter to zero. -/
private def lowering : ElabRec C :=
  { (default : ElabRec C) with
    hoist := fun e => pure ([], e)
    elabStmtsP := fun _ => pure []
    elabCall := fun _ _ _ _ _ => do set (([] : ECtx), 0); pure [] }

private theorem lowering_slice [FreshNames] (n : Nat) : SliceFloors C n lowering :=
  ⟨fun _ => above_pure _ _, fun _ => above_pure _ _⟩

-- Separation: the framework's premise fails here, the narrowed one holds.
example [FreshNames] : ¬ HoistFloors C 1 lowering := fun h =>
  absurd (h.elabCall "f" [] none 0 false { funs := [] } ([], 1) {} [] ([], 0) {}
    (Nat.le_refl 1) rfl) (by decide)

example [FreshNames] (n : Nat) :
    Above n (hoistWith C lowering (.call "#sliceCopy" [desc "prims"])) :=
  hoistWith_sliceArm_above C n lowering (lowering_slice n) _ _ rfl
    (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))
example [FreshNames] (n : Nat) :
    Above n (hoistWith C lowering (.call "#array" [.num 1, .num 2])) :=
  hoistWith_array_slice_above C n lowering (lowering_slice n) _ _ rfl
example [FreshNames] (n : Nat) (hr : HoistFloors C n rc) (b i : RawExpr) (k : Nat)
    (he : (RawExpr.call "#bytesIndex" [b, i, .num k]).foldConst = .ok (.call "#bytesIndex" [b, i, .num k])) :
    Above n (hoistWith C rc (.call "#bytesIndex" [b, i, .num k])) :=
  hoistWith_bytesIndex_slice_above C n rc hr.toSliceFloors _ b i k he

-- The selected shapes are exact: other arities and a symbolic width fall outside.
example : ¬ SliceArm (.call "#sliceAt" [.name "v"]) := by simp [SliceArm]
example : ¬ SliceArm (.call "#bytesIndex" [.name "b", .num 0, .name "w"]) := by simp [SliceArm]
example : ¬ SliceArm (.call "#sliceDecode" []) := by simp [SliceArm]

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistSlices
