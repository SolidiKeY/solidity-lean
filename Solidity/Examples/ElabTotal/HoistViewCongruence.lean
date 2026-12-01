import Solidity.Correctness.Elab.HoistViewCongruence

/-! Guards and refusals at the view-related Hoist callbacks. -/
namespace Solidity.Examples.ElabTotal.HoistViewCongruence

open Solidity ElabAgree

variable [FreshNames]

private theorem invalidOpen (sc : ElabScope) (opened : SliceView × List RawStmt)
    (h : Out sc (sliceDecodeOpen (.num 7)) opened) : False := by
  obtain ⟨_, _, he⟩ := sliceDecodeOpen_origin sc (.num 7) opened h
  change Except.error "internal: a slice descriptor" = Except.ok opened at he
  cases he

private theorem invalidPrefix (C : Contract) (rc : ElabRec C) (sc : ElabScope)
    (out : SliceView × SProg C)
    (h : Out sc (sliceDecodePrefix C rc (.num 7)) out) : False := by
  unfold sliceDecodePrefix at h
  obtain ⟨opened, hop, _⟩ := Out.bind h
  exact invalidOpen sc opened hop

/-- An invalid descriptor cannot reach either callback, even when the
records have unrelated callbacks. -/
example (C : Contract) (rc rd : ElabRec C) (sc : ElabScope) (k : RawExpr) :
    Agree sc (hoistWith C rc (.call "#sliceLength" [.num 7]))
      (hoistWith C rd (.call "#sliceLength" [.num 7])) ∧
    Agree sc (hoistWith C rc (.call "#sliceAt" [.num 7, k]))
      (hoistWith C rd (.call "#sliceAt" [.num 7, k])) ∧
    Agree sc (hoistWith C rc (.call "#sliceDecode" [.num 7, k]))
      (hoistWith C rd (.call "#sliceDecode" [.num 7, k])) := by
  refine ⟨?_, ?_, ?_⟩
  · apply hoistWith_sliceLength_agree
    · intro out ho
      exact (invalidOpen sc out ho).elim
    · intro out ho
      exact (invalidPrefix C rc sc out ho).elim
  · apply hoistWith_sliceAt_agree
    · intro out ho
      exact (invalidOpen sc out ho).elim
    · intro out ho
      exact (invalidPrefix C rc sc out ho).elim
  · apply hoistWith_sliceDecode_agree
    · intro out ho
      exact (invalidOpen sc out ho).elim
    · intro out ho
      exact (invalidPrefix C rc sc out ho).elim

/-- Only the original operands and the shifted-byte expression reach the
hoisting callback. A callback that refuses every other form still agrees. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    let guarded : RawExpr → ElabM (SProg C × RawExpr) := fun e =>
      match e with
      | .num 4 | .num 0 => rc.hoist e
      | .binop .mod
          (.binop .shr _ (.binop .mulW (.num 8) (.binop .subW (.num 7) _)))
          (.num 256) => rc.hoist e
      | _ => throw "unexpected byte expression"
    Agree sc (hoistWith C rc (.call "#bytesIndex" [.num 4, .num 0, .num 8]))
      (hoistWith C {rc with hoist := guarded} (.call "#bytesIndex" [.num 4, .num 0, .num 8])) := by
  apply hoistWith_bytesIndex_agree
  · exact agree_refl _ _
  · exact agree_refl _ _
  · intros
    exact agree_refl _ _

end Solidity.Examples.ElabTotal.HoistViewCongruence
