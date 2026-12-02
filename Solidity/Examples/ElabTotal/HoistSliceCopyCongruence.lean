import Solidity.Correctness.Elab.HoistSliceCopyCongruence

/-! Guards at the opened prelude and generated body of a slice copy. -/
namespace Solidity.Examples.ElabTotal.HoistSliceCopyCongruence

open Solidity ElabAgree ElabCallHeight ElabLoopMeasure

variable [FreshNames]

/-- A direct descriptor has an empty prelude. The copy callback only accepts
its allocation, counter and loop wrapper, with at most two loops and height at most four. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    let view := RawExpr.call "#sliceDesc" [.name "a", .num 0, .num 1]
    let guarded : List RawStmt → ElabM (SProg C) := fun ss =>
      match ss with
      | [] => rc.elabStmtsP ss
      | [.decl (.named "uint") _ (some _),
          .declMemory _ _ (some (.newArr _ _)),
          .decl (.named "uint") _ (some (.num 0)),
          .whileLoop _ (.binop .lt (.name _) (.name _)) _] =>
          if listCount ss ≤ 2 ∧ ElabV2.listHeight ss ≤ 4 then rc.elabStmtsP ss
          else throw "unexpected slice copy measure"
      | _ => throw "unexpected slice copy request"
    Agree sc (hoistWith C rc (.call "#sliceCopy" [view]))
      (hoistWith C {rc with elabStmtsP := guarded} (.call "#sliceCopy" [view])) := by
  apply hoistWith_sliceCopy_agree
  · intro t opened _ hopen
    change Except.ok (({ base := "a", off := .num 0, fin := .num 1 } : SliceView), []) =
      .ok opened at hopen
    cases hopen
    exact agree_refl _ _
  · intro t opened _ _ E _ L j r copy hopen _ _ _ _ _ _ _ v ws _ hcopy T body
    change Except.ok (({ base := "a", off := .num 0, fin := .num 1 } : SliceView), []) =
      .ok opened at hopen
    cases hopen
    obtain ⟨hcount, hheight⟩ :=
      sliceCopyBody_measure_of_copy sc v T (toString L) (toString j) (toString r) E ws copy hcopy
    have bound : max (height v.len) (height v.off + 3) ≤ 4 := by decide
    have hguard : listCount body ≤ 2 ∧ ElabV2.listHeight body ≤ 4 :=
      ⟨hcount, Nat.le_trans hheight bound⟩
    change Agree sc (rc.elabStmtsP body)
      (if listCount body ≤ 2 ∧ ElabV2.listHeight body ≤ 4 then rc.elabStmtsP body
        else throw "unexpected slice copy measure")
    simpa only [if_pos hguard] using (agree_refl sc (rc.elabStmtsP body))

end Solidity.Examples.ElabTotal.HoistSliceCopyCongruence
