import Solidity.Correctness.Elab.HoistSliceCopyCongruence

/-! Guards at the opened prelude and generated body of a slice copy. -/
namespace Solidity.Examples.ElabTotal.HoistSliceCopyCongruence

open Solidity ElabAgree

variable [FreshNames]

/-- A direct descriptor has an empty prelude. The copy callback only accepts
its allocation, counter and loop wrapper. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    let view := RawExpr.call "#sliceDesc" [.name "a", .num 0, .num 1]
    let guarded : List RawStmt → ElabM (SProg C) := fun ss =>
      match ss with
      | [] => rc.elabStmtsP ss
      | [.decl (.named "uint") _ (some _),
          .declMemory _ _ (some (.newArr _ _)),
          .decl (.named "uint") _ (some (.num 0)),
          .whileLoop _ (.binop .lt (.name _) (.name _)) _] => rc.elabStmtsP ss
      | _ => throw "unexpected slice copy request"
    Agree sc (hoistWith C rc (.call "#sliceCopy" [view]))
      (hoistWith C {rc with elabStmtsP := guarded} (.call "#sliceCopy" [view])) := by
  apply hoistWith_sliceCopy_agree
  · intro t opened _ hopen
    change Except.ok (({ base := "a", off := .num 0, fin := .num 1 } : SliceView), []) =
      .ok opened at hopen
    cases hopen
    exact agree_refl _ _
  · intros
    exact agree_refl _ _

end Solidity.Examples.ElabTotal.HoistSliceCopyCongruence
