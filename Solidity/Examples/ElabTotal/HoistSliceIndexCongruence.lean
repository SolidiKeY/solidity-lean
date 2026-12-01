import Solidity.Correctness.Elab.HoistSliceIndexCongruence

/-! Guards at the direct and held index branches of the slice subscript. -/
namespace Solidity.Examples.ElabTotal.HoistSliceIndexCongruence

open Solidity ElabAgree

variable [FreshNames]

/-- A numeric index is read directly, even when the comparison record
refuses every statement request. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (off len k past : RawExpr) :
    let numeric := {rc with hoist := fun _ => pure ([], .num 2)}
    let refusing := {numeric with elabStmtsP := fun _ => throw "unexpected index declaration"}
    Agree sc (hoistWith C numeric (.call "#sliceIndex" [off, len, k, past]))
      (hoistWith C refusing (.call "#sliceIndex" [off, len, k, past])) := by
  apply hoistWith_sliceIndex_agree
  · exact agree_refl _ _
  · intro kh Γ fresh hk _ hd _
    have value : kh = ([], .num 2) := Out.pure_value hk
    subst kh
    exact (hd rfl).elim
  · exact agree_refl _ _
  · intros
    exact agree_refl _ _

/-- A field used as an index permits exactly its fresh unsigned declaration. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (off len k past : RawExpr) :
    let index := RawExpr.field (.name "a") "index"
    let held := {rc with hoist := fun _ => pure ([], index)}
    let guarded := {held with elabStmtsP := fun ss =>
      match ss with
      | [.decl (.named "uint") _ (some (.field (.name "a") "index"))] => held.elabStmtsP ss
      | _ => throw "unexpected index declaration"}
    Agree sc (hoistWith C held (.call "#sliceIndex" [off, len, k, past]))
      (hoistWith C guarded (.call "#sliceIndex" [off, len, k, past])) := by
  apply hoistWith_sliceIndex_agree
  · exact agree_refl _ _
  · intro kh _ fresh hk _ _ _
    have value : kh = ([], .field (.name "a") "index") := Out.pure_value hk
    subst kh
    exact agree_refl _ _
  · exact agree_refl _ _
  · intros
    exact agree_refl _ _

end Solidity.Examples.ElabTotal.HoistSliceIndexCongruence
