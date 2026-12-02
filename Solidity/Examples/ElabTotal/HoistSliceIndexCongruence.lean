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

/-- At the production callbacks, the V2 cut preserves the index arm with
an identity hoister. Both direct indices and indices requiring a hold are allowed. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (off len k past : RawExpr) :
    let input := RawExpr.call "#sliceIndex" [off, len, k, past]
    let K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C) := fun
      | .hoist e => pure ([], e)
      | .stmt _ => pure []
      | .callRet .. => throw "unexpected call return"
    let cut := ElabV2.cut (ElabV2.rank C) (ElabV2.rank C (.hoist input) sc) K
    let full := {rc with
      hoist := fun e => K (.hoist e)
      elabStmtsP := elabStmtsPWith C (fun s => K (.stmt s))}
    let bounded := {rc with
      hoist := fun e => cut (.hoist e)
      elabStmtsP := elabStmtsPWith C (fun s => cut (.stmt s))}
    Agree sc (hoistWith C full input) (hoistWith C bounded input) := by
  intro input K cut full bounded
  apply hoistWith_sliceIndex_agree_below C full bounded
    (fun s => K (.stmt s)) (fun s => cut (.stmt s)) sc off len k past
  · intro kh out
    have eq : kh = ([], k) := Out.pure_value out
    cases eq
    exact Nat.le_refl _
  · intro e smaller st memo
    change K (.hoist e) sc st memo = cut (.hoist e) sc st memo
    simp only [cut, ElabV2.cut, input, if_pos smaller, ReaderT.run]
  · intro s smaller st memo
    change K (.stmt s) sc st memo = cut (.stmt s) sc st memo
    simp only [cut, ElabV2.cut, input, if_pos smaller, ReaderT.run]

end Solidity.Examples.ElabTotal.HoistSliceIndexCongruence
