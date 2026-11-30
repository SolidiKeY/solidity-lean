import Solidity.Correctness.Elab.StmtClosureCongruence

/-! Checks for closed slice agreement, without a rank or a knot equation. -/
namespace Solidity.Examples.ElabTotal.StmtClosureCongruence
open Solidity Solidity.ElabAgree
variable [FreshNames]

/-- Even a refusing direct self callback is untouched by either closure layer. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (s : RawStmt) :
    Agree sc (elabStmtPClosedWith C {rc with elabStmtP := fun _ => throw "self touched"} s)
      (elabStmtPClosedWith C rc s) :=
  elabStmtPClosedWith_self_agree C rc _ sc s

/-- An invalid view is refused before either block or resumed tuple callbacks. -/
example (C : Contract) (rc rc' : ElabRec C) (sc : ElabScope) :
    Agree sc (elabStmtPClosedWith C rc (.tupleAssign [] (.call "#sliceDecode" [.num 7])))
      (elabStmtPClosedWith C rc' (.tupleAssign [] (.call "#sliceDecode" [.num 7]))) := by
  apply elabStmtPClosedWith_sliceAssign_agree
  all_goals
    intro out ho
    rcases ho with ⟨st, m, st', m', h⟩
    change Except.error "internal: a slice descriptor" = Except.ok ((out, st'), m') at h
    cases h

/-- The same refusal precedes tuple declaration, even with arbitrary callbacks. -/
example (C : Contract) (rc rc' : ElabRec C) (sc : ElabScope) :
    Agree sc (elabStmtPClosedWith C rc (.tupleDecl [] (.call "#sliceDecode" [.num 7])))
      (elabStmtPClosedWith C rc' (.tupleDecl [] (.call "#sliceDecode" [.num 7]))) := by
  apply elabStmtPClosedWith_sliceDecl_agree
  all_goals
    intro out ho
    rcases ho with ⟨st, m, st', m', h⟩
    change Except.error "internal: a slice descriptor" = Except.ok ((out, st'), m') at h
    cases h

/-- A refusing hoist needs no agreement on synthesized declarations or other
callbacks, even when the remaining records are unrelated. -/
example (C : Contract) (rc rc' : ElabRec C) (sc : ElabScope)
    (x : String) (e : RawExpr) (err : String) :
    Agree sc
      (elabStmtPClosedWith C {rc with hoist := fun _ => throw err}
        (.declMemory (.named "#sliceBase") x (some e)))
      (elabStmtPClosedWith C {rc' with hoist := fun _ => throw err}
        (.declMemory (.named "#sliceBase") x (some e))) := by
  apply elabStmtPClosedWith_sliceBase_agree
  · exact agree_refl _ _
  · intro out ho
    rcases ho with ⟨st, m, st', m', h⟩
    change Except.error err = Except.ok ((out, st'), m') at h
    cases h

/-- An already opened descriptor still allocates its fresh name and runs the
empty prelude; its exact offset and length are retained for the inner decode. -/
example (C : Contract) (rc : ElabRec C) :
    sliceDecodePrefix C rc (.call "#sliceDesc" [.name "source", .num 2, .num 5]) =
      (do
        let _ ← freshCapture "mv"
        let P ← rc.elabStmtsP []
        pure (({ base := "source", off := .num 2, fin := .num 5 } : SliceView), P)) := by
  rfl

/-- Array synthesis preserves the exact outer constructor and width path. -/
example (ws : List (String × Nat)) (E : Ty) :
    rawTyW ws (.ref (.array E)) "" = .array (rawTyW ws E "[]") :=
  rawTyW_array ws E ""

end Solidity.Examples.ElabTotal.StmtClosureCongruence
