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
  rw [elabStmtPClosedWith_sliceAssign, elabStmtPClosedWith_sliceAssign]
  unfold sliceDecodePrefix sliceDecodeOpen sliceDecodeContinue
  intro st m
  change (Except.error "internal: a slice descriptor" :
    Except String ((SProg C × (ECtx × Nat)) × CallMemo)) = .error "internal: a slice descriptor"
  rfl

/-- The same refusal precedes tuple declaration, even with arbitrary callbacks. -/
example (C : Contract) (rc rc' : ElabRec C) (sc : ElabScope) :
    Agree sc (elabStmtPClosedWith C rc (.tupleDecl [] (.call "#sliceDecode" [.num 7])))
      (elabStmtPClosedWith C rc' (.tupleDecl [] (.call "#sliceDecode" [.num 7]))) := by
  rw [elabStmtPClosedWith_sliceDecl, elabStmtPClosedWith_sliceDecl]
  unfold sliceDecodePrefix sliceDecodeOpen sliceDecodeContinue
  intro st m
  change (Except.error "internal: a slice descriptor" :
    Except String ((SProg C × (ECtx × Nat)) × CallMemo)) = .error "internal: a slice descriptor"
  rfl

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
