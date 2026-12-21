import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Syntax.Elab.Stmt

namespace Solidity.Examples.ElabTotal.StmtClosureFallback

open Solidity Semantics ElabAgree

example [FreshNames] (C : Contract) (rc : ElabRec C) (sc : ElabScope) (ss : List RawStmt) :
    Agree sc (elabStmtPClosedWith C rc (.block ss)) (elabStmtPWith C rc (.block ss)) :=
  elabStmtPClosedWith_fallback C rc sc (.block ss) (by intro x e h; cases h) rfl

/-- An empty slice-decode argument list reaches the fallback. -/
example [FreshNames] (C : Contract) (rc rd : ElabRec C) (sc : ElabScope)
    (h : Agree sc (elabStmtPWith C rc (.tupleAssign [] (.call "#sliceDecode" [])))
      (elabStmtPWith C rd (.tupleAssign [] (.call "#sliceDecode" [])))) :
    Agree sc (elabStmtPClosedWith C rc (.tupleAssign [] (.call "#sliceDecode" [])))
      (elabStmtPClosedWith C rd (.tupleAssign [] (.call "#sliceDecode" []))) :=
  elabStmtPClosedWith_fallback_agree C rc rd sc _ (by intro x e he; cases he) rfl h

#print axioms Solidity.ElabAgree.elabStmtPClosedWith_fallback
#print axioms Solidity.ElabAgree.elabStmtPClosedWith_fallback_agree

end Solidity.Examples.ElabTotal.StmtClosureFallback
