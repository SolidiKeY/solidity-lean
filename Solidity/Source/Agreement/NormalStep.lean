import Solidity.Source.Agreement.NormalStatement

namespace Solidity.Source.Agreement

def NormalStmtObligation {E : Env} {C : Contract}
    {R : List STy} {M : Bool} {k : SCtx} (ps qs : List PrimTy)
    (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E))
    (s : RStmt E R M k (sourceContext ps) (sourceContext qs))
    (S : Solidity.Stmt C (modelContext ps) (modelContext qs)) : Prop :=
  ∀ (ls : Locals E.layout (sourceContext ps)) (st : St E)
    (model : Solidity.State C (modelContext ps)),
    StateLocalsRel E C ps ls model →
    ∀ (n : Nat) (ls' : Locals E.layout (sourceContext qs))
      (journal : Locals E.layout [] × St E),
      (execS G F n nps ph s ls).run (.nil, st) = (.ok (.normal ls'), journal) →
      ∃ out, Solidity.Stmt.runC S model = .ok out ∧ StateLocalsRel E C qs ls' out.st

end Solidity.Source.Agreement
