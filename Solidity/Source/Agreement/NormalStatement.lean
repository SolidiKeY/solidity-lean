import Solidity.Source.Agreement.Locals
import Solidity.Source.Eval

namespace Solidity.Source.Agreement

def NormalLocalsObligation {E : Env} {C : Contract}
    {R : List STy} {M : Bool} {k : SCtx} (ps qs : List PrimTy)
    (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E))
    (b : RItems E R M k (sourceContext ps) (sourceContext qs))
    (P : Prog C (modelContext ps) (modelContext qs)) : Prop :=
  ∀ (ls : Locals E.layout (sourceContext ps)) (s : St E)
    (model : Solidity.State C (modelContext ps)),
    StateLocalsRel E C ps ls model →
    ∀ (n : Nat) (ls' : Locals E.layout (sourceContext qs))
      (journal : Locals E.layout [] × St E),
      (execItems G F n nps ph b ls).run (.nil, s) = (.ok (.normal ls'), journal) →
      ∃ out, Prog.runC P model = .ok out ∧ StateLocalsRel E C qs ls' out.st

end Solidity.Source.Agreement
