import Solidity.Source.Agreement.Primitive
import Solidity.Source.Machine

namespace Solidity.Source.Agreement

def sourceContext (ps : List PrimTy) : RCtx := ps.map sourceTy

def modelContext (ps : List PrimTy) : Solidity.Ctx := ps.map LTy.val

inductive LocalsRel (D : Layout) (C : Contract) (H : HTy) :
    (ps : List PrimTy) → Locals D (sourceContext ps) →
      TEnv C H (modelContext ps) → Prop where
  | nil : LocalsRel D C H [] .nil ()
  | cons {p : PrimTy} {ps : List PrimTy}
      {v : Source.Val D (sourceTy p)} {w : p.Denote}
      {vs : Locals D (sourceContext ps)} {ws : TEnv C H (modelContext ps)}
      (head : PrimitiveRel D p v w) (tail : LocalsRel D C H ps vs ws) :
      LocalsRel D C H (p :: ps) (.cons v vs) (w, ws)

def localsOfModel (D : Layout) (C : Contract) (H : HTy) :
    (ps : List PrimTy) → TEnv C H (modelContext ps) → Locals D (sourceContext ps)
  | [], _ => .nil
  | p :: ps, ws => .cons (ofModel D p ws.1) (localsOfModel D C H ps ws.2)

theorem localsOfModel_related (D : Layout) (C : Contract) (H : HTy)
    (ps : List PrimTy) (ws : TEnv C H (modelContext ps)) :
    LocalsRel D C H ps (localsOfModel D C H ps ws) ws := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (ofModel_related D p ws.1) (ih ws.2)

def StateLocalsRel (E : Env) (C : Contract) (ps : List PrimTy)
    (ls : Locals E.layout (sourceContext ps)) (model : Solidity.State C (modelContext ps)) :
    Prop := LocalsRel E.layout C model.H ps ls model.env

theorem stateLocalsRel_iff (E : Env) (C : Contract) (ps : List PrimTy)
    (ls : Locals E.layout (sourceContext ps)) (model : Solidity.State C (modelContext ps)) :
    StateLocalsRel E C ps ls model ↔ LocalsRel E.layout C model.H ps ls model.env :=
  Iff.rfl

theorem stateLocalsRel_nonlocal_irrel (E : Env) (C : Contract) (ps : List PrimTy)
    (ls : Locals E.layout (sourceContext ps)) (model : Solidity.State C (modelContext ps))
    (storage : Solidity.Storage C) (heap : Solidity.Heap model.H) (net : Solidity.Ledger)
    (selfBalance : PrimTy.uint.Denote) (tx : Solidity.TTx) :
    StateLocalsRel E C ps ls
        { model with storage := storage, heap := heap, net := net,
                     selfBalance := selfBalance, tx := tx } ↔
      StateLocalsRel E C ps ls model :=
  Iff.rfl

theorem stateLocals_total (E : Env) (C : Contract) (ps : List PrimTy)
    (model : Solidity.State C (modelContext ps)) :
    StateLocalsRel E C ps
      (localsOfModel E.layout C model.H ps model.env) model :=
  localsOfModel_related E.layout C model.H ps model.env

theorem bool_pair_client (D : Layout) (C : Contract) (H : HTy) :
    LocalsRel D C H [.bool, .bool]
      (.cons (.bool false) (.cons (.bool true) .nil)) (false, true, ()) :=
  .cons (.bool false) (.cons (.bool true) .nil)

end Solidity.Source.Agreement
