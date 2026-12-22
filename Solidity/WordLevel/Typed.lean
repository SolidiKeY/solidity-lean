import Solidity.WordLevel.Layout
import Solidity.Semantics.Storage.Ops


namespace Solidity.WordLevel

open Semantics (structDef)

variable {C : Contract}

inductive TPath (C : Contract) : PrimTy → Type where
  | root {p : PrimTy} (i : Pos C.vars (.prim p)) : TPath C p
  | member {n : Name} {p : PrimTy} (i : Pos C.vars (.ref (.struct n)))
      (j : Pos (structDef n) (.prim p)) : TPath C p

inductive TExpr (C : Contract) : PrimTy → Type where
  | lit {p : PrimTy} (v : p.Denote) : TExpr C p
  | read {p : PrimTy} (q : TPath C p) : TExpr C p

inductive TStmt (C : Contract) : Type where
  | skip : TStmt C
  | seq (a b : TStmt C) : TStmt C
  | write {p : PrimTy} (q : TPath C p) (e : TExpr C p) : TStmt C

def TPath.get {p : PrimTy} : TPath C p → Storage C → p.Denote
  | .root i, σ => SVal.prim! (SFields.at σ i)
  | .member i j, σ => SVal.prim! (SFields.at (SVal.fields! (SFields.at σ i)) j)

def TPath.set {p : PrimTy} : TPath C p → p.Denote → Storage C → Storage C
  | .root i, v, σ => SFields.put σ i (.prim v)
  | .member i j, v, σ =>
    SFields.put σ i (.struct (SFields.put (SVal.fields! (SFields.at σ i)) j (.prim v)))

def TExpr.eval {p : PrimTy} : TExpr C p → Storage C → p.Denote
  | .lit v, _ => v
  | .read q, σ => q.get σ

/-- A statement's run: total on the pilot (no arithmetic, no revert). -/
def TStmt.run : TStmt C → Storage C → Storage C
  | .skip, σ => σ
  | .seq a b, σ => b.run (a.run σ)
  | .write q e, σ => q.set (e.eval σ) σ

end Solidity.WordLevel
