import Solidity.WordLevel.Layout
import Solidity.Semantics.Storage.Ops

/-!
# Word-level pilot: the typed source fragment

The pilot's typed programs: writes of storage scalars and of the primitive
members of a struct state variable, from a literal or a typed read.  The
state is the contract's typed storage (`Storage C`, the semantics' own
values, `SVal`); a path is a position in the state variables and, for a
member, in the struct's members, so a program is well typed by construction.

This is the pilot's own typed language, a fragment of what
`Syntax/Scoped.lean` writes as `x = e;` and `s.f = e;` over storage
(`Semantics/Run.lean`); relating it to `Stmt.run` is left to an extension.
-/

namespace Solidity.WordLevel

open Semantics (structDef)

variable {C : Contract}

/-- A primitive storage path of the pilot. -/
inductive TPath (C : Contract) : PrimTy → Type where
  /-- A primitive state variable. -/
  | root {p : PrimTy} (i : Pos C.vars (.prim p)) : TPath C p
  /-- A primitive member of a struct state variable. -/
  | member {n : Name} {p : PrimTy} (i : Pos C.vars (.ref (.struct n)))
      (j : Pos (structDef n) (.prim p)) : TPath C p

/-- A pilot expression: a literal or a read of a path. -/
inductive TExpr (C : Contract) : PrimTy → Type where
  | lit {p : PrimTy} (v : p.Denote) : TExpr C p
  | read {p : PrimTy} (q : TPath C p) : TExpr C p

/-- A pilot statement. -/
inductive TStmt (C : Contract) : Type where
  | skip : TStmt C
  | seq (a b : TStmt C) : TStmt C
  | write {p : PrimTy} (q : TPath C p) (e : TExpr C p) : TStmt C

/-- The value a path holds. -/
def TPath.get {p : PrimTy} : TPath C p → Storage C → p.Denote
  | .root i, σ => SVal.prim! (SFields.at σ i)
  | .member i j, σ => SVal.prim! (SFields.at (SVal.fields! (SFields.at σ i)) j)

/-- The storage with a path written. -/
def TPath.set {p : PrimTy} : TPath C p → p.Denote → Storage C → Storage C
  | .root i, v, σ => SFields.put σ i (.prim v)
  | .member i j, v, σ =>
    SFields.put σ i (.struct (SFields.put (SVal.fields! (SFields.at σ i)) j (.prim v)))

/-- An expression's value. -/
def TExpr.eval {p : PrimTy} : TExpr C p → Storage C → p.Denote
  | .lit v, _ => v
  | .read q, σ => q.get σ

/-- A statement's run: total on the pilot (no arithmetic, no revert). -/
def TStmt.run : TStmt C → Storage C → Storage C
  | .skip, σ => σ
  | .seq a b, σ => b.run (a.run σ)
  | .write q e, σ => q.set (e.eval σ) σ

end Solidity.WordLevel
