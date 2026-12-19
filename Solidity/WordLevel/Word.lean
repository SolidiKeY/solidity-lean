import Solidity.Yul.Layout.Shared.Contracts

/-!
# Word-level pilot: the word language

A structured language of words over `Shrink.Phys`: named word locals
(numbers), literals, and the scalar reads and writes of the recursive layout
view at a location.  There is no stack and no typed state: a read is
`Geometry.read` at `.scalar w`, a write `Geometry.write`.  The geometry is
an explicit record (`Shrink.Geometry`) and a parameter of the semantics.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink

/-- A word expression. -/
inductive WExpr where
  | lit (n : Nat)
  | var (x : Nat)
  /-- The scalar of `w` bytes the view reads at `l`. -/
  | load (w : Nat) (l : Loc)

/-- A word statement. -/
inductive WStmt where
  | skip
  | seq (a b : WStmt)
  | set (x : Nat) (e : WExpr)
  /-- The view's write of a scalar of `w` bytes at `l`. -/
  | store (w : Nat) (l : Loc) (e : WExpr)

/-- The word language's state: its locals and the machine it reads. -/
structure WState where
  locals : Nat → Nat
  phys : Phys

/-- An expression's word; `none` where the view refuses. -/
def WExpr.eval (G : Geometry) (P : Params) (s : WState) : WExpr → Option Nat
  | .lit n => some n
  | .var x => some (s.locals x)
  | .load w l => match G.read P (.scalar w) l s.phys with
    | some (.leaf v) => some v
    | _ => none

/-- A statement's run; `none` where the view refuses. -/
def WStmt.run (G : Geometry) (P : Params) : WStmt → WState → Option WState
  | .skip, s => some s
  | .seq a b, s => (a.run G P s).bind (b.run G P)
  | .set x e, s => (e.eval G P s).map fun v =>
      { s with locals := fun y => if y = x then v else s.locals y }
  | .store w l e, s => do
    let v ← e.eval G P s
    let m ← G.write P (.scalar w) l (.leaf v) s.phys
    pure { s with phys := m }

end Solidity.WordLevel
