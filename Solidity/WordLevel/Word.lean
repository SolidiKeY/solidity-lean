import Solidity.Yul.Layout.Shared.Contracts


namespace Solidity.WordLevel

open Solidity.Goals.Shrink

inductive WExpr where
  | lit (n : Nat)
  | var (x : Nat)
  | load (w : Nat) (l : Loc)

inductive WStmt where
  | skip
  | seq (a b : WStmt)
  | set (x : Nat) (e : WExpr)
  | store (w : Nat) (l : Loc) (e : WExpr)

structure WState where
  locals : Nat → Nat
  phys : Phys

def WExpr.eval (G : Geometry) (P : Params) (s : WState) : WExpr → Option Nat
  | .lit n => some n
  | .var x => some (s.locals x)
  | .load w l => match G.read P (.scalar w) l s.phys with
    | some (.leaf v) => some v
    | _ => none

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
