import Solidity.WordLevel.Typed
import Solidity.WordLevel.Word


namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Semantics (structDef)

variable {C : Contract}

def rootLoc {T : Ty} (i : Pos C.vars T) : Goals.Shrink.Loc := ⟨.storage, (toWord i.slot).val, 0⟩

def memberLayouts (n : Name) : List Layout := (structDef n).map fun _ => .scalar 32

def TPath.loc (G : Geometry) (P : Params) {p : PrimTy} : TPath C p → Goals.Shrink.Loc
  | .root i => rootLoc i
  | @TPath.member _ n _ i j => G.field P (memberLayouts n) (rootLoc i) j.toNat

def TExpr.compile (G : Geometry) (P : Params) {p : PrimTy} : TExpr C p → WExpr
  | .lit v => .lit (PrimTy.word p v)
  | .read q => .load 32 (q.loc G P)

def tmp : Nat := 0

def TStmt.compile (G : Geometry) (P : Params) : TStmt C → WStmt
  | .skip => .skip
  | .seq a b => .seq (a.compile G P) (b.compile G P)
  | .write q e => .seq (.set tmp (e.compile G P)) (.store 32 (q.loc G P) (.var tmp))

def Rel (G : Geometry) (P : Params) (C : Contract) (σ : Storage C) (m : Phys) : Prop :=
  ∀ (T : Ty) (i : Pos C.vars T),
    (Ty.layout? T).bind (fun L => G.read P L (rootLoc i) m) = SVal.tree? (SFields.at σ i)

/-- The pilot fragment: every state variable has a pilot layout and all of
them fit below `2 ^ 256` slots. -/
def Frag (C : Contract) : Prop :=
  C.vars.all (fun f => (Ty.layout? f.2).isSome) = true ∧
    (C.vars.map fun f => Ty.slots f.2).sum < 2 ^ 256

end Solidity.WordLevel
