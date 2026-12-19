import Solidity.WordLevel.Typed
import Solidity.WordLevel.Word

/-!
# Word-level pilot: Pass A, typed programs to words

A typed path is translated to a location of the recursive view: a state
variable to its first slot (`rootLoc`), a struct member to the view's own
placement of that member (`Geometry.field` at the struct's layout).  A read
is `Geometry.read` at `.scalar 32`, a write `Geometry.write`: the compiler
computes no slot or offset of its own.

The relation is `Rel`: **a typed read equals the tree read at its layout**,
for every state variable, with no stack and no locals.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Semantics (structDef)

variable {C : Contract}

/-- The first slot of a state variable, as a location. -/
def rootLoc {T : Ty} (i : Pos C.vars T) : Goals.Shrink.Loc := ⟨.storage, (toWord i.slot).val, 0⟩

/-- The layouts of a struct's members on the pilot. -/
def memberLayouts (n : Name) : List Layout := (structDef n).map fun _ => .scalar 32

/-- **The path translation**: the location of a typed path. -/
def TPath.loc (G : Geometry) (P : Params) {p : PrimTy} : TPath C p → Goals.Shrink.Loc
  | .root i => rootLoc i
  | @TPath.member _ n _ i j => G.field P (memberLayouts n) (rootLoc i) j.toNat

/-- An expression's translation. -/
def TExpr.compile (G : Geometry) (P : Params) {p : PrimTy} : TExpr C p → WExpr
  | .lit v => .lit (PrimTy.word p v)
  | .read q => .load 32 (q.loc G P)

/-- The local a write evaluates its right-hand side into. -/
def tmp : Nat := 0

/-- A statement's translation: a write evaluates its right-hand side into a
local, then stores it. -/
def TStmt.compile (G : Geometry) (P : Params) : TStmt C → WStmt
  | .skip => .skip
  | .seq a b => .seq (a.compile G P) (b.compile G P)
  | .write q e => .seq (.set tmp (e.compile G P)) (.store 32 (q.loc G P) (.var tmp))

/-- **Pass A's relation**: every state variable's typed value, as a tree, is
the tree the view reads at its layout from its slot. -/
def Rel (G : Geometry) (P : Params) (C : Contract) (σ : Storage C) (m : Phys) : Prop :=
  ∀ (T : Ty) (i : Pos C.vars T),
    (Ty.layout? T).bind (fun L => G.read P L (rootLoc i) m) = SVal.tree? (SFields.at σ i)

/-- The pilot fragment: every state variable has a pilot layout and all of
them fit below `2 ^ 256` slots. -/
def Frag (C : Contract) : Prop :=
  C.vars.all (fun f => (Ty.layout? f.2).isSome) = true ∧
    (C.vars.map fun f => Ty.slots f.2).sum < 2 ^ 256

end Solidity.WordLevel
