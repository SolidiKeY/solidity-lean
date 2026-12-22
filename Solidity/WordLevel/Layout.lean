import Solidity.Yul.Layout.Shared.Contracts
import Solidity.Semantics.Storage.Values

/-!
This is `Evm/Layout.lean`'s layout, not solc's: solc packs narrow members
(adjacent `bool`s) into one slot.  Every other type
is outside the pilot (`none`), not silently mapped.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Semantics (structDef)

def Ty.isPrim : Ty → Bool
  | .prim _ => true
  | .ref _ => false

def Ty.layout? : Ty → Option Layout
  | .prim _ => some (.scalar 32)
  | .ref (.struct n) =>
    if (structDef n).all (fun f => Ty.isPrim f.2) then
      some (.struct ((structDef n).map fun _ => .scalar 32))
    else none
  | .ref _ => none

def Ty.slots (T : Ty) : Nat := ((Ty.layout? T).map Layout.slots).getD 0

def PrimTy.word : (p : PrimTy) → p.Denote → Nat
  | .bool, b => cond (b : Bool) 1 0
  | .uint, v => v.1.toNat
  | .int, v => (v.1 % (2 ^ 256 : Int)).toNat

def SVal.word? {T : Ty} : SVal T → Option Nat
  | @SVal.prim p v => some (PrimTy.word p v)
  | _ => none

def SFields.leaves : {fs : List (Name × Ty)} → SFields fs → Option (List Tree)
  | _, .nil => some []
  | _, .cons v rest => do
    let w ← SVal.word? v
    let ts ← SFields.leaves rest
    pure (.leaf w :: ts)

def SVal.tree? {T : Ty} : SVal T → Option Tree
  | @SVal.prim p v => some (.leaf (PrimTy.word p v))
  | .struct fs => (SFields.leaves fs).map .node
  | _ => none


inductive Pos : List (Name × Ty) → Ty → Type where
  | here {f : Name} {T : Ty} {fs : List (Name × Ty)} : Pos ((f, T) :: fs) T
  | there {g : Name} {U T : Ty} {fs : List (Name × Ty)} : Pos fs T → Pos ((g, U) :: fs) T

def Pos.toNat {fs : List (Name × Ty)} {T : Ty} : Pos fs T → Nat
  | .here => 0
  | .there p => p.toNat + 1

def Pos.slot {fs : List (Name × Ty)} {T : Ty} : Pos fs T → Nat
  | .here => 0
  | @Pos.there _ U _ _ p => Ty.slots U + p.slot

def SFields.at : {fs : List (Name × Ty)} → {T : Ty} → SFields fs → Pos fs T → SVal T
  | _, _, .cons v _, .here => v
  | _, _, .cons _ rest, .there p => SFields.at rest p

def SFields.put : {fs : List (Name × Ty)} → {T : Ty} → SFields fs → Pos fs T → SVal T → SFields fs
  | _, _, .cons _ rest, .here, x => .cons x rest
  | _, _, .cons v rest, .there p, x => .cons v (SFields.put rest p x)

def SVal.prim! {p : PrimTy} : SVal (.prim p) → p.Denote
  | .prim v => v

def SVal.fields! {n : Name} : SVal (.ref (.struct n)) → SFields (structDef n)
  | .struct fs => fs

end Solidity.WordLevel
