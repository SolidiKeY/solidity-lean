import Solidity.Yul.Layout.Shared.Contracts
import Solidity.Semantics.Storage.Values

/-!
# Word-level pilot: types to layouts, typed values to trees

The first half of Pass A (`Goals/WordLevel.lean`): a typed storage type is
read through `Shrink.Layout` (`Ty.layout?`), and a typed storage value is the
abstract `Shrink.Tree` that layout holds (`SVal.tree?`).

The pilot fragment is storage scalars and structs of scalars: a primitive
is one full word (`.scalar 32`, as `Evm/Repr.lean`'s `ReprV`: a `uint` as
itself, a `bool` as `1`/`0`, an `int` as its two's complement word), a struct
whose members are all primitive is `.struct` of full words, one per slot.
This is `Evm/Layout.lean`'s layout, not solc's: solc packs narrow members
(adjacent `bool`s) into one slot.  Every other type
is outside the pilot (`none`), not silently mapped.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink
open Semantics (structDef)

/-- Whether a type is primitive. -/
def Ty.isPrim : Ty → Bool
  | .prim _ => true
  | .ref _ => false

/-- **Types to layouts** on the pilot fragment. -/
def Ty.layout? : Ty → Option Layout
  | .prim _ => some (.scalar 32)
  | .ref (.struct n) =>
    if (structDef n).all (fun f => Ty.isPrim f.2) then
      some (.struct ((structDef n).map fun _ => .scalar 32))
    else none
  | .ref _ => none

/-- The storage slots a pilot type occupies (`Layout.slots` of its layout). -/
def Ty.slots (T : Ty) : Nat := ((Ty.layout? T).map Layout.slots).getD 0

/-- The word a primitive value is stored as (`ReprV`). -/
def PrimTy.word : (p : PrimTy) → p.Denote → Nat
  | .bool, b => cond (b : Bool) 1 0
  | .uint, v => v.1.toNat
  | .int, v => (v.1 % (2 ^ 256 : Int)).toNat

/-- The word of a primitive value, `none` at any other type. -/
def SVal.word? {T : Ty} : SVal T → Option Nat
  | @SVal.prim p v => some (PrimTy.word p v)
  | _ => none

/-- The leaves of a struct of primitives, in member order. -/
def SFields.leaves : {fs : List (Name × Ty)} → SFields fs → Option (List Tree)
  | _, .nil => some []
  | _, .cons v rest => do
    let w ← SVal.word? v
    let ts ← SFields.leaves rest
    pure (.leaf w :: ts)

/-- **Typed values to trees** on the pilot fragment. -/
def SVal.tree? {T : Ty} : SVal T → Option Tree
  | @SVal.prim p v => some (.leaf (PrimTy.word p v))
  | .struct fs => (SFields.leaves fs).map .node
  | _ => none

/-! ## Positions in a member list -/

/-- A position of type `T` in a member list (a state variable of a contract,
a member of a struct). -/
inductive Pos : List (Name × Ty) → Ty → Type where
  | here {f : Name} {T : Ty} {fs : List (Name × Ty)} : Pos ((f, T) :: fs) T
  | there {g : Name} {U T : Ty} {fs : List (Name × Ty)} : Pos fs T → Pos ((g, U) :: fs) T

/-- The position as a number. -/
def Pos.toNat {fs : List (Name × Ty)} {T : Ty} : Pos fs T → Nat
  | .here => 0
  | .there p => p.toNat + 1

/-- The first storage slot of a state variable at a position, the variables
before it laid out one after the other (`Evm/Layout.lean`'s `offsetIn`). -/
def Pos.slot {fs : List (Name × Ty)} {T : Ty} : Pos fs T → Nat
  | .here => 0
  | @Pos.there _ U _ _ p => Ty.slots U + p.slot

/-- The value at a position. -/
def SFields.at : {fs : List (Name × Ty)} → {T : Ty} → SFields fs → Pos fs T → SVal T
  | _, _, .cons v _, .here => v
  | _, _, .cons _ rest, .there p => SFields.at rest p

/-- The value at a position replaced. -/
def SFields.put : {fs : List (Name × Ty)} → {T : Ty} → SFields fs → Pos fs T → SVal T → SFields fs
  | _, _, .cons _ rest, .here, x => .cons x rest
  | _, _, .cons v rest, .there p, x => .cons v (SFields.put rest p x)

/-- The primitive a primitive value holds. -/
def SVal.prim! {p : PrimTy} : SVal (.prim p) → p.Denote
  | .prim v => v

/-- The members a struct value holds. -/
def SVal.fields! {n : Name} : SVal (.ref (.struct n)) → SFields (structDef n)
  | .struct fs => fs

end Solidity.WordLevel
