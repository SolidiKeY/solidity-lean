import Solidity.Calculus.Blocks

/-!
# Locations a loop may write

The modifies set of a loop at the granularity of locations (KeY's
`assignable`, Dafny's `modifies`), finer than the roots `Prog.storeAt`
(`Calculus/Blocks.lean`) lists: a member, an element, the entry of a mapping,
a slot of a memory object.

* `FLoc C Γ T` is a storage location of type `T`, read where the loop starts:
  a state variable, what a storage alias of `Γ` points to there, a member, or
  an index at a stable value or at any (`bank.balances[*]`).  It is typed as
  `Loc` is, so `bank.total[3]` is not a location.
* `FMem C Γ` is a memory location: a member or an element of one object, or of
  every object of its type.
* `LoopFrame C Γ` is a set of both.
* `FLoc.covers`, `FLoc.apart` and `FLoc.strictlyBelow` compare two of them by
  their syntax; `LoopFrame.covers` compares two sets.

`Calculus/LoopFrames/Footprint.lean` computes the set a program writes.
-/

namespace Solidity.LoopFrames

open Solidity (Mutability)

variable {C : Contract} {Γ₀ Γ : Ctx}

/-! ## Locations -/

/-- An index of a frame: any, or a value read where the loop starts. -/
inductive FKey (C : Contract) (Γ : Ctx) (p : PrimTy) : Type where
  | any
  | at (v : Simple C Γ p)

/-- **A storage location of type `T`**, read where the loop starts:
`bank.balances[*]`, `accounts[k].balance`, or `a.nonce` with a storage alias
`a`. -/
inductive FLoc (C : Contract) (Γ : Ctx) : Ty → Type where
  | root {T : Ty} (r : Name) (h : C.rootType r = some T) : FLoc C Γ T
  | alias {R : RefTy} (i : Idx Γ (.alias R)) : FLoc C Γ (.ref R)
  | field {s : Name} {T : Ty} (b : FLoc C Γ (.ref (.struct s))) (f : Name)
      (h : C.fieldType s f = some T) : FLoc C Γ T
  | index {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) (b : FLoc C Γ (.ref R))
      (i : FKey C Γ k) : FLoc C Γ V

/-- The object of a memory location: the one a memory local points to where
the loop starts, or any object of its type. -/
inductive FObj (Γ : Ctx) (R : RefTy) : Type where
  | at (i : Idx Γ (.mem R))
  | any

/-- The slot of a memory location: any, a member, or an element. -/
inductive FSlot (C : Contract) (Γ : Ctx) : RefTy → Type where
  | any {R : RefTy} : FSlot C Γ R
  | field {s : Name} (f : Name) : FSlot C Γ (.struct s)
  | index {R : RefTy} {E : Ty} (a : ArrTy R E) (i : FKey C Γ .uint) : FSlot C Γ R

/-- **A memory location**: `b.v`, `xs[*]`, or `v` of every `Box`. -/
structure FMem (C : Contract) (Γ : Ctx) where
  R : RefTy
  obj : FObj Γ R
  slot : FSlot C Γ R

/-- **A modifies set of locations**, in storage and in memory. -/
structure LoopFrame (C : Contract) (Γ : Ctx) where
  store : List ((T : Ty) × FLoc C Γ T) := []
  mem : List (FMem C Γ) := []

/-- Two sets joined. -/
def LoopFrame.join (F G : LoopFrame C Γ) : LoopFrame C Γ :=
  ⟨F.store ++ G.store, F.mem ++ G.mem⟩

/-- Two computed sets joined, `none` where one is not known. -/
def joinO : Option (LoopFrame C Γ) → Option (LoopFrame C Γ) → Option (LoopFrame C Γ)
  | some F, some G => some (F.join G)
  | _, _ => none

/-! ## Locations as a base and steps -/

/-- Where a location starts: a state variable, or an alias. -/
inductive FBase (Γ : Ctx) : Type where
  | root (r : Name)
  | alias {R : RefTy} (i : Idx Γ (.alias R))

/-- One step of a location. -/
inductive FStep (C : Contract) (Γ : Ctx) : Type where
  | field (f : Name)
  | any
  | key {k : PrimTy} (v : Simple C Γ k)
  | idx (v : Simple C Γ .uint)

/-- Where a location starts: `bank` for `bank.balances[*]`, `a` for `a.nonce`. -/
def FLoc.base : {T : Ty} → FLoc C Γ T → FBase Γ
  | _, .root r _ => .root r
  | _, .alias i => .alias i
  | _, .field b _ _ => b.base
  | _, .index _ b _ => b.base

/-- The step an index takes. -/
def FKey.step {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V) : FKey C Γ k → FStep C Γ
  | .any => .any
  | .at v => @IndexTy.casesOn (fun _ k _ _ => Simple C Γ k → FStep C Γ) R k V it
      (fun {_} {_} v => .key v) (fun {_} {_} _ v => .idx v) v

/-- The steps of a location, from its base on. -/
def FLoc.steps : {T : Ty} → FLoc C Γ T → List (FStep C Γ)
  | _, .root _ _ => []
  | _, .alias _ => []
  | _, .field b f _ => b.steps ++ [.field f]
  | _, .index it b i => b.steps ++ [i.step it]

/-! ## Comparing locations -/

/-- Two values read alike in every state: `k` and `k`. -/
def Simple.same {p q : PrimTy} : Simple C Γ p → Simple C Γ q → Bool
  | .lit n _, .lit m _ => decide (p = q) && decide (n = m)
  | .bool a, .bool b => a == b
  | .local i, .local j => i.toNat == j.toNat
  | .env k _, .env l _ => decide (k = l)
  | _, _ => false

/-- Two values that differ in every state: `1` and `2`. -/
def Simple.differ {p q : PrimTy} : Simple C Γ p → Simple C Γ q → Bool
  | .lit n _, .lit m _ => !decide (n = m)
  | .bool a, .bool b => a != b
  | _, _ => false

/-- Every place `t` may take, `s` takes: `[*]` covers `[k]`. -/
def FStep.covers : FStep C Γ → FStep C Γ → Bool
  | .any, _ => true
  | .field f, .field g => decide (f = g)
  | .key v, .key w => Simple.same v w
  | .idx v, .idx w => Simple.same v w
  | _, _ => false

/-- No place both take: `.balance` and `.nonce`, `[1]` and `[2]`. -/
def FStep.apart : FStep C Γ → FStep C Γ → Bool
  | .field f, .field g => !decide (f = g)
  | .key v, .key w => Simple.differ v w
  | .idx v, .idx w => Simple.differ v w
  | _, _ => false

/-- `p` covers a part of `q` from its start on. -/
def coversSteps : List (FStep C Γ) → List (FStep C Γ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: q => a.covers b && coversSteps p q

/-- Some step of `p` and `q` parts. -/
def apartSteps : List (FStep C Γ) → List (FStep C Γ) → Bool
  | a :: p, b :: q => a.apart b || apartSteps p q
  | _, _ => false

/-- `p` parts from `q`, or goes on below it. -/
def belowSteps : List (FStep C Γ) → List (FStep C Γ) → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: p, b :: q => a.apart b || belowSteps p q

/-- The same state variable, or the same alias local. -/
def FBase.same : FBase Γ → FBase Γ → Bool
  | .root r, .root r' => decide (r = r')
  | .alias i, .alias j => i.toNat == j.toNat
  | _, _ => false

/-- A state variable that holds no reference: no alias points into it. -/
def primRoot (C : Contract) (r : Name) : Bool :=
  match C.rootType r with
  | some (.prim _) => true
  | _ => false

/-- **Two bases with no location in common**: two state variables, or an alias
and a state variable of a value type.  An alias may point into any other
variable, and two aliases to one place, so neither is apart. -/
def FBase.apart (C : Contract) : FBase Γ → FBase Γ → Bool
  | .root r, .root r' => !decide (r = r')
  | .root r, .alias _ => primRoot C r
  | .alias _, .root r => primRoot C r
  | .alias _, .alias _ => false

/-- `l` covers `l'`: `bank.balances[*]` covers `bank.balances[i]`. -/
def FLoc.covers {T U : Ty} (l : FLoc C Γ T) (l' : FLoc C Γ U) : Bool :=
  l.base.same l'.base && coversSteps l.steps l'.steps

/-- `l` and `l'` have no location in common: `bank.balances[*]`, `bank.total`. -/
def FLoc.apart {T U : Ty} (l : FLoc C Γ T) (l' : FLoc C Γ U) : Bool :=
  l.base.apart C l'.base || (l.base.same l'.base && apartSteps l.steps l'.steps)

/-- A write at `l` keeps the length and the shape of what `l'` holds: `l` is
elsewhere, or strictly below it (`xs[3]` and `xs`). -/
def FLoc.strictlyBelow {T U : Ty} (l : FLoc C Γ T) (l' : FLoc C Γ U) : Bool :=
  l.base.apart C l'.base || (l.base.same l'.base && belowSteps l.steps l'.steps)

/-- Every object the second names, the first does: `any` covers `xs`. -/
def FObj.covers {R S : RefTy} : FObj Γ R → FObj Γ S → Bool
  | .any, _ => true
  | .at i, .at j => i.toNat == j.toNat
  | .at _, .any => false

/-- Every index the second names, the first does: `[*]` covers `[k]`. -/
def FKey.covers {p : PrimTy} : FKey C Γ p → FKey C Γ p → Bool
  | .any, _ => true
  | .at v, .at w => Simple.same v w
  | .at _, .any => false

/-- Two indexes never equal: `[0]` and `[1]`; `[i]` and `[j]` may be. -/
def FKey.apart {p : PrimTy} : FKey C Γ p → FKey C Γ p → Bool
  | .at v, .at w => Simple.differ v w
  | _, _ => false

/-- Every slot the second names, the first does: `xs[*]` covers `xs[k]`. -/
def FSlot.covers {R S : RefTy} : FSlot C Γ R → FSlot C Γ S → Bool
  | .any, _ => true
  | .field f, .field g => decide (f = g)
  | .index _ i, .index _ j => i.covers j
  | _, _ => false

/-- Two slots of one object never the same: `p.balance` and `p.token`. -/
def FSlot.apart {R S : RefTy} : FSlot C Γ R → FSlot C Γ S → Bool
  | .field f, .field g => !decide (f = g)
  | .index _ i, .index _ j => i.apart j
  | _, _ => false

/-- `m` covers `m'`: `xs[*]` covers `xs[i]`. -/
def FMem.covers (m m' : FMem C Γ) : Bool :=
  decide (m.R = m'.R) && m.obj.covers m'.obj && m.slot.covers m'.slot

/-- No slot in common: objects of two types, or two slots that part.  Two
memory locals of one type may point to one object, so they are not apart. -/
def FMem.apart (m m' : FMem C Γ) : Bool :=
  !decide (m.R = m'.R) || m.slot.apart m'.slot

/-- `F` covers every location of `G`. -/
def LoopFrame.covers (F G : LoopFrame C Γ) : Bool :=
  (G.store.all fun l' => F.store.any fun l => l.2.covers l'.2) &&
    G.mem.all fun m' => F.mem.any fun m => m.covers m'

end Solidity.LoopFrames
