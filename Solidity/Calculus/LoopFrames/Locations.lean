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
* `Prog.foot` computes the locations a program writes, following aliases:
  `Account storage a = accounts[k]; a.balance = 1;` writes `accounts[k].balance`.
  It is `none` where a write cannot be named (an alias rebound in a loop), where
  the program allocates, pays or calls out, and at a `delete` of memory and a
  `values.push() += e;`, which it does not follow.
* `Prog.admits` accepts a frame that covers what the program writes.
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

/-! ## What the locals hold, in terms of the loop's start -/

/-- What is known of a local: the value, the location or the object it held
where the loop started; `none` where nothing is. -/
@[reducible] def AVal (C : Contract) (Γ₀ : Ctx) : LTy → Type
  | .val p => Option (Simple C Γ₀ p)
  | .alias R => Option (FLoc C Γ₀ (.ref R))
  | .mem R => Option (Idx Γ₀ (.mem R))
  | .old | .oldNet | .kint => Unit

/-- Nothing known of a local. -/
def AVal.unknown : (t : LTy) → AVal C Γ₀ t
  | .val _ | .alias _ | .mem _ => (none : Option _)
  | .old | .oldNet | .kint => ()

/-- What is known of every local of `Γ`. -/
abbrev AEnv (C : Contract) (Γ₀ Γ : Ctx) : Type := (t : LTy) → Idx Γ t → AVal C Γ₀ t

namespace AEnv

/-- Where the loop starts, every local holds what it holds. -/
def start : AEnv C Γ Γ
  | .val _, i => some (.local i)
  | .alias _, i => some (.alias i)
  | .mem _, i => some i
  | .old, _ | .oldNet, _ | .kint, _ => ()

/-- The locals of `W` no longer known. -/
def forget (W : List (LTy × Nat)) (ρ : AEnv C Γ₀ Γ) : AEnv C Γ₀ Γ := fun t i =>
  if (t, i.toNat) ∈ W then AVal.unknown t else ρ t i

/-- What is known, with a declared local in front: `Acc storage a = accounts[k];`. -/
def push {t : LTy} (x : AVal C Γ₀ t) (ρ : AEnv C Γ₀ Γ) : AEnv C Γ₀ (t :: Γ)
  | _, .here => x
  | u, .there i => ρ u i

/-- What is known after an assignment: `a = accounts[1];`. -/
def set {t : LTy} (i : Idx Γ t) (x : AVal C Γ₀ t) (ρ : AEnv C Γ₀ Γ) : AEnv C Γ₀ Γ := fun u j =>
  if h : t = u then if i.toNat = j.toNat then h ▸ x else ρ u j else ρ u j

/-- The locals a scope declares on top, unknown. -/
def under (ρ : AEnv C Γ₀ Γ) : {Δ : Ctx} → Ext Γ Δ → AEnv C Γ₀ Δ
  | _, h => Ext.casesOn (motive := fun Δ _ => AEnv C Γ₀ Δ) h ρ
      (fun {t} {_} h => (under ρ h).push (AVal.unknown t))
  termination_by structural _ h => h

end AEnv

/-! ## Values and paths in terms of the loop's start -/

section Abs

variable (ρ : AEnv C Γ₀ Γ)

/-- A simple value as one read where the loop starts: `k` while nothing writes `k`. -/
def absSimple {p : PrimTy} : Simple C Γ p → Option (Simple C Γ₀ p)
  | .lit n h => some (.lit n h)
  | .bool b => some (.bool b)
  | .local i => ρ _ i
  | .env k h => some (.env k h)

/-- A value as one read where the loop starts; `none` for `i + 1`. -/
def absVal {p : PrimTy} : Val C Γ p → Option (Simple C Γ₀ p)
  | .simple s => absSimple ρ s
  | _ => none

/-- The index a known value names, `[*]` where it is not known. -/
def FKey.ofO {p : PrimTy} : Option (Simple C Γ₀ p) → FKey C Γ₀ p
  | some v => .at v
  | none => .any

mutual

/-- The location a storage path names, an alias followed: `a.balance` under
`Account storage a = accounts[k];` is `accounts[k].balance`. -/
def absSPath : {T : Ty} → SPath C Γ T → Option (FLoc C Γ₀ T)
  | _, .alias i => ρ _ i
  | _, .loc l => absLoc l

/-- A storage path where the loop starts: `a.balance` is `accounts[k].balance`. -/
def absLoc : {T : Ty} → Loc C Γ T → Option (FLoc C Γ₀ T)
  | _, .root r h => some (.root r h)
  | _, .field b f h => (absSPath b).map fun l => .field l f h
  | _, .index it b i => (absSPath b).map fun l => .index it l (.ofO (absVal ρ i))

end

/-- The object a memory path names: a local's, or any of its type. -/
def absObj {R : RefTy} : MPath C Γ (.ref R) → FObj Γ₀ R
  | .var i _ => match (ρ _ i : Option (Idx Γ₀ (.mem R))) with
    | some j => .at j
    | none => .any
  | .loc _ => .any

/-- The memory location of `p.balance` or `xs[i]`, its object where it is known. -/
def absMLoc {T : Ty} : MLoc C Γ T → FMem C Γ₀
  | .field b f _ => ⟨_, absObj ρ b, .field f⟩
  | .index a b i => ⟨_, absObj ρ b, .index a (.ofO (absVal ρ i))⟩

/-- What a memory local bound to a path holds. -/
def absMPath {R : RefTy} : MPath C Γ (.ref R) → Option (Idx Γ₀ (.mem R))
  | .var i _ => ρ _ i
  | .loc _ => none

/-- What a call's parameters hold. -/
def absArgs : {ps : Ctx} → Args C Γ ps → AEnv C Γ₀ ps
  | _, as => Args.casesOn (motive := fun ps _ => AEnv C Γ₀ ps) as (fun _ i => nomatch i)
      (fun as _ _ e => (absArgs as).push (t := .val _) (absVal ρ e))
      (fun as _ _ p => (absArgs as).push (t := .alias _) (absSPath ρ p))
      (fun as _ _ p => (absArgs as).push (t := .mem _) (absMPath ρ p))
  termination_by structural _ as => as

/-- One storage location written. -/
def oneStore {T : Ty} (l : Option (FLoc C Γ₀ T)) : Option (LoopFrame C Γ₀) :=
  l.map fun l => ⟨[⟨T, l⟩], []⟩

/-- What `x ⊕= e` or `x++` writes. -/
def footOp {p : PrimTy} : OpLoc C Γ p → Option (LoopFrame C Γ₀)
  | .local _ => some {}
  | .root r h => oneStore (some (.root r h))
  | .field b f h => oneStore (absLoc ρ (.field b f h))
  | .index it b i => oneStore (absLoc ρ (.index it b (.simple i)))
  | .mfield b f h => some ⟨[], [absMLoc ρ (.field b f h)]⟩
  | .mindex a b i => some ⟨[], [absMLoc ρ (.index a b (.simple i))]⟩

/-- What is known of the locals after a statement: a declaration or an
assignment names the new value; past any other, the locals it writes and the
ones it declares are unknown. -/
def next {Γ' : Ctx} (s : Stmt C Γ Γ') : AEnv C Γ₀ Γ' :=
  (Stmt.casesOn (motive_1 := fun Γ Γ' _ => AEnv C Γ₀ Γ → Option (AEnv C Γ₀ Γ')) s
    (assign := fun _ _ _ => none)
    (rebind := fun i r ρ => match r with
      | .path p => some (ρ.set (t := .alias _) i (absSPath ρ p))
      | .push .. => none)
    (assignLocal := fun i r ρ => some (ρ.set (t := .val _) i (absVal ρ r)))
    (declLocal := fun _ _ init ρ => match init with
      | some e => some (ρ.push (t := .val _) (absVal ρ e))
      | none => none)
    (declStorage := fun _ _ init ρ => match init with
      | some (.path p) => some (ρ.push (t := .alias _) (absSPath ρ p))
      | _ => none)
    (opAssign := fun _ _ _ _ _ _ => none) (incDec := fun _ _ _ _ => none)
    (assignIncDec := fun _ _ _ _ _ _ => none) (assignLocalPush := fun _ _ _ => none)
    (pushOpAssign := fun _ _ _ _ _ _ => none) (pushIncDec := fun _ _ _ _ => none)
    (push := fun _ _ _ _ => none) (pop := fun _ _ => none)
    (transfer := fun _ _ _ => none) (send := fun _ _ _ _ _ => none)
    (declMem := fun _ _ init _ _ ρ => match init with
      | some (.alias p) => some (ρ.push (t := .mem _) (absMPath ρ p))
      | _ => none)
    (rebindMem := fun i r ρ => match r with
      | .alias p => some (ρ.set (t := .mem _) i (absMPath ρ p))
      | _ => none)
    (assignFromMem := fun _ _ _ => none) (assignMem := fun _ _ _ => none)
    (delete := fun _ _ => none) (deleteMem := fun _ _ _ => none)
    (assignNew := fun _ _ _ _ => none) (ite := fun _ _ _ _ => none)
    (require := fun _ _ => none) (assert := fun _ _ => none) (revert := fun _ => none)
    (assumeFalse := fun _ => none) (call := fun _ _ _ _ _ => none)
    (tryCall := fun _ _ _ _ _ _ _ _ _ _ _ => none) (loop := fun _ _ _ _ => none)
    (block := fun _ _ => none) (callReceiver := fun _ _ _ _ _ _ => none)
    (callReceiverPush := fun _ _ _ _ _ _ _ => none) (callRec := fun _ _ _ _ _ _ => none)
    (revertData := fun _ _ => none) (catchData := fun _ _ _ _ _ _ _ _ _ => none) ρ).getD
  ((ρ.forget (s.writesAt 0)).under s.ext)

end Abs

/-! ## What a program writes -/

mutual

/-- **The locations a statement writes**, aliases followed: `none` where one
cannot be named, or where the statement allocates, pays or calls out. -/
def _root_.Solidity.Stmt.foot : {Γ Γ' : Ctx} → Stmt C Γ Γ' → AEnv C Γ₀ Γ → Option (LoopFrame C Γ₀)
  | _, _, s => Stmt.casesOn (motive_1 := fun Γ _ _ => AEnv C Γ₀ Γ → Option (LoopFrame C Γ₀)) s
    (assign := fun l _ ρ => oneStore (absLoc ρ l))
    (rebind := fun _ r _ => match r with
      | .path _ => some {}
      | .push .. => none)
    (assignLocal := fun _ _ _ => some {}) (declLocal := fun _ _ _ _ => some {})
    (declStorage := fun _ _ init _ => match init with
      | none | some (.path _) => some {}
      | some (.push ..) => none)
    (opAssign := fun _ _ _ l _ ρ => footOp ρ l) (incDec := fun _ _ l ρ => footOp ρ l)
    (assignIncDec := fun _ _ _ l _ ρ => footOp ρ l)
    (assignLocalPush := fun _ b ρ => oneStore (absSPath ρ b))
    (pushOpAssign := fun _ _ _ _ _ _ => none) (pushIncDec := fun _ _ _ _ => none)
    (push := fun b _ _ ρ => oneStore (absSPath ρ b)) (pop := fun b ρ => oneStore (absSPath ρ b))
    (transfer := fun _ _ _ => none) (send := fun _ _ _ _ _ => none)
    (declMem := fun _ _ init _ _ _ => match init with
      | some (.alias _) => some {}
      | _ => none)
    (rebindMem := fun _ r _ => match r with
      | .alias _ => some {}
      | _ => none)
    (assignFromMem := fun l _ ρ => oneStore (absLoc ρ l))
    (assignMem := fun l _ ρ => some ⟨[], [absMLoc ρ l]⟩)
    (delete := fun l ρ => oneStore (absLoc ρ l)) (deleteMem := fun _ _ _ => none)
    (assignNew := fun _ _ _ _ => none)
    (ite := fun _ thn els ρ => joinO (Prog.foot thn ρ) (Prog.foot els ρ))
    (require := fun _ _ => some {}) (assert := fun _ _ => some {}) (revert := fun _ => some {})
    (assumeFalse := fun _ => some {})
    (call := fun {_ _ ps rs _} _ args ret body ρ =>
      if ret.noMem then Prog.foot body ((absArgs ρ args).under (Ext.append ps rs)) else none)
    (tryCall := fun _ _ _ _ _ _ _ _ _ _ _ => none)
    (loop := fun _ _ body ρ => Prog.foot body (ρ.forget (Prog.writesAt 0 body)))
    (block := fun body ρ => Prog.foot body ρ)
    (callReceiver := fun _ _ _ _ _ _ => none)
    (callReceiverPush := fun _ _ _ _ _ _ _ => none)
    (callRec := fun {_ _ ps rs} _ _ args ret body ρ =>
      if ret.noMem then Prog.foot (body ()) ((absArgs ρ args).under (Ext.append ps rs)) else none)
    (revertData := fun _ _ => some {})
    (catchData := fun _ _ _ _ _ _ _ _ _ => none)
  termination_by structural _ _ s => s

/-- The locations a program writes, each statement read after the ones before. -/
def _root_.Solidity.Prog.foot : {Γ Γ' : Ctx} → Prog C Γ Γ' → AEnv C Γ₀ Γ → Option (LoopFrame C Γ₀)
  | _, _, P => Prog.casesOn (motive_2 := fun Γ _ _ => AEnv C Γ₀ Γ → Option (LoopFrame C Γ₀)) P
      (fun _ => some {})
      (fun s P ρ => joinO (Stmt.foot s ρ) (Prog.foot P (next ρ s)))
  termination_by structural _ _ P => P

end

/-! ## A loop's frame -/

/-- What is known at the head of a loop: the locals its body does not write. -/
def headEnv {Γ₁ : Ctx} (body : Prog C Γ Γ₁) : AEnv C Γ Γ :=
  AEnv.start.forget (Prog.writesAt 0 body)

/-- The locals of the loop's context its body writes (`Prog.frame`'s). -/
def _root_.Solidity.Prog.locals {Γ₁ : Ctx} (body : Prog C Γ Γ₁) : List ((t : LTy) × Idx Γ t) :=
  (Prog.writesAt 0 body).filterMap fun (t, n) => (Γ.idx? n t).map (⟨t, ·⟩)

/-- **The computed frame of a loop**: the locations its body writes. -/
def _root_.Solidity.Prog.fineFrame {Γ₁ : Ctx} (body : Prog C Γ Γ₁) : Option (LoopFrame C Γ) :=
  body.foot (headEnv body)

/-- **`F` is a frame of the loop**: it covers every location the body writes. -/
def _root_.Solidity.Prog.admits {Γ₁ : Ctx} (body : Prog C Γ Γ₁) (F : LoopFrame C Γ) : Bool :=
  match body.fineFrame with
  | some G => F.covers G
  | none => false

end Solidity.LoopFrames
