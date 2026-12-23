import Solidity.Calculus.LoopFrames.Locations

/-!
# The locations a program writes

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
