import Solidity.Typing.CleanTailRun

/-!
# The flow-sensitive clean-tail check

`Prog.exposesNone` (`Typing/CleanTailRun.lean`) refuses every release of
storage (a `pop`, `delete` or assignment of more than a word) while the frame or
a caller holds a storage alias.  `Prog.exposesNoneFlow` follows the program
instead: a release makes the aliases in scope *stale* (they may point into what
it released), and a write through a stale alias is refused, a read is not.
Receiver calls, `try` and `catch` stay as strict as they were (`Flow.whole`).

A set of stale aliases is a `List Bool` along the context, innermost first; a
missing entry is not stale.
-/

namespace Solidity

variable {C : Contract}

/-! ## Sets of stale aliases -/

def LTy.isAlias : LTy → Bool
  | .alias _ => true
  | _ => false

namespace Stale

/-- Every alias of `Γ`: what a release leaves. -/
def all (Γ : Ctx) : List Bool := Γ.map LTy.isAlias

/-- Some alias is stale. -/
def some? (D : List Bool) : Bool := D.any id

/-- Stale on one of two paths. -/
def join : List Bool → List Bool → List Bool
  | [], E => E
  | D, [] => D
  | a :: D, b :: E => (a || b) :: join D E

def le : List Bool → List Bool → Bool
  | [], _ => true
  | a :: D, E => (!a || E.headD false) && le D E.tail

/-- The innermost `n` entries, written out. -/
def take : Nat → List Bool → List Bool
  | 0, _ => []
  | n + 1, D => D.headD false :: take n D.tail

/-- Is the local at `i` stale? -/
def at_ : {Γ : Ctx} → {t : LTy} → Idx Γ t → List Bool → Bool
  | _, _, .here, D => D.headD false
  | _, _, .there i, D => at_ i D.tail

/-- The local at `i` rebound: stale exactly if `b`. -/
def set (b : Bool) : {Γ : Ctx} → {t : LTy} → Idx Γ t → List Bool → List Bool
  | _, _, .here, D => b :: D.tail
  | _, _, .there i, D => D.headD false :: set b i D.tail

end Stale

/-! ## What a statement writes through

A path has one base: a state variable, never stale, or an alias. -/

mutual

def SPath.stale {Γ : Ctx} (D : List Bool) : {T : Ty} → SPath C Γ T → Bool
  | _, .alias i => Stale.at_ i D
  | _, .loc l => l.stale D

def Loc.stale {Γ : Ctx} (D : List Bool) : {T : Ty} → Loc C Γ T → Bool
  | _, .root _ _ => false
  | _, .field b _ _ | _, .index _ b _ => b.stale D

end

def OpLoc.stale {Γ : Ctx} (D : List Bool) : {p : PrimTy} → OpLoc C Γ p → Bool
  | _, .field b _ _ | _, .index _ b _ => b.stale D
  | _, _ => false

/-- The parameters bound to stale paths. -/
def Args.stale {Γ : Ctx} (D : List Bool) : {ps : Ctx} → Args C Γ ps → List Bool
  | _, .nil => []
  | _, .snocStorage as _ _ e => e.stale D :: as.stale D
  | _, .snoc as _ _ _ | _, .snocMemory as _ _ _ => false :: as.stale D

/-- The caller's set `D` with the returned locals' `R`. -/
def CallRet.stale {Γ rs Γ' : Ctx} (D R : List Bool) : CallRet Γ rs Γ' → List Bool
  | .none => D
  | .val .. => D
  | .rets _ => Stale.take rs.length R ++ D
  | .mem .. => false :: D
  | .storage .. => R.headD false :: D

/-! ## The analysis -/

/-- What follows a statement that was accepted: whether it may have released
storage, and the aliases stale after it. -/
abbrev Flow := Option (Bool × List Bool)

namespace Flow

/-- A write through a path (stale: refused) that releases nothing. -/
def write (stale : Bool) (D : List Bool) : Flow := if stale then none else some (false, D)

/-- A write through a path that releases what was there, unless a word. -/
def release (stale word : Bool) (Γ : Ctx) (D : List Bool) : Flow :=
  if stale then none else some (if word then (false, D) else (true, Stale.all Γ))

/-- Binding an alias: what it is bound to is stale or not, and `b.push()`
writes through `b`. -/
def bind {Γ : Ctx} {R : RefTy} (D : List Bool) (k : Bool → List Bool) : ARhs C Γ R → Flow
  | .path p => some (false, k (p.stale D))
  | .push b _ => write (b.stale D) (k false)

/-- A statement `ctSafe` decides as a whole, `outer` saying that a caller holds
an alias: refused where `ctSafe` refuses it, and with a stale alias in scope. -/
def whole (outer : Bool) (Γ : Ctx) (D : List Bool) (safe : Bool → Bool) : Flow :=
  if !Stale.some? D && safe outer then some (!(outer || Γ.hasAlias), []) else none

/-- One path after another. -/
def seq (a : Flow) (k : List Bool → Flow) : Flow :=
  match a with
  | none => none
  | some (r, D) => match k D with
    | none => none
    | some (r', D') => some (r || r', D')

/-- Either of two paths, whose scopes end. -/
def either (n m : Nat) : Flow → Flow → Flow
  | some (r, D), some (r', D') => some (r || r', Stale.join (D.drop n) (D'.drop m))
  | _, _ => none

/-- A scope of `n` locals ends. -/
def drop (n : Nat) : Flow → Flow
  | none => none
  | some (r, D) => some (r, D.drop n)

/-- A loop: the least set from `D` that the body, a scope of `n` locals,
keeps.  An unstable pass adds an alias, so a pass more than there are locals
is fuel enough. -/
def loop (n : Nat) (body : List Bool → Flow) : Nat → List Bool → Flow
  | 0, _ => none
  | k + 1, D => match body D with
    | none => none
    | some (r, D') =>
      if Stale.le (D'.drop n) D then some (r, D)
      else loop n body k (Stale.join D (D'.drop n))

/-- A call from `D`, its frame's end being `body`: a callee that may release
storage leaves every alias of the caller stale. -/
def call {Γ rs Γ' : Ctx} (D : List Bool) (ret : CallRet Γ rs Γ') (n : Nat) (body : Flow) : Flow :=
  match body with
  | none => none
  | some (r, D') => some (r, ret.stale (if r then Stale.all Γ else D) (D'.drop n))

end Flow

mutual

/-- One statement from the stale aliases `D`; `none` is a refusal.  `outer`
says that a caller holds an alias, as for `ctSafe`.  `callRec` is refused. -/
def Stmt.flow : {Γ Γ' : Ctx} → Stmt C Γ Γ' → Bool → List Bool → Flow
  | Γ, _, s, outer, D =>
    Stmt.casesOn (motive_1 := fun _ _ _ => Flow) s
    (assign := @fun _ T l _ => .release (l.stale D) T.isPrimitive Γ D)
    (rebind := fun i r => .bind D (Stale.set · i D) r)
    (assignLocal := fun _ _ => some (false, D)) (declLocal := fun _ _ _ => some (false, false :: D))
    (declStorage := fun _ _ init => match init with
      | none => some (false, false :: D)
      | some r => .bind D (· :: D) r)
    (opAssign := fun _ _ _ l _ => .write (l.stale D) D)
    (incDec := fun _ _ l => .write (l.stale D) D)
    (assignIncDec := fun _ _ _ l _ => .write (l.stale D) D)
    (assignLocalPush := fun _ b => .write (b.stale D) D)
    (pushOpAssign := fun _ _ _ b _ => .write (b.stale D) D)
    (pushIncDec := fun _ _ b => .write (b.stale D) D) (push := fun b _ _ => .write (b.stale D) D)
    (pop := @fun _ E b => .release (b.stale D) E.isPrimitive Γ D)
    (transfer := fun _ _ => some (false, D)) (send := fun _ _ _ _ => some (false, D))
    (declMem := fun _ _ _ _ _ => some (false, false :: D)) (rebindMem := fun _ _ => some (false, D))
    (assignFromMem := fun l _ => .release (l.stale D) false Γ D)
    (assignMem := fun _ _ => some (false, D))
    (delete := @fun _ T l => .release (l.stale D) T.isPrimitive Γ D)
    (deleteMem := fun _ _ => some (false, D))
    (assignNew := fun l _ _ => match l with
      | .store l => .release (l.stale D) false Γ D
      | .mem _ => some (false, D))
    (ite := fun _ thn els => .either thn.ext.depth els.ext.depth (thn.flow outer D)
      (els.flow outer D))
    (require := fun _ => some (false, D)) (assert := fun _ => some (false, D))
    (revert := some (false, D)) (assumeFalse := some (false, D))
    (call := @fun _ _ _ rs _ _ args ret body => .call D ret body.ext.depth
      (body.flow (outer || Γ.hasAlias) (List.replicate rs.length false ++ args.stale D)))
    (callReceiver := fun _ _ _ _ _ => .whole outer Γ D s.ctSafe)
    (callReceiverPush := fun _ _ _ _ _ _ => .whole outer Γ D s.ctSafe)
    (tryCall := fun _ _ _ _ _ _ _ _ _ _ => .whole outer Γ D s.ctSafe)
    (callRec := fun _ _ _ _ _ => none)
    (loop := fun _ _ body => .loop body.ext.depth (body.flow outer) (Γ.length + 1) D)
    (block := fun body => .drop body.ext.depth (body.flow outer D))
    (revertData := fun _ => some (false, D))
    (catchData := fun _ _ _ _ _ _ _ _ => .whole outer Γ D s.ctSafe)
  termination_by structural _ _ s => s

/-- A program from the stale aliases `D`. -/
def Prog.flow : {Γ Γ' : Ctx} → Prog C Γ Γ' → Bool → List Bool → Flow
  | _, _, P, outer, D => Prog.casesOn (motive_2 := fun _ _ _ => Flow) P (some (false, D))
      (fun s P => .seq (s.flow outer D) (P.flow outer))
  termination_by structural _ _ P => P

end

/-- **No write goes through an alias that a release may have left dangling**,
from a context whose aliases are live; `callRec` is refused, and `Flow.whole`. -/
def Prog.exposesNoneFlow {Γ Γ' : Ctx} (P : Prog C Γ Γ') : Bool := (P.flow false []).isSome

end Solidity
