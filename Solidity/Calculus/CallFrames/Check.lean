import Solidity.Calculus.CallFrames.LocSet
import Solidity.Calculus.Blocks

/-!
# The checker of a callee against its location sets

`Prog.framed A R body` checks a callee's body against what it declares: the
locations `A` it may write (`assignable`, Dafny's `modifies`) and, when it
declares any, the locations `R` it may read (`reads`).  It follows the body
once (`Prog.flow`), keeping for each local what it holds in terms of the
callee's parameters: a value local the key it was assigned (`uint a = to;`),
a storage local the location it names (`Person storage p = persons[i];`),
each `none` where that is not known.  A write must land in `A` by the
symbolic comparison (`Sym.covers`): `balances[a] = v;` is checked against
`balances[to]`.  A key that is not known is any key, so it needs
`balances[*]`.

Every branch, loop body and called body is followed; a loop starts from what
its body does not overwrite, checked to be an invariant.  A write through a
storage local that is not known, a payment, a `try`, a memory statement and
an array operation on a returned receiver are refused: `none`.

The definitions are `casesOn` recursions, which the kernel evaluates: a check
is `rfl` (Gate G0, conditions 1 and 2).
-/

namespace Solidity.CallFrames

variable {C : Contract} {ps : Ctx}

/-! ## What the locals hold -/

/-- What is known of a local of type `t` in terms of the callee's
parameters: a value's key, a storage local's location. -/
@[reducible] def Abs (C : Contract) (ps : Ctx) : LTy → Type
  | .val p => Option (Simple C ps p)
  | .alias _ => Option (Sym C ps)
  | _ => Unit

/-- Nothing known. -/
def Abs.unk : (t : LTy) → Abs C ps t
  | .val _ => none
  | .alias _ => none
  | .mem _ => ()
  | .old => ()
  | .oldNet => ()
  | .kint => ()

/-- What is known of each local of `Γ`. -/
def AbsEnv (C : Contract) (ps : Ctx) : Ctx → Type
  | [] => Unit
  | t :: Γ => Abs C ps t × AbsEnv C ps Γ

/-- What `a` knows, `b` knows the same: `a` may stand for `b`. -/
def Abs.le : (t : LTy) → Abs C ps t → Abs C ps t → Bool
  | .val _, a, b => Option.casesOn a true fun s => Option.casesOn b false fun s' =>
      decide (keyCode s = keyCode s')
  | .alias _, a, b => Option.casesOn a true fun y => Option.casesOn b false fun z => y.covers z
      && Nat.beq y.steps.length z.steps.length
  | .mem _, _, _ => true
  | .old, _, _ => true
  | .oldNet, _, _ => true
  | .kint, _, _ => true

namespace AbsEnv

/-- What is known of the local at a position. -/
def get : {Γ : Ctx} → {t : LTy} → Idx Γ t → AbsEnv C ps Γ → Abs C ps t
  | _, _, i => Idx.casesOn (motive := fun Γ t _ => AbsEnv C ps Γ → Abs C ps t) i
      (fun e => e.1) (fun i e => AbsEnv.get i e.2)
  termination_by structural _ _ i => i

/-- The local at a position assigned. -/
def set : {Γ : Ctx} → {t : LTy} → Idx Γ t → Abs C ps t → AbsEnv C ps Γ → AbsEnv C ps Γ
  | _, _, i => Idx.casesOn (motive := fun Γ t _ => Abs C ps t → AbsEnv C ps Γ → AbsEnv C ps Γ) i
      (fun a e => (a, e.2)) (fun i a e => (e.1, AbsEnv.set i a e.2))
  termination_by structural _ _ i => i

/-- A scope's locals popped. -/
def drop {Γ : Ctx} : {Δ : Ctx} → Ext Γ Δ → AbsEnv C ps Δ → AbsEnv C ps Γ
  | _, h => Ext.casesOn (motive := fun Δ _ => AbsEnv C ps Δ → AbsEnv C ps Γ) h (fun e => e)
      (fun h e => AbsEnv.drop h e.2)
  termination_by structural _ h => h

/-- The locals `ρ` on top. -/
def append {Γ : Ctx} : (ρ : Ctx) → AbsEnv C ps ρ → AbsEnv C ps Γ → AbsEnv C ps (ρ ++ Γ)
  | [], _, e => e
  | _ :: ρ, r, e => (r.1, append ρ r.2 e)

/-- The top `ρ` of the locals. -/
def take {Γ : Ctx} : (ρ : Ctx) → AbsEnv C ps (ρ ++ Γ) → AbsEnv C ps ρ
  | [], _ => ()
  | _ :: ρ, e => (e.1, take ρ e.2)

/-- Nothing known of any local. -/
def unk : (Γ : Ctx) → AbsEnv C ps Γ
  | [] => ()
  | t :: Γ => (Abs.unk t, unk Γ)

/-- The locals `W` writes, forgotten: positions from `d` on. -/
def forget (W : List (LTy × Nat)) : (Γ : Ctx) → Nat → AbsEnv C ps Γ → AbsEnv C ps Γ
  | [], _, _ => ()
  | t :: Γ, d, e => (if W.contains (t, d) then Abs.unk t else e.1, forget W Γ (d + 1) e.2)

/-- `a` may stand for `b`, local by local. -/
def le : (Γ : Ctx) → AbsEnv C ps Γ → AbsEnv C ps Γ → Bool
  | [], _, _ => true
  | t :: Γ, a, b => Abs.le t a.1 b.1 && le Γ a.2 b.2

/-- What two branches both know. -/
def meet : (Γ : Ctx) → AbsEnv C ps Γ → AbsEnv C ps Γ → AbsEnv C ps Γ
  | [], _, _ => ()
  | t :: Γ, a, b => (if Abs.le t a.1 b.1 then a.1 else Abs.unk t, meet Γ a.2 b.2)

end AbsEnv

/-! ## What the parameters hold -/

/-- Each parameter is itself where the callee is entered: `to` is the key
`to`, `p` the location `p`. -/
def Abs.self : (t : LTy) → Idx ps t → Abs C ps t
  | .val _, i => some (.local i)
  | .alias R, i => some ⟨.alias R i, []⟩
  | .mem _, _ => ()
  | .old, _ => ()
  | .oldNet, _ => ()
  | .kint, _ => ()

/-- What is known where the callee is entered, over an embedding of the
parameters. -/
def AbsEnv.selfOf : (Γ : Ctx) → ((t : LTy) → Idx Γ t → Idx ps t) → AbsEnv C ps Γ
  | [], _ => ()
  | t :: Γ, f => (Abs.self t (f t .here), selfOf Γ fun u i => f u (.there i))

/-- What is known where the callee is entered. -/
def AbsEnv.self (C : Contract) (ps : Ctx) : AbsEnv C ps ps := AbsEnv.selfOf ps fun _ i => i

/-! ## Expressions -/

section Exprs

variable {Γ : Ctx}

/-- A simple value in terms of the parameters. -/
def keyOf (α : AbsEnv C ps Γ) {p : PrimTy} (s : Simple C Γ p) : Option (Simple C ps p) :=
  Simple.casesOn (motive := fun p _ => Option (Simple C ps p)) s
    (fun n h => some (.lit n h)) (fun b => some (.bool b)) (fun i => AbsEnv.get i α)
    (fun k h => some (.env k h))

/-- A value in terms of the parameters: a simple one. -/
def valOf (α : AbsEnv C ps Γ) {p : PrimTy} (v : Val C Γ p) : Option (Simple C ps p) :=
  match v with
  | .simple s => keyOf α s
  | _ => none

/-- The step an index takes, any where the key is not known. -/
def stepAt {R : RefTy} {k : PrimTy} {V : Ty} (it : IndexTy R k V)
    (i : Option (Simple C ps k)) : Step C ps :=
  Option.casesOn i .any (stepOf it)

mutual

/-- The location a storage path names, in terms of the parameters. -/
def symP (α : AbsEnv C ps Γ) : {T : Ty} → SPath C Γ T → Option (Sym C ps)
  | _, .alias i => AbsEnv.get i α
  | _, .loc l => symL α l

/-- The location `persons[i].age` names, in terms of the parameters. -/
def symL (α : AbsEnv C ps Γ) : {T : Ty} → Loc C Γ T → Option (Sym C ps)
  | _, .root r _ => some ⟨.root r, []⟩
  | _, .field b f _ => (symP α b).map (·.snoc (.field f))
  | _, .index it b i => (symP α b).map (·.snoc (stepAt it (valOf α i)))

end

/-- The location `x ⊕= e` and `x++` write, `none` when it is not in storage. -/
def symO (α : AbsEnv C ps Γ) {p : PrimTy} (l : OpLoc C Γ p) : Option (Sym C ps) :=
  match l with
  | .local _ | .mfield .. | .mindex .. => none
  | .root r _ => some ⟨.root r, []⟩
  | .field b f _ => (symP α b).map (·.snoc (.field f))
  | .index it b i => (symP α b).map (·.snoc (stepAt it (keyOf α i)))

/-- `y` is one of the locations `A`, or part of one. -/
def inSet (A : List (Sym C ps)) (y : Option (Sym C ps)) : Bool :=
  Option.casesOn y false fun y => A.any fun d => d.covers y

/-- `y` meets the locations `R`: it is part of one, or above one. -/
def nearSet (R : List (Sym C ps)) (y : Option (Sym C ps)) : Bool :=
  Option.casesOn y false fun y => R.any fun d => d.meets y

/-! ### Reads -/

mutual

/-- Resolving a storage path reads near `R` only. -/
def readsP (R : List (Sym C ps)) (α : AbsEnv C ps Γ) : {T : Ty} → SPath C Γ T → Bool
  | _, .alias _ => true
  | _, .loc l => readsL R α l

/-- Resolving a location reads near `R` only: `values[i]` reads `i` and the
length of `values`. -/
def readsL (R : List (Sym C ps)) (α : AbsEnv C ps Γ) : {T : Ty} → Loc C Γ T → Bool
  | _, .root _ _ => true
  | _, .field b _ _ => readsP R α b
  | _, .index _ b i => readsP R α b && readsV R α i && nearSet R (symP α b)

/-- A value reads the locations `R` only; memory is refused. -/
def readsV (R : List (Sym C ps)) (α : AbsEnv C ps Γ) : {p : PrimTy} → Val C Γ p → Bool
  | _, .simple _ => true
  | _, .read l => readsL R α l && inSet R (symL α l)
  | _, .binop _ _ _ a b => readsV R α a && readsV R α b
  | _, .unop _ _ _ a => readsV R α a
  | _, .ternary c a b => readsV R α c && readsV R α a && readsV R α b
  | _, .len b _ => readsP R α b && nearSet R (symP α b)
  | _, .modular _ a b k => readsV R α a && readsV R α b && readsV R α k
  | _, .readMem _ => false
  | _, .mlen .. => false
  | _, .hash .. => false

end

/-- A check of reads, waived where the callee declares no `reads`. -/
def chkR (R : Option (List (Sym C ps))) (f : List (Sym C ps) → Bool) : Bool :=
  Option.casesOn R true f

/-- A call's arguments read `R` only. -/
def readsA (R : List (Sym C ps)) (α : AbsEnv C ps Γ) : {qs : Ctx} → Args C Γ qs → Bool
  | _, as => Args.casesOn (motive := fun _ _ => Bool) as true
      (fun as _ _ e => readsA R α as && readsV R α e)
      (fun as _ _ e => readsA R α as && readsP R α e)
      (fun _ _ _ _ => false)
  termination_by structural _ as => as

/-- What a callee's parameters hold, from its arguments. -/
def absArgs (α : AbsEnv C ps Γ) : {qs : Ctx} → Args C Γ qs → AbsEnv C ps qs
  | _, as => Args.casesOn (motive := fun qs _ => AbsEnv C ps qs) as ()
      (fun as _ _ e => (valOf α e, absArgs α as))
      (fun as _ _ e => (symP α e, absArgs α as))
      (fun as _ _ _ => ((), absArgs α as))
  termination_by structural _ as => as

/-- What the caller's locals hold past a call, from what its return
variables hold. -/
def absLeave (α : AbsEnv C ps Γ) {rs Γ' : Ctx} (ret : CallRet Γ rs Γ') :
    AbsEnv C ps rs → AbsEnv C ps Γ' :=
  CallRet.casesOn (motive := fun rs Γ' _ => AbsEnv C ps rs → AbsEnv C ps Γ') ret
    (fun _ => α)
    (fun _ _ res r => Option.casesOn res α fun i => AbsEnv.set i r.1 α)
    (fun {rs} _ r => AbsEnv.append rs r α)
    (fun _ _ _ _ r => (r.1, α))
    (fun _ _ r => (r.1, α))

/-- What an assignment's source reads. -/
def readsS (R : List (Sym C ps)) (α : AbsEnv C ps Γ) {T : Ty} (s : Src C Γ T) : Bool :=
  match s with
  | .val v => readsV R α v
  | _ => false

end Exprs

/-! ## Programs -/

/-- Go on when a check passes. -/
def check {α : Type} (b : Bool) (k : Option α) : Option α := Bool.casesOn b none k

/-- What `x ⊕= e` and `x++` leave known: a local's value is forgotten, a
storage target must be in `A`. -/
def flowO (A : List (Sym C ps)) {Γ : Ctx} (α : AbsEnv C ps Γ) {p : PrimTy} (l : OpLoc C Γ p) :
    Option (AbsEnv C ps Γ) :=
  match l with
  | .local i => some (AbsEnv.set i none α)
  | .root r h => check (inSet A (symO α (.root r h))) (some α)
  | .field b f h => check (inSet A (symO α (.field b f h))) (some α)
  | .index it b i => check (inSet A (symO α (.index it b i))) (some α)
  | .mfield .. | .mindex .. => none

/-- What a storage local is bound to: a path, or the slot a push in `A`
appends. -/
def flowRhs (A : List (Sym C ps)) (R : Option (List (Sym C ps))) {Γ : Ctx} (α : AbsEnv C ps Γ)
    {T : RefTy} (r : ARhs C Γ T) : Option (Option (Sym C ps)) :=
  match r with
  | .path p => check (chkR R fun R => readsP R α p) (some (symP α p))
  | .push b _ => check (inSet A (symP α b)) (some ((symP α b).map (·.snoc .any)))

mutual

/-- **A statement followed**: what the locals hold after it, or `none` where
it may write outside `A`, read outside `R`, or is not one the check reads.
`balances[a] -= v;` with `a` known to be `from` is in `balances[from]`. -/
def Stmt.flow (A : List (Sym C ps)) (R : Option (List (Sym C ps))) : {Γ Γ' : Ctx} →
    Stmt C Γ Γ' → AbsEnv C ps Γ → Option (AbsEnv C ps Γ')
  | _, _, s => Stmt.casesOn
    (motive_1 := fun Γ Γ' _ => AbsEnv C ps Γ → Option (AbsEnv C ps Γ')) s
    (assign := fun l r α => check (inSet A (symL α l))
      (check (chkR R fun R => readsS R α r && readsL R α l) (some α)))
    (rebind := fun i r α => (flowRhs A R α r).map fun y => AbsEnv.set i y α)
    (assignLocal := fun i r α => check (chkR R fun R => readsV R α r)
      (some (AbsEnv.set i (valOf α r) α)))
    (declLocal := fun _ _ init α => Option.casesOn init (some (none, α)) fun e =>
      check (chkR R fun R => readsV R α e) (some (valOf α e, α)))
    (declStorage := fun _ _ init α => Option.casesOn init (some (none, α)) fun r =>
      (flowRhs A R α r).map fun y => (y, α))
    (opAssign := fun _ _ _ l r α => check (chkR R fun R => readsV R α r) (flowO A α l))
    (incDec := fun _ _ l α => flowO A α l)
    (assignIncDec := fun i _ _ l _ α => (flowO A α l).map (AbsEnv.set i none))
    (assignLocalPush := fun i b α => check (inSet A (symP α b)) (some (AbsEnv.set i none α)))
    (pushOpAssign := fun _ _ _ b _ α => check (inSet A (symP α b)) (some α))
    (pushIncDec := fun _ _ b α => check (inSet A (symP α b)) (some α))
    (push := fun b _ _ α => check (inSet A (symP α b)) (some α))
    (pop := fun b α => check (inSet A (symP α b)) (some α))
    (transfer := fun _ _ _ => none) (send := fun _ _ _ _ _ => none)
    (declMem := fun _ _ _ _ _ _ => none) (rebindMem := fun _ _ _ => none)
    (assignFromMem := fun _ _ _ => none) (assignMem := fun _ _ _ => none)
    (delete := fun l α => check (inSet A (symL α l)) (some α))
    (deleteMem := fun _ _ _ => none) (assignNew := fun _ _ _ _ => none)
    (ite := fun {Γ _ _} c thn els α => check (chkR R fun R => readsV R α c)
      ((Prog.flow A R thn α).bind fun β => (Prog.flow A R els α).map fun γ =>
        AbsEnv.meet Γ (β.drop thn.ext) (γ.drop els.ext)))
    (require := fun c α => check (chkR R fun R => readsV R α c) (some α))
    (assert := fun c α => check (chkR R fun R => readsV R α c) (some α))
    (revert := fun α => some α) (assumeFalse := fun α => some α)
    (call := fun {_ _ _ rs _} _ args ret body α =>
      check (ret.noMem && chkR R fun R => readsA R α args)
        ((Prog.flow A R body (AbsEnv.append rs (AbsEnv.unk rs) (absArgs α args))).map fun β =>
          absLeave α ret (AbsEnv.take rs (β.drop body.ext))))
    (tryCall := fun _ _ _ _ _ _ _ _ _ _ _ => none)
    -- the loop starts from what its body does not overwrite, an invariant
    (loop := fun {Γ _} _ c body α =>
      let α' := AbsEnv.forget (Prog.writesAt 0 body) Γ 0 α
      check (AbsEnv.le Γ α' α && chkR R fun R => readsV R α' c)
        ((Prog.flow A R body α').bind fun β => check (AbsEnv.le Γ α' (β.drop body.ext)) (some α')))
    (block := fun body α => (Prog.flow A R body α).map (·.drop body.ext))
    (callReceiver := fun _ _ _ _ _ _ => none)
    (callReceiverPush := fun _ _ _ _ _ _ _ => none)
    -- every frame of the unrolling, as `Stmt.within` follows it
    (callRec := fun {_ _ _ rs} _ _ args ret body α =>
      check (ret.noMem && chkR R fun R => readsA R α args)
        ((Prog.flow A R (body ()) (AbsEnv.append rs (AbsEnv.unk rs) (absArgs α args))).map fun β =>
          absLeave α ret (AbsEnv.take rs (β.drop (body ()).ext))))
    (revertData := fun _ α => check (chkR R fun _ => false) (some α))
    (catchData := fun _ _ _ _ _ _ _ _ _ => none)
  termination_by structural _ _ s => s

/-- A sequence followed. -/
def Prog.flow (A : List (Sym C ps)) (R : Option (List (Sym C ps))) : {Γ Γ' : Ctx} →
    Prog C Γ Γ' → AbsEnv C ps Γ → Option (AbsEnv C ps Γ')
  | _, _, P => Prog.casesOn
    (motive_2 := fun Γ Γ' _ => AbsEnv C ps Γ → Option (AbsEnv C ps Γ')) P (fun α => some α)
      (fun s P α => (Stmt.flow A R s α).bind fun β => Prog.flow A R P β)
  termination_by structural _ _ P => P

end

/-- **A callee checked against its location sets**, entered with its return
variables `rs` on its parameters: it writes the locations `A` only and, when
it declares `reads R`, reads the locations `R` only. -/
def framed (A : LocSet C ps) (R : Option (LocSet C ps)) {rs Γf : Ctx}
    (body : Prog C (rs ++ ps) Γf) : Bool :=
  (Prog.flow A.syms (R.map (·.syms)) body
    (AbsEnv.append rs (AbsEnv.unk rs) (AbsEnv.self C ps))).isSome

/-- **`assignable A`**: the callee writes the locations `A` only. -/
def assigns (A : LocSet C ps) {rs Γf : Ctx} (body : Prog C (rs ++ ps) Γf) : Bool :=
  framed A none body

/-- **`reads R`**: the callee writes nothing and reads the locations `R`
only, as Dafny's `reads` says of a function. -/
def reads (R : LocSet C ps) {rs Γf : Ctx} (body : Prog C (rs ++ ps) Γf) : Bool :=
  framed [] (some R) body

end Solidity.CallFrames
