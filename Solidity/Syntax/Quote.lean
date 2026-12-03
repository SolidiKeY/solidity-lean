import Lean.Util.ShareCommon
import Std.Data.HashMap
import Solidity.Syntax.Scoped

/-!
# Quoting the scoped syntax

`Syntax/Scoped.lean`'s programs turned back into terms by hand (no
`deriving ToExpr` for an indexed family whose constructors carry proofs), the contract the constant
it names, every proof `Eq.refl` (`rflTrue`, `rflSome`, `rflPrim`), so the
kernel re-checks each one.

A position is its `Idx.here`/`Idx.there` chain.  Every node carries its
context, so the quoted term is a DAG, not a tree (Gate G0, condition 7): each
quoter takes the term of its context `Γe`, a context a statement leaves is
the locals it pushes consed onto `Γe` (`ctxFrom`), and `Prog.quoteShared`
hash-conses the whole (`ShareCommon`), which shares the types and the
equal contexts of sibling scopes too.  Unshared, the tree is 26–37 times
larger (the spike's measure).

The quoter is a pure function: the compiled elaborator runs it, and the
kernel checks its result where it is spliced (`sol{ … }`,
`Syntax/Splice.lean`) or declared (`Prog.define`, as `solc_import`,
`Frontend/Import.lean`, declares every imported program).
-/

namespace Solidity

open Lean (mkConst mkAppN toExpr)

deriving instance Lean.ToExpr for LTy

/-- The expression `Lean.mkConst n []`: the `c` a quoter takes for the
contract named `n`, when the quoter runs as compiled code (`evalExpr`). -/
def quoteConstName (n : Lean.Name) : Lean.Expr :=
  mkAppN (mkConst ``Lean.mkConst)
    #[toExpr n, mkAppN (mkConst ``List.nil [0]) #[mkConst ``Lean.Level]]

/-- `LTy`, the type of a context's elements. -/
def ltyE : Lean.Expr := mkConst ``LTy

/-- `t :: Γ`, at `LTy`. -/
def consE (t : LTy) (Γe : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``List.cons [0]) #[ltyE, toExpr t, Γe]

/-- A context, consed onto `Γe`: `ρ ++ Γ` with `Γe` the term of `Γ`. -/
def ctxOnto (Γe : Lean.Expr) (ρ : Ctx) : Lean.Expr := ρ.foldr consE Γe

/-- A context, as a literal list. -/
def ctxE (Γ : Ctx) : Lean.Expr := ctxOnto (mkAppN (mkConst ``List.nil [0]) #[ltyE]) Γ

/-- The term of `Δ`, sharing `Γe` (the term of `Γ`) when `Δ` is `Γ` with
locals pushed, as every context a statement or block leaves is. -/
def ctxFrom (Γ : Ctx) (Γe : Lean.Expr) (Δ : Ctx) : Lean.Expr :=
  let n := Γ.length
  let m := Δ.length
  if n ≤ m && Δ.drop (m - n) == Γ then ctxOnto Γe (Δ.take (m - n)) else ctxE Δ

/-- The tail of a literal context's term. -/
private def tailE (Γe : Lean.Expr) : Lean.Expr := Γe.appArg!

variable {C : Contract} (c : Lean.Expr)

def Idx.quote : {Γ : Ctx} → {t : LTy} → Lean.Expr → Idx Γ t → Lean.Expr
  | _, _, Γe, @Idx.here t _ => mkAppN (mkConst ``Idx.here) #[toExpr t, tailE Γe]
  | _, _, Γe, @Idx.there u t _ i =>
    mkAppN (mkConst ``Idx.there) #[toExpr u, toExpr t, tailE Γe, Idx.quote (tailE Γe) i]

def Binders.quote : {ρ : Ctx} → Binders ρ → Lean.Expr
  | _, .nil => mkConst ``Binders.nil
  | _, @Binders.snoc ρ bs p x => mkAppN (mkConst ``Binders.snoc) #[ctxE ρ, Binders.quote bs, toExpr p, toExpr x]

def RetBinders.quote : {ρ : Ctx} → RetBinders ρ → Lean.Expr
  | _, .nil => mkConst ``RetBinders.nil
  | _, @RetBinders.snoc ρ bs p x =>
    mkAppN (mkConst ``RetBinders.snoc) #[ctxE ρ, RetBinders.quote bs, toExpr p, toExpr x]
  | _, @RetBinders.snocMem ρ bs R x _ _ =>
    mkAppN (mkConst ``RetBinders.snocMem) #[ctxE ρ, RetBinders.quote bs, toExpr R, toExpr x,
      rflTrue, rflTrue]

def CodeBinder.quote : {κ : Ctx} → CodeBinder κ → Lean.Expr
  | _, .none => mkConst ``CodeBinder.none
  | _, .some x => mkAppN (mkConst ``CodeBinder.some) #[toExpr x]

section Parts

variable {Γ : Ctx} (Γe : Lean.Expr)

def Simple.quote : {p : PrimTy} → Simple C Γ p → Lean.Expr
  | p, .lit n _ => mkAppN (mkConst ``Simple.lit) #[c, Γe, toExpr p, toExpr n, rflTrue]
  | _, .bool b => mkAppN (mkConst ``Simple.bool) #[c, Γe, toExpr b]
  | p, .local i => mkAppN (mkConst ``Simple.local) #[c, Γe, toExpr p, Idx.quote Γe i]
  | p, .env k _ => mkAppN (mkConst ``Simple.env) #[c, Γe, toExpr p, toExpr k, rflPrim p]

mutual

def SPath.quote : {T : Ty} → SPath C Γ T → Lean.Expr
  | _, @SPath.alias _ _ R i => mkAppN (mkConst ``SPath.alias) #[c, Γe, toExpr R, Idx.quote Γe i]
  | T, .loc l => mkAppN (mkConst ``SPath.loc) #[c, Γe, toExpr T, Loc.quote l]

def Loc.quote : {T : Ty} → Loc C Γ T → Lean.Expr
  | T, .root r _ => mkAppN (mkConst ``Loc.root) #[c, Γe, toExpr T, toExpr r, rflSome T]
  | T, @Loc.field _ _ s _ b f _ =>
    mkAppN (mkConst ``Loc.field) #[c, Γe, toExpr s, toExpr T, SPath.quote b, toExpr f, rflSome T]
  | V, @Loc.index _ _ R k _ it b i =>
    mkAppN (mkConst ``Loc.index) #[c, Γe, toExpr R, toExpr k, toExpr V, IndexTy.quote it,
      SPath.quote b, Val.quote i]

def MPath.quote : {T : Ty} → MPath C Γ T → Lean.Expr
  | _, @MPath.var _ _ R i _ =>
    mkAppN (mkConst ``MPath.var) #[c, Γe, toExpr R, Idx.quote Γe i, rflTrue]
  | T, .loc l => mkAppN (mkConst ``MPath.loc) #[c, Γe, toExpr T, MLoc.quote l]

def MLoc.quote : {T : Ty} → MLoc C Γ T → Lean.Expr
  | T, @MLoc.field _ _ s _ b f _ =>
    mkAppN (mkConst ``MLoc.field) #[c, Γe, toExpr s, toExpr T, MPath.quote b, toExpr f, rflSome T]
  | E', @MLoc.index _ _ R _ a b i =>
    mkAppN (mkConst ``MLoc.index) #[c, Γe, toExpr R, toExpr E', ArrTy.quote a, MPath.quote b,
      Val.quote i]

def Val.quote : {p : PrimTy} → Val C Γ p → Lean.Expr
  | p, .simple s => mkAppN (mkConst ``Val.simple) #[c, Γe, toExpr p, Simple.quote c Γe s]
  | p, .read l => mkAppN (mkConst ``Val.read) #[c, Γe, toExpr p, Loc.quote l]
  | _, @Val.binop _ _ p q op _ _ a b =>
    mkAppN (mkConst ``Val.binop) #[c, Γe, toExpr p, toExpr q, toExpr op, rflTrue, rflPrim q,
      Val.quote a, Val.quote b]
  | _, @Val.unop _ _ p q op _ _ a =>
    mkAppN (mkConst ``Val.unop) #[c, Γe, toExpr p, toExpr q, toExpr op, rflTrue, rflPrim q,
      Val.quote a]
  | p, .ternary cv a b =>
    mkAppN (mkConst ``Val.ternary) #[c, Γe, toExpr p, Val.quote cv, Val.quote a, Val.quote b]
  | p, .readMem l => mkAppN (mkConst ``Val.readMem) #[c, Γe, toExpr p, MLoc.quote l]
  | p, @Val.len _ _ _ E' b _ =>
    mkAppN (mkConst ``Val.len) #[c, Γe, toExpr p, toExpr E', SPath.quote b, rflPrim p]
  | p, @Val.mlen _ _ _ E' b _ =>
    mkAppN (mkConst ``Val.mlen) #[c, Γe, toExpr p, toExpr E', MPath.quote b, rflPrim p]
  | _, .modular op a b k =>
    mkAppN (mkConst ``Val.modular) #[c, Γe, toExpr op, Val.quote a, Val.quote b, Val.quote k]
  | p, @Val.hash _ _ _ R k b _ =>
    mkAppN (mkConst ``Val.hash) #[c, Γe, toExpr p, toExpr R, toExpr k, MPath.quote b, rflPrim p]

end

/-- `Option α`'s term, at `α` = `ty`. -/
private def optQ {α : Type} (ty : Lean.Expr) (q : α → Lean.Expr) (o : Option α) : Lean.Expr := optE ty (o.map q)

/-- A shape witness: `uint[2] -> uint[]` or `uint[2] -> uint[4]`. -/
def FixedCopy.quote {E : Ty} {n : Nat} {R : RefTy} : FixedCopy E n R → Lean.Expr
  | .dynamic _ => mkAppN (mkConst ``FixedCopy.dynamicChecked) #[toExpr E, toExpr n, rflTrue]
  | .fixed m _ => mkAppN (mkConst ``FixedCopy.fixedChecked) #[toExpr E, toExpr n, toExpr m, rflTrue]

def Src.quote : {T : Ty} → Src C Γ T → Lean.Expr
  | _, @Src.val _ _ p v => mkAppN (mkConst ``Src.val) #[c, Γe, toExpr p, Val.quote c Γe v]
  | _, @Src.copy _ _ R p _ =>
    mkAppN (mkConst ``Src.copy) #[c, Γe, toExpr R, SPath.quote c Γe p, rflTrue]
  | _, @Src.fixedCopy _ _ E n R p shape _ =>
    mkAppN (mkConst ``Src.fixedCopy) #[c, Γe, toExpr E, toExpr n, toExpr R,
      SPath.quote c Γe p, FixedCopy.quote shape, rflTrue]
  | _, @Src.copyMem _ _ R p =>
    mkAppN (mkConst ``Src.copyMem) #[c, Γe, toExpr R, MPath.quote c Γe p]
  | _, @Src.fixedCopyMem _ _ E n R p shape =>
    mkAppN (mkConst ``Src.fixedCopyMem) #[c, Γe, toExpr E, toExpr n, toExpr R,
      MPath.quote c Γe p, FixedCopy.quote shape]

def ARhs.quote {R : RefTy} : ARhs C Γ R → Lean.Expr
  | .path p => mkAppN (mkConst ``ARhs.path) #[c, Γe, toExpr R, SPath.quote c Γe p]
  | .push b _ => mkAppN (mkConst ``ARhs.push) #[c, Γe, toExpr R, SPath.quote c Γe b, rflTrue]

def MRhs.quote {R : RefTy} : MRhs C Γ R → Lean.Expr
  | .alias p => mkAppN (mkConst ``MRhs.alias) #[c, Γe, toExpr R, MPath.quote c Γe p]
  | .copy p _ => mkAppN (mkConst ``MRhs.copy) #[c, Γe, toExpr R, SPath.quote c Γe p, rflTrue]
  | .newArr n _ =>
    mkAppN (mkConst ``MRhs.newArr) #[c, Γe, toExpr R, Simple.quote c Γe n, rflTrue]

def NewLhs.quote : {R : RefTy} → NewLhs C Γ R → Lean.Expr
  | R, .store l => mkAppN (mkConst ``NewLhs.store) #[c, Γe, toExpr R, Loc.quote c Γe l]
  | R, .mem l => mkAppN (mkConst ``NewLhs.mem) #[c, Γe, toExpr R, MLoc.quote c Γe l]

def MSrc.quote : {T : Ty} → MSrc C Γ T → Lean.Expr
  | _, @MSrc.val _ _ p v => mkAppN (mkConst ``MSrc.val) #[c, Γe, toExpr p, Val.quote c Γe v]
  | _, @MSrc.ref _ _ R p => mkAppN (mkConst ``MSrc.ref) #[c, Γe, toExpr R, MPath.quote c Γe p]

def OpLoc.quote : {p : PrimTy} → OpLoc C Γ p → Lean.Expr
  | p, .local i => mkAppN (mkConst ``OpLoc.local) #[c, Γe, toExpr p, Idx.quote Γe i]
  | p, .root r _ => mkAppN (mkConst ``OpLoc.root) #[c, Γe, toExpr p, toExpr r, rflSome (.prim p)]
  | p, @OpLoc.field _ _ s _ b f _ =>
    mkAppN (mkConst ``OpLoc.field) #[c, Γe, toExpr s, toExpr p, SPath.quote c Γe b, toExpr f,
      rflSome (.prim p)]
  | p, @OpLoc.index _ _ R k _ it b i =>
    mkAppN (mkConst ``OpLoc.index) #[c, Γe, toExpr R, toExpr k, toExpr p, IndexTy.quote it,
      SPath.quote c Γe b, Simple.quote c Γe i]
  | p, @OpLoc.mfield _ _ s _ b f _ =>
    mkAppN (mkConst ``OpLoc.mfield) #[c, Γe, toExpr s, toExpr p, MPath.quote c Γe b, toExpr f,
      rflSome (.prim p)]
  | p, @OpLoc.mindex _ _ R _ a b i =>
    mkAppN (mkConst ``OpLoc.mindex) #[c, Γe, toExpr R, toExpr p, ArrTy.quote a,
      MPath.quote c Γe b, Simple.quote c Γe i]

/-- An external call, each argument a `Sigma.mk` of its type and value. -/
def ExtCall.quote (call : ExtCall C Γ) : Lean.Expr :=
  let argTy := mkAppN (mkConst ``ExtArg) #[c, Γe]
  let args := call.args.foldr (fun a acc => mkAppN (mkConst ``List.cons [0]) #[argTy,
      mkAppN (mkConst ``Sigma.mk [0, 0]) #[mkConst ``PrimTy, mkAppN (mkConst ``Simple) #[c, Γe],
        toExpr a.1, Simple.quote c Γe a.2], acc])
    (mkAppN (mkConst ``List.nil [0]) #[argTy])
  mkAppN (mkConst ``ExtCall.mk) #[c, Γe, Simple.quote c Γe call.addr, toExpr call.fn, args,
    toExpr call.mode, toExpr call.invocation]

/-- A quantified invariant clause, its body under the bound local's
context. -/
def LoopQ.quote : {Δ : Ctx} → Lean.Expr → LoopQ C Δ → Lean.Expr
  | _, Δe, .val a => mkAppN (mkConst ``LoopQ.val) #[c, Δe, Val.quote c Δe a]
  | _, Δe, .imp a d => mkAppN (mkConst ``LoopQ.imp) #[c, Δe, Val.quote c Δe a, Val.quote c Δe d]
  | _, Δe, .all x p b =>
    mkAppN (mkConst ``LoopQ.all) #[c, Δe, toExpr x, toExpr p, LoopQ.quote (consE (.val p) Δe) b]

/-- Ranking expressions quoted with their length index. -/
def LoopMetrics.quote : {n : Nat} → LoopMetrics C Γ n → Lean.Expr
  | _, .nil => mkAppN (mkConst ``LoopMetrics.nil) #[c, Γe]
  | _, @LoopMetrics.cons _ _ n head tail =>
    mkAppN (mkConst ``LoopMetrics.cons) #[c, Γe, toExpr n,
      Val.quote c Γe head, LoopMetrics.quote tail]

def LoopAnn.quote : LoopAnn C Γ → Lean.Expr
  | .unwind k => mkAppN (mkConst ``LoopAnn.unwind) #[c, Γe, toExpr k]
  | .auto => mkAppN (mkConst ``LoopAnn.auto) #[c, Γe]
  | .inv I dec brk qs =>
    let qTy := mkAppN (mkConst ``LoopQ) #[c, Γe]
    mkAppN (mkConst ``LoopAnn.inv) #[c, Γe, Val.quote c Γe I,
      optQ (mkAppN (mkConst ``Val) #[c, Γe, toExpr PrimTy.uint]) (Val.quote c Γe) dec, toExpr brk,
      qs.foldr (fun q acc => mkAppN (mkConst ``List.cons [0]) #[qTy, LoopQ.quote c Γe q, acc])
        (mkAppN (mkConst ``List.nil [0]) #[qTy])]
  | @LoopAnn.invLex _ _ n I metrics brk qs =>
    let qTy := mkAppN (mkConst ``LoopQ) #[c, Γe]
    mkAppN (mkConst ``LoopAnn.invLex) #[c, Γe, toExpr n, Val.quote c Γe I,
      LoopMetrics.quote c Γe metrics, toExpr brk,
      qs.foldr (fun q acc => mkAppN (mkConst ``List.cons [0]) #[qTy, LoopQ.quote c Γe q, acc])
        (mkAppN (mkConst ``List.nil [0]) #[qTy])]

/-- A call's arguments, and the term of the parameters' context they bind. -/
def Args.quote : {ps : Ctx} → Args C Γ ps → Lean.Expr × Lean.Expr
  | _, .nil => (mkAppN (mkConst ``Args.nil) #[c, Γe], ctxE [])
  | _, @Args.snoc _ _ ps as p x e =>
    let (ase, pse) := Args.quote as
    (mkAppN (mkConst ``Args.snoc) #[c, Γe, pse, ase, toExpr p, toExpr x, Val.quote c Γe e],
      consE (.val p) pse)
  | _, @Args.snocStorage _ _ ps as R x e =>
    let (ase, pse) := Args.quote as
    (mkAppN (mkConst ``Args.snocStorage) #[c, Γe, pse, ase, toExpr R, toExpr x,
      SPath.quote c Γe e], consE (.alias R) pse)
  | _, @Args.snocMemory _ _ ps as R x e =>
    let (ase, pse) := Args.quote as
    (mkAppN (mkConst ``Args.snocMemory) #[c, Γe, pse, ase, toExpr R, toExpr x,
      MPath.quote c Γe e], consE (.mem R) pse)

/-- What a call leaves its caller. -/
def CallRet.quote : {rs Γ' : Ctx} → CallRet Γ rs Γ' → Lean.Expr
  | _, _, .none => mkAppN (mkConst ``CallRet.none) #[Γe]
  | _, _, .val p r res =>
    mkAppN (mkConst ``CallRet.val) #[Γe, toExpr p, toExpr r,
      optQ (mkAppN (mkConst ``Idx) #[Γe, toExpr (LTy.val p)]) (Idx.quote Γe) res]
  | _, _, @CallRet.rets _ rs bs => mkAppN (mkConst ``CallRet.rets) #[Γe, ctxE rs, RetBinders.quote bs]
  | _, _, .mem R r _ _ => mkAppN (mkConst ``CallRet.mem) #[Γe, toExpr R, toExpr r, rflTrue, rflTrue]
  | _, _, .storage R r => mkAppN (mkConst ``CallRet.storage) #[Γe, toExpr R, toExpr r]

def ReceiverOp.quote {E : Ty} : ReceiverOp C Γ E → Lean.Expr
  | .push v _ => mkAppN (mkConst ``ReceiverOp.push) #[c, Γe, toExpr E,
      optE (mkAppN (mkConst ``Src) #[c, Γe, toExpr E]) (v.map (Src.quote c Γe)), rflTrue]
  | .pop => mkAppN (mkConst ``ReceiverOp.pop) #[c, Γe, toExpr E]

def RevPart.quote : RevPart C Γ → Lean.Expr
  | .bytes bs => mkAppN (mkConst ``RevPart.bytes) #[c, Γe, toExpr bs]
  | .sel sig => mkAppN (mkConst ``RevPart.sel) #[c, Γe, toExpr sig]
  | @RevPart.word _ _ p v => mkAppN (mkConst ``RevPart.word) #[c, Γe, toExpr p, Val.quote c Γe v]
  | .mem kind src => mkAppN (mkConst ``RevPart.mem) #[c, Γe,
      (match kind with | .raw => mkConst ``CatchKind.raw | .reason => mkConst ``CatchKind.reason),
      Idx.quote Γe src]

def CatchKind.quote : CatchKind → Lean.Expr
  | .reason => mkConst ``CatchKind.reason
  | .raw => mkConst ``CatchKind.raw

end Parts

/-! ## Calls' bodies, quoted once

A callee's body is one object at every call of it (`CallMemo`,
`Syntax/Elab/Values.lean`), and is quoted once (`Prog.quoteBody`,
`Calculus/Quote.lean`'s `qStmtH`): a quoted call body is kept by the body
object and the terms of its contexts.  The logical reading quotes it again
(`QMemo.find` is `none`), which gives the same `Expr`. -/

/-- The calls' bodies quoted so far, by the body's address: the body (kept,
so that its address is not reused), the recursive frames' names and the
term of its contexts, and its `Expr`. -/
structure QMemo where
  bodies : Std.HashMap USize (Array (NonScalar × List Name × Lean.Expr × Lean.Expr)) := {}

/-- `find`, compiled. -/
unsafe def QMemo.findImpl {m : Type → Type} [Monad m] [MonadStateOf QMemo m] {α : Type}
    (body : α) (hs : List Name) (k : Lean.Expr) : m (Option Lean.Expr) := do
  let some es := (← getThe QMemo).bodies[ptrAddrUnsafe body]? | pure none
  pure <| es.findSome? fun (b, hs', k', e) =>
    if ptrAddrUnsafe b == ptrAddrUnsafe body && hs' == hs && k' == k then some e else none

/-- **A body quoted before**, under the frames `hs` and the contexts' term
`k`: its `Expr`, read back where the compiled code runs; logically `none`,
quote it again. -/
@[implemented_by QMemo.findImpl]
def QMemo.find {m : Type → Type} [Monad m] [MonadStateOf QMemo m] {α : Type}
    (_body : α) (_hs : List Name) (_k : Lean.Expr) : m (Option Lean.Expr) :=
  pure none

/-- `add`, compiled. -/
unsafe def QMemo.addImpl {m : Type → Type} [Monad m] [MonadStateOf QMemo m] {α : Type}
    (body : α) (hs : List Name) (k e : Lean.Expr) : m Unit :=
  let entry : NonScalar × List Name × Lean.Expr × Lean.Expr := (unsafeCast body, hs, k, e)
  modifyThe QMemo fun q =>
    { q with bodies := q.bodies.alter (ptrAddrUnsafe body) (fun es => some ((es.getD #[]).push entry)) }

/-- Record a body's `Expr` (`find`); logically nothing. -/
@[implemented_by QMemo.addImpl]
def QMemo.add {m : Type → Type} [Monad m] [MonadStateOf QMemo m] {α : Type}
    (_body : α) (_hs : List Name) (_k _e : Lean.Expr) : m Unit :=
  pure ()

/-- The quoter of programs: the bodies quoted so far. -/
abbrev QuoteM := StateM QMemo

mutual

/-- A statement read in `Γ` (its term `Γe`) leaving `Γ'` (its term `Γ'e`). -/
partial def Stmt.quote (hs : List Name) : {Γ Γ' : Ctx} → Lean.Expr → Lean.Expr → Stmt C Γ Γ' →
    QuoteM Lean.Expr
  | _, _, Γe, _, @Stmt.assign _ _ T l r => do
    pure <| mkAppN (mkConst ``Stmt.assign) #[c, Γe, toExpr T, Loc.quote c Γe l, Src.quote c Γe r]
  | _, _, Γe, _, @Stmt.rebind _ _ R i r => do
    pure <| mkAppN (mkConst ``Stmt.rebind) #[c, Γe, toExpr R, Idx.quote Γe i, ARhs.quote c Γe r]
  | _, _, Γe, _, @Stmt.assignLocal _ _ p i r => do
    pure <| mkAppN (mkConst ``Stmt.assignLocal) #[c, Γe, toExpr p, Idx.quote Γe i, Val.quote c Γe r]
  | _, _, Γe, _, .declLocal p x init => do
    pure <| mkAppN (mkConst ``Stmt.declLocal) #[c, Γe, toExpr p, toExpr x,
      optE (mkAppN (mkConst ``Val) #[c, Γe, toExpr p]) (init.map (Val.quote c Γe))]
  | _, _, Γe, _, .declStorage R x init => do
    pure <| mkAppN (mkConst ``Stmt.declStorage) #[c, Γe, toExpr R, toExpr x,
      optE (mkAppN (mkConst ``ARhs) #[c, Γe, toExpr R]) (init.map (ARhs.quote c Γe))]
  | _, _, Γe, _, @Stmt.opAssign _ _ p op _ _ l r => do
    pure <| mkAppN (mkConst ``Stmt.opAssign) #[c, Γe, toExpr p, toExpr op, rflTrue, rflTrue,
      OpLoc.quote c Γe l, Val.quote c Γe r]
  | _, _, Γe, _, @Stmt.incDec _ _ p op _ l => do
    pure <| mkAppN (mkConst ``Stmt.incDec) #[c, Γe, toExpr p, toExpr op, rflTrue, OpLoc.quote c Γe l]
  | _, _, Γe, _, @Stmt.pushOpAssign _ _ p op _ _ b r => do
    pure <| mkAppN (mkConst ``Stmt.pushOpAssign) #[c, Γe, toExpr p, toExpr op, rflTrue, rflTrue,
      SPath.quote c Γe b, Val.quote c Γe r]
  | _, _, Γe, _, @Stmt.pushIncDec _ _ p op _ b => do
    pure <| mkAppN (mkConst ``Stmt.pushIncDec) #[c, Γe, toExpr p, toExpr op, rflTrue,
      SPath.quote c Γe b]
  | _, _, Γe, _, @Stmt.assignIncDec _ _ p i op _ l _ => do
    pure <| mkAppN (mkConst ``Stmt.assignIncDec) #[c, Γe, toExpr p, Idx.quote Γe i, toExpr op, rflTrue,
      OpLoc.quote c Γe l, rflTrue]
  | _, _, Γe, _, @Stmt.assignLocalPush _ _ p i b => do
    pure <| mkAppN (mkConst ``Stmt.assignLocalPush) #[c, Γe, toExpr p, Idx.quote Γe i,
      SPath.quote c Γe b]
  | _, _, Γe, _, @Stmt.push _ _ E' b v _ => do
    pure <| mkAppN (mkConst ``Stmt.push) #[c, Γe, toExpr E', SPath.quote c Γe b,
      optE (mkAppN (mkConst ``Src) #[c, Γe, toExpr E']) (v.map (Src.quote c Γe)), rflTrue]
  | _, _, Γe, _, @Stmt.pop _ _ E' b => pure <| mkAppN (mkConst ``Stmt.pop) #[c, Γe, toExpr E', SPath.quote c Γe b]
  | _, _, Γe, _, @Stmt.callReceiver _ _ ps Γf E' f args r body op => do
    let (ase, pse) := Args.quote c Γe args
    let Γfe := ctxOnto pse [.alias (.array E')]
    pure <| mkAppN (mkConst ``Stmt.callReceiver) #[c, Γe, pse,
      ctxFrom ([.alias (.array E')] ++ ps) Γfe Γf, toExpr E', toExpr f,
      ase, toExpr r, (← Prog.quote hs Γfe (ctxFrom ([.alias (.array E')] ++ ps) Γfe Γf) body),
      ReceiverOp.quote c Γe op]
  | Γ, _, Γe, _, @Stmt.callReceiverPush _ _ ps Γf Γv E' f args r body code value => do
    let (ase, pse) := Args.quote c Γe args
    let Γfe := ctxOnto pse [.alias (.array E')]
    let Γve := ctxFrom Γ Γe Γv
    pure <| mkAppN (mkConst ``Stmt.callReceiverPush) #[c, Γe, pse,
      ctxFrom ([.alias (.array E')] ++ ps) Γfe Γf, Γve, toExpr E', toExpr f,
      ase, toExpr r, (← Prog.quote hs Γfe (ctxFrom ([.alias (.array E')] ++ ps) Γfe Γf) body),
      (← Prog.quote hs Γe Γve code), Src.quote c Γve value]
  | _, _, Γe, _, .transfer r a => do
    pure <| mkAppN (mkConst ``Stmt.transfer) #[c, Γe, Val.quote c Γe r, Val.quote c Γe a]
  | _, _, Γe, _, .send pv r a g => do
    pure <| mkAppN (mkConst ``Stmt.send) #[c, Γe, Idx.quote Γe pv, Val.quote c Γe r, Val.quote c Γe a,
      toExpr g]
  | _, _, Γe, _, .declMem R x init _ _ => do
    pure <| mkAppN (mkConst ``Stmt.declMem) #[c, Γe, toExpr R, toExpr x,
      optE (mkAppN (mkConst ``MRhs) #[c, Γe, toExpr R]) (init.map (MRhs.quote c Γe)),
      rflTrue, rflTrue]
  | _, _, Γe, _, @Stmt.rebindMem _ _ R i r => do
    pure <| mkAppN (mkConst ``Stmt.rebindMem) #[c, Γe, toExpr R, Idx.quote Γe i, MRhs.quote c Γe r]
  | _, _, Γe, _, @Stmt.assignFromMem _ _ R l p => do
    pure <| mkAppN (mkConst ``Stmt.assignFromMem) #[c, Γe, toExpr R, Loc.quote c Γe l, MPath.quote c Γe p]
  | _, _, Γe, _, @Stmt.assignMem _ _ T l r => do
    pure <| mkAppN (mkConst ``Stmt.assignMem) #[c, Γe, toExpr T, MLoc.quote c Γe l, MSrc.quote c Γe r]
  | _, _, Γe, _, @Stmt.delete _ _ T l => pure <| mkAppN (mkConst ``Stmt.delete) #[c, Γe, toExpr T, Loc.quote c Γe l]
  | _, _, Γe, _, @Stmt.deleteMem _ _ T p _ => do
    pure <| mkAppN (mkConst ``Stmt.deleteMem) #[c, Γe, toExpr T, MPath.quote c Γe p, rflTrue]
  | _, _, Γe, _, @Stmt.assignNew _ _ R l n _ => do
    pure <| mkAppN (mkConst ``Stmt.assignNew) #[c, Γe, toExpr R, NewLhs.quote c Γe l,
      Simple.quote c Γe n, rflTrue]
  | Γ, _, Γe, _, @Stmt.ite _ _ Γ₁ Γ₂ cv thn els => do
    let Γ₁e := ctxFrom Γ Γe Γ₁
    let Γ₂e := ctxFrom Γ Γe Γ₂
    pure <| mkAppN (mkConst ``Stmt.ite) #[c, Γe, Γ₁e, Γ₂e, Val.quote c Γe cv,
      (← Prog.quote hs Γe Γ₁e thn), (← Prog.quote hs Γe Γ₂e els)]
  | _, _, Γe, _, .require cv => pure <| mkAppN (mkConst ``Stmt.require) #[c, Γe, Val.quote c Γe cv]
  | _, _, Γe, _, .assert cv => pure <| mkAppN (mkConst ``Stmt.assert) #[c, Γe, Val.quote c Γe cv]
  | _, _, Γe, _, .revert => pure <| mkAppN (mkConst ``Stmt.revert) #[c, Γe]
  | _, _, Γe, _, .assumeFalse => pure <| mkAppN (mkConst ``Stmt.assumeFalse) #[c, Γe]
  | _, _, Γe, _, .revertData d => do
    pure <| mkAppN (mkConst ``Stmt.revertData) #[c, Γe,
      let ty := mkAppN (mkConst ``RevPart) #[c, Γe]
      (d.map (RevPart.quote c Γe)).foldr (fun x acc => mkAppN (mkConst ``List.cons [0]) #[ty, x, acc])
        (mkAppN (mkConst ``List.nil [0]) #[ty])]
  | Γ, _, Γe, _, @Stmt.catchData _ _ ρ ps Γf Γ₁ call rets sargs sbody self kind x body => do
    let (ase, pse) := Args.quote c Γe sargs
    let fre := ctxOnto pse ρ
    let Γfe := ctxFrom (ρ ++ ps) fre Γf
    let bΓe := ctxOnto Γe [.mem bytesR]
    let Γ₁e := ctxFrom (.mem bytesR :: Γ) bΓe Γ₁
    pure <| mkAppN (mkConst ``Stmt.catchData) #[c, Γe, ctxE ρ, pse, Γfe, Γ₁e,
      ExtCall.quote c Γe call, Binders.quote rets, ase, (← Prog.quote hs fre Γfe sbody), toExpr self,
      CatchKind.quote kind, toExpr x, (← Prog.quote hs bΓe Γ₁e body)]
  | _, _, Γe, Γ'e, @Stmt.call _ _ _ ps rs Γf f args ret body => do
    let (ase, pse) := Args.quote c Γe args
    let fre := ctxOnto pse rs
    let Γfe := ctxFrom (rs ++ ps) fre Γf
    pure <| mkAppN (mkConst ``Stmt.call) #[c, Γe, Γ'e, pse, ctxE rs, Γfe, toExpr f, ase,
      CallRet.quote Γe ret, ← Prog.quoteBody hs fre Γfe body]
  | _, _, Γe, Γ'e, @Stmt.callRec _ _ _ ps rs f d args ret body => do
    let (ase, pse) := Args.quote c Γe args
    let fre := ctxOnto pse rs
    let head := #[c, Γe, Γ'e, pse, ctxE rs, toExpr f]
    -- a call of a function whose unrolling is being quoted: its frame below
    if let some j := hs.idxOf? f then
      return mkAppN (mkConst ``Stmt.callRec)
        (head ++ #[.bvar (3 * j + 1), ase, CallRet.quote Γe ret, .bvar (3 * j)])
    -- a recursive call: `fun _ => recUnroll Prog.recBase (fun n bt => body) d`,
    -- its body's own recursive calls the frame below, `bt`, `n` frames left
    let progTy := mkAppN (mkConst ``Prog) #[c, fre, fre]
    let thunkTy := Lean.mkForall `u .default (mkConst ``Unit) progTy
    let inner ← Prog.quote (f :: hs) fre fre (body ())
    let stepE := Lean.mkLambda `n .default (mkConst ``Nat)
      (Lean.mkLambda `bt .default thunkTy inner)
    let unroll := mkAppN (mkConst ``recUnroll) #[progTy,
      mkAppN (mkConst ``Prog.recBase) #[c, fre], stepE, Lean.mkRawNatLit d]
    pure <| mkAppN (mkConst ``Stmt.callRec) (head ++ #[Lean.mkRawNatLit d, ase, CallRet.quote Γe ret,
      Lean.mkLambda `u .default (mkConst ``Unit) unroll])
  | Γ, _, Γe, _, @Stmt.tryCall _ _ ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf call rets ok err code pnc other
      sargs sbody self => do
    let oke := ctxOnto Γe ρ
    let pne := ctxOnto Γe κ
    let Γ₁e := ctxFrom (ρ ++ Γ) oke Γ₁
    let Γ₂e := ctxFrom Γ Γe Γ₂
    let Γ₃e := ctxFrom (κ ++ Γ) pne Γ₃
    let Γ₄e := ctxFrom Γ Γe Γ₄
    let (ase, pse) := Args.quote c Γe sargs
    let fre := ctxOnto pse ρ
    let Γfe := ctxFrom (ρ ++ ps) fre Γf
    pure <| mkAppN (mkConst ``Stmt.tryCall) #[c, Γe, ctxE ρ, ctxE κ, Γ₁e, Γ₂e, Γ₃e, Γ₄e, pse, Γfe,
      ExtCall.quote c Γe call, Binders.quote rets, (← Prog.quote hs oke Γ₁e ok), (← Prog.quote hs Γe Γ₂e err),
      CodeBinder.quote code, (← Prog.quote hs pne Γ₃e pnc), (← Prog.quote hs Γe Γ₄e other), ase,
      (← Prog.quote hs fre Γfe sbody), toExpr self]
  | Γ, _, Γe, _, @Stmt.loop _ _ Γ₁ a cv body => do
    let Γ₁e := ctxFrom Γ Γe Γ₁
    pure <| mkAppN (mkConst ``Stmt.loop) #[c, Γe, Γ₁e, LoopAnn.quote c Γe a, Val.quote c Γe cv,
      (← Prog.quote hs Γe Γ₁e body)]
  | Γ, _, Γe, _, @Stmt.block _ _ Γ₁ body => do
    let Γ₁e := ctxFrom Γ Γe Γ₁
    pure <| mkAppN (mkConst ``Stmt.block) #[c, Γe, Γ₁e, (← Prog.quote hs Γe Γ₁e body)]

/-- A block read in `Γ` (its term `Γe`) leaving `Γ'` (its term `Γ'e`). -/
partial def Prog.quote (hs : List Name) : {Γ Γ' : Ctx} → Lean.Expr → Lean.Expr → Prog C Γ Γ' →
    QuoteM Lean.Expr
  | _, _, Γe, _, .nil => pure <| mkAppN (mkConst ``Prog.nil) #[c, Γe]
  | Γ, _, Γe, Γ₂e, @Prog.cons _ _ Γ₁ _ s P => do
    let Γ₁e := ctxFrom Γ Γe Γ₁
    pure <| mkAppN (mkConst ``Prog.cons) #[c, Γe, Γ₁e, Γ₂e, (← Stmt.quote hs Γe Γ₁e s), (← Prog.quote hs Γ₁e Γ₂e P)]

/-- A call's body, quoted once (`QMemo`). -/
partial def Prog.quoteBody (hs : List Name) {Γ Γ' : Ctx} (Γe Γ'e : Lean.Expr) (P : Prog C Γ Γ') :
    QuoteM Lean.Expr := do
  let k := Lean.mkApp2 c Γe Γ'e
  match ← QMemo.find P hs k with
  | some e => pure e
  | none =>
    let e ← Prog.quote hs Γe Γ'e P
    QMemo.add P hs k e
    pure e

end

/-- A block of `C` (the constant `c`) from `Γ`, quoted and hash-consed, with
the terms of its contexts: the value, `Γ` and `Γ'`. -/
def Prog.quoteShared {Γ Γ' : Ctx} (P : Prog C Γ Γ') : Lean.Expr × Lean.Expr × Lean.Expr :=
  let Γe := ctxE Γ
  let Γ'e := ctxFrom Γ Γe Γ'
  Lean.ShareCommon.shareCommon ((Prog.quote c [] Γe Γ'e P).run' {}, Γe, Γ'e)

/-- The type `Prog C Γ Γ'` of a quoted block, from the terms of its contexts. -/
def Prog.quoteType (Γe Γ'e : Lean.Expr) : Lean.Expr := mkAppN (mkConst ``Prog) #[c, Γe, Γ'e]

open Lean in
/-- Declare `n : Prog C Γ Γ'`, the block `P` of the contract the constant
`cn` names, quoted (`quoteShared`) and checked by the kernel: `none`, or why
the kernel rejects it. -/
def Prog.define (n cn : Lean.Name) {Γ Γ' : Ctx} (P : Prog C Γ Γ') : CoreM (Option String) := do
  let c := mkConst cn
  let (v, Γe, Γ'e) := Prog.quoteShared c P
  let decl := Declaration.defnDecl {
    name := n, levelParams := [], type := Prog.quoteType c Γe Γ'e, value := v,
    hints := .abbrev, safety := .safe }
  tryCatchRuntimeEx (do addDecl decl; pure none)
    fun ex => do pure (some s!"the kernel rejects the scoped program: {← ex.toMessageData.toString}")

/-! ## Certified quotation cache, version 2

The fixed quotation function determines the meaning of every key. Future
consumers must supply an immutable typed body identity and all quotation inputs;
a bare identifier with no fixed interpretation is not such a key. This cache
makes no claim about the compiled dependencies of a supplied quotation function
or equivalence to the frozen partial quoters. -/

namespace QMemoV2

variable {Key : Type} [BEq Key] [Hashable Key] [LawfulBEq Key]

/-- A cache entry contains the exact quotation for its key. The certificate is
erased at runtime; a hit reads the stored expression without quoting again. -/
abbrev Result (quote : Key → Lean.Expr) (key : Key) :=
  { expr : Lean.Expr // expr = quote key }

/-- One fixed interpretation of keys throughout a cache's lifetime. -/
abbrev Cache (quote : Key → Lean.Expr) := Std.DHashMap Key (Result quote)

/-- Read a certified quotation, using the same safe implementation in both readings. -/
def find {quote : Key → Lean.Expr} (key : Key) (memo : Cache quote) :
    Option (Result quote key) := memo.get? key

/-- Store the certified result. Replacing an existing entry cannot change its
expression: both certificates identify the same quotation. -/
def add {quote : Key → Lean.Expr} (key : Key) (result : Result quote key)
    (memo : Cache quote) : Cache quote := memo.insert key result

/-- A stored result is retrieved under exactly its own key. -/
theorem find_add {quote : Key → Lean.Expr} (key : Key) (result : Result quote key)
    (memo : Cache quote) : find key (add key result memo) = some result := by
  exact Std.DHashMap.get?_insert_self

/-- Cache a quotation once, preserving the entire cache on a hit. -/
def quoteWith (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    Lean.Expr × Cache quote :=
  match find key memo with
  | some result => (result.val, memo)
  | none =>
    let expr := quote key
    (expr, add key ⟨expr, rfl⟩ memo)

/-- Every certified cache is transparent to the returned quotation. -/
theorem quoteWith_value (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    (quoteWith quote key memo).1 = quote key := by
  unfold quoteWith
  cases find key memo with
  | none => rfl
  | some result => exact result.property

/-- A hit preserves the exact stored expression and complete cache. -/
theorem quoteWith_hit (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote)
    (result : Result quote key) (h : find key memo = some result) :
    quoteWith quote key memo = (result.val, memo) := by
  simp only [quoteWith, h]

/-- A miss computes once and inserts exactly its certified result. -/
theorem quoteWith_miss (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote)
    (h : find key memo = none) :
    quoteWith quote key memo = (quote key, add key ⟨quote key, rfl⟩ memo) := by
  simp only [quoteWith, h]

/-- Quoting a just-stored body is a hit, with no further state change. -/
theorem quoteWith_add (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    quoteWith quote key (add key ⟨quote key, rfl⟩ memo) =
      (quote key, add key ⟨quote key, rfl⟩ memo) := by
  exact quoteWith_hit quote key _ _ (find_add key _ memo)

/-- Repeating a quotation preserves the first call's full result and cache. -/
theorem quoteWith_repeat (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    quoteWith quote key (quoteWith quote key memo).2 = quoteWith quote key memo := by
  cases h : find key memo with
  | some result => simp only [quoteWith_hit quote key memo result h]
  | none =>
    rw [quoteWith_miss quote key memo h]
    exact quoteWith_add quote key memo

/-- A client threading the cache through two requests gets the exact quotation
and the first request's complete final state. -/
example (quote : Key → Lean.Expr) (key : Key) (memo : Cache quote) :
    quoteWith quote key (quoteWith quote key memo).2 =
      (quote key, (quoteWith quote key memo).2) := by
  rw [quoteWith_repeat]
  exact Prod.ext (quoteWith_value quote key memo) rfl

end QMemoV2

end Solidity
