import Solidity.Backend.CompilerTotalWideStructuralCoreSyntax

/-! Independent source transitions for the core family. Effects count source
constructors; no recognizer, emitted code or execution-resource premise occurs. -/
namespace Solidity.Backend.CompilerTotalWide.Structural

namespace AliasEnv

def initial (Γ : Ctx) : AliasEnv := Γ.map fun _ => .stable

def set (K : AliasEnv) {Γ : Ctx} {t : LTy} (i : Idx Γ t) (a : AliasLife) : AliasEnv :=
  List.set K i.toNat a

def restrict (Γ Δ : Ctx) (K : AliasEnv) : AliasEnv := K.drop (Δ.length - Γ.length)

def meet (K L : AliasEnv) : AliasEnv :=
  List.zipWith (fun a b => if a = b then a else .unreadable) K L

def after (K : AliasEnv) (shrinks : Bool) : AliasEnv :=
  if shrinks then K.map (fun a => if a = .indexed then .unreadable else a) else K

end AliasEnv

/-- Syntactic effects, including effects in both branches and called bodies. -/
structure CoreEffects where
  pushes : Nat
  pays : Bool
  shrinks : Bool
  deriving DecidableEq, Repr

def CoreEffects.zero : CoreEffects := ⟨0, false, false⟩

def CoreEffects.combine (a b : CoreEffects) : CoreEffects :=
  ⟨a.pushes + b.pushes, a.pays || b.pays, a.shrinks || b.shrinks⟩

variable {C : Contract}

mutual
/-- Core statements relate exact source alias knowledge and syntactic effects. -/
inductive CoreStmtSyntax : {Γ Δ : Ctx} → AliasEnv → Stmt C Γ Δ → AliasEnv → CoreEffects → Prop where
  | assign {Γ : Ctx} {K : AliasEnv} {T : Ty} {l : Loc C Γ T} {v : Src C Γ T} :
      CoreLocSyntax K false l → CoreSourceSyntax K v →
      CoreStmtSyntax K (.assign l v) K .zero
  | rebind {Γ : Ctx} {K : AliasEnv} {R : RefTy} (i : Idx Γ (.alias R))
      {q : SPath C Γ (.ref R)} {a : AliasLife} : CoreBindingSyntax K q a →
      CoreStmtSyntax K (.rebind i (.path q)) (K.set i a) .zero
  | assignLocal {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (i : Idx Γ (.val p))
      {v : Val C Γ p} : CoreValSyntax K v → CoreStmtSyntax K (.assignLocal i v) K .zero
  | declLocal {Γ : Ctx} {K : AliasEnv} (p : PrimTy) (x : Var) (v : Option (Val C Γ p)) :
      (∀ e ∈ v, CoreValSyntax K e) → CoreStmtSyntax K (.declLocal p x v) (.stable :: K) .zero
  | unset {Γ : Ctx} {K : AliasEnv} (R : RefTy) (x : Var) :
      CoreStmtSyntax K (.declStorage R x none : Stmt C Γ (.alias R :: Γ)) (.unreadable :: K) .zero
  | bound {Γ : Ctx} {K : AliasEnv} (R : RefTy) (x : Var) {q : SPath C Γ (.ref R)}
      {a : AliasLife} : CoreBindingSyntax K q a →
      CoreStmtSyntax K (.declStorage R x (some (.path q))) (a :: K) .zero
  | opAssign {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (op : BinOp)
      (hop : op.hasCompoundAssign = true) (hp : p.isNumeric = true)
      {l : OpLoc C Γ p} {v : Val C Γ p} : CoreTargetSyntax K l → CoreValSyntax K v →
      CoreStmtSyntax K (.opAssign op hop hp l v) K .zero
  | incDec {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (op : IncDec) (hp : p.isNumeric = true)
      {l : OpLoc C Γ p} : CoreTargetSyntax K l → CoreStmtSyntax K (.incDec op hp l) K .zero
  | assignIncDec {Γ : Ctx} {K : AliasEnv} {p : PrimTy} (i : Idx Γ (.val p))
      (op : IncDec) (hp : p.isNumeric = true) {l : OpLoc C Γ p} (hs : l.recvSimple = true) :
      CoreTargetSyntax K l → CoreStmtSyntax K (.assignIncDec i op hp l hs) K .zero
  | push {Γ : Ctx} {K : AliasEnv} {E : Ty} {b : SPath C Γ (.array E)}
      {v : Option (Src C Γ E)} (hd : (v.isSome || E.defaultOkS) = true) :
      CorePathSyntax K false b → CorePushSyntax K v →
      CoreStmtSyntax K (.push b v hd) K ⟨1, false, false⟩
  | pop {Γ : Ctx} {K : AliasEnv} {E : Ty} {b : SPath C Γ (.array E)} :
      CorePathSyntax K false b → CoreStmtSyntax K (.pop b) (K.after true) ⟨0, false, true⟩
  | transfer {Γ : Ctx} {K : AliasEnv} {r a : Val C Γ .uint} :
      CoreValSyntax K r → CoreValSyntax K a →
      CoreStmtSyntax K (.transfer r a) K ⟨0, true, false⟩
  | delete {Γ : Ctx} {K : AliasEnv} {T : Ty} {l : Loc C Γ T} :
      (∀ o ∈ Evm.leaves T, o < Evm.W) → CoreLocSyntax K false l →
      CoreStmtSyntax K (.delete l) (K.after true) ⟨0, false, true⟩
  | ite {Γ Γ₁ Γ₂ : Ctx} {K L M : AliasEnv} {c : Val C Γ .bool}
      {t : Prog C Γ Γ₁} {e : Prog C Γ Γ₂} {et ee : CoreEffects} :
      CoreValSyntax K c → CoreProgSyntax K t L et → CoreProgSyntax K e M ee →
      CoreStmtSyntax K (.ite c t e)
        ((AliasEnv.restrict Γ Γ₁ L).meet (AliasEnv.restrict Γ Γ₂ M)) (et.combine ee)
  | block {Γ Δ : Ctx} {K L : AliasEnv} {body : Prog C Γ Δ} {e : CoreEffects} :
      CoreProgSyntax K body L e → CoreStmtSyntax K (.block body) (AliasEnv.restrict Γ Δ L) e
  | require {Γ : Ctx} {K : AliasEnv} {c : Val C Γ .bool} :
      CoreValSyntax K c → CoreStmtSyntax K (.require c) K .zero
  | assert {Γ : Ctx} {K : AliasEnv} {c : Val C Γ .bool} :
      CoreValSyntax K c → CoreStmtSyntax K (.assert c) K .zero
  | revert {Γ : Ctx} (K : AliasEnv) : CoreStmtSyntax K (.revert : Stmt C Γ Γ) K .zero
  | call {Γ Δ ps rs Γf : Ctx} {K L : AliasEnv} (f : Name) {args : Args C Γ ps}
      {ret : CallRet Γ rs Δ} {body : Prog C (rs ++ ps) Γf} {e : CoreEffects} :
      CoreArgsSyntax K args → CoreReturnSyntax ret →
      CoreProgSyntax (AliasEnv.initial (rs ++ ps)) body L e →
      CoreStmtSyntax K (.call f args ret body) (K.after e.shrinks) e
  | loop {Γ Δ : Ctx} {K L : AliasEnv} (ann : LoopAnn C Γ) {c : Val C Γ .bool}
      {body : Prog C Γ Δ} : CoreValSyntax K c → CoreProgSyntax K body L .zero →
      AliasEnv.restrict Γ Δ L = K → CoreStmtSyntax K (.loop ann c body) K .zero

/-- Sequential composition keeps the exact intermediate knowledge and combines effects. -/
inductive CoreProgSyntax : {Γ Δ : Ctx} → AliasEnv → Prog C Γ Δ → AliasEnv → CoreEffects → Prop where
  | nil {Γ : Ctx} (K : AliasEnv) : CoreProgSyntax K (.nil : Prog C Γ Γ) K .zero
  | cons {Γ Δ Θ : Ctx} {K L M : AliasEnv} {s : Stmt C Γ Δ} {body : Prog C Δ Θ}
      {es ep : CoreEffects} : CoreStmtSyntax K s L es → CoreProgSyntax L body M ep →
      CoreProgSyntax K (.cons s body) M (es.combine ep)
end

end Solidity.Backend.CompilerTotalWide.Structural
