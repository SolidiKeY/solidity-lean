import Solidity.Backend.CompilerTotalWideStructuralSyntax
import Solidity.Evm.Layout

/-! Independent core operand grammar for `compilerStructuralTotalWide`.
The alias environment records source-path lifetime facts, not compiler results.
Layout bounds below are existing word-encoding boundaries, not execution-resource
bounds. Recognition and converse proofs follow only after the distinct goal. -/
namespace Solidity.Backend.CompilerTotalWide.Structural

/-- A stable path, an array-indexed path, or an unset/invalidated alias. -/
inductive AliasLife where
  | stable | indexed | unreadable
  deriving DecidableEq, Repr

/-- Source alias knowledge, innermost local first; absent entries are unreadable. -/
abbrev AliasEnv := List AliasLife

def AliasEnv.at (K : AliasEnv) {Γ : Ctx} {t : LTy} (i : Idx Γ t) : AliasLife :=
  K.getD i.toNat .unreadable

/-- Free paths cannot traverse indexed aliases; neither mode reads an unset alias. -/
inductive AliasReadable : Bool → AliasLife → Prop where
  | stable (free : Bool) : AliasReadable free .stable
  | indexed : AliasReadable false .indexed

variable {C : Contract} {Γ : Ctx}

mutual
/-- Storage paths with explicit lifetime knowledge and free-path mode. -/
inductive CorePathSyntax (K : AliasEnv) : Bool → {T : Ty} → SPath C Γ T → Prop where
  | alias {R : RefTy} {free : Bool} (i : Idx Γ (.alias R)) :
      AliasReadable free (K.at i) → CorePathSyntax K free (.alias i)
  | loc {T : Ty} {free : Bool} {l : Loc C Γ T} :
      CoreLocSyntax K free l → CorePathSyntax K free (.loc l)

/-- Field offsets and fixed lengths must have the existing word encoding. -/
inductive CoreLocSyntax (K : AliasEnv) : Bool → {T : Ty} → Loc C Γ T → Prop where
  | root {T : Ty} (free : Bool) (r : Name) (h : C.rootType r = some T) :
      CoreLocSyntax K free (.root r h)
  | field {s : Name} {T : Ty} {free : Bool} {b : SPath C Γ (.struct s)} (f : Name)
      (h : C.fieldType s f = some T) (fits : Evm.offset s f < Evm.W) :
      CorePathSyntax K free b → CoreLocSyntax K free (.field b f h)
  | map {V : Ty} {free : Bool} {b : SPath C Γ (.mapping .uint V)} {i : Val C Γ .uint} :
      CorePathSyntax K free b → CoreValSyntax K i → CoreLocSyntax K free (.index .map b i)
  | dyn {E : Ty} {b : SPath C Γ (.array E)} {i : Val C Γ .uint} :
      CorePathSyntax K false b → CoreValSyntax K i → CoreLocSyntax K false (.index (.arr .dyn) b i)
  | fixed {E : Ty} {n : Nat} {b : SPath C Γ (.ref (.fixed E n))} {i : Val C Γ .uint}
      (fits : n < Evm.W) : CorePathSyntax K false b → CoreValSyntax K i →
      CoreLocSyntax K false (.index (.arr .fixed) b i)

/-- Core values: storage reads and lengths, simple values and typed operators.
Memory, modular arithmetic and hash operands are excluded from this core grammar. -/
inductive CoreValSyntax (K : AliasEnv) : {p : PrimTy} → Val C Γ p → Prop where
  | simple {p : PrimTy} {s : Simple C Γ p} : SimpleSyntax s → CoreValSyntax K (.simple s)
  | read {p : PrimTy} {l : Loc C Γ (.prim p)} :
      CoreLocSyntax K false l → CoreValSyntax K (.read l)
  | binop {p q : PrimTy} (op : BinOp) (h : op.accepts p = true) (hq : op.ret p = q)
      {a b : Val C Γ p} : CoreValSyntax K a → CoreValSyntax K b →
      CoreValSyntax K (.binop op h hq a b)
  | unop {p q : PrimTy} (op : UnOp) (h : op.accepts p = true) (hq : op.ret p = q)
      {a : Val C Γ p} : CoreValSyntax K a → CoreValSyntax K (.unop op h hq a)
  | ternary {p : PrimTy} {c : Val C Γ .bool} {a b : Val C Γ p} :
      CoreValSyntax K c → CoreValSyntax K a → CoreValSyntax K b → CoreValSyntax K (.ternary c a b)
  | len {p : PrimTy} {E : Ty} {b : SPath C Γ (.array E)} (hp : p = .uint) :
      CorePathSyntax K false b → CoreValSyntax K (.len b hp)
end

/-- Compound-assignment targets: locals and supported storage locations. -/
inductive CoreTargetSyntax (K : AliasEnv) : {p : PrimTy} → OpLoc C Γ p → Prop where
  | local {p : PrimTy} (i : Idx Γ (.val p)) : CoreTargetSyntax K (.local i)
  | root {p : PrimTy} (r : Name) (h : C.rootType r = some (.prim p)) :
      CoreTargetSyntax K (.root r h)
  | field {s : Name} {p : PrimTy} {b : SPath C Γ (.struct s)} (f : Name)
      (h : C.fieldType s f = some (.prim p)) (fits : Evm.offset s f < Evm.W) :
      CorePathSyntax K false b → CoreTargetSyntax K (.field b f h)
  | index {R : RefTy} {k p : PrimTy} {it : IndexTy R k (.prim p)}
      {b : SPath C Γ (.ref R)} {i : Simple C Γ k} :
      CoreLocSyntax K false (.index it b (.simple i)) → CoreTargetSyntax K (.index it b i)

/-- Scalar call arguments; storage and memory parameters are outside the core grammar. -/
inductive CoreArgsSyntax (K : AliasEnv) : {ps : Ctx} → Args C Γ ps → Prop where
  | nil : CoreArgsSyntax K .nil
  | snoc {ps : Ctx} {as : Args C Γ ps} (p : PrimTy) (x : Var) {e : Val C Γ p} :
      CoreArgsSyntax K as → CoreValSyntax K e → CoreArgsSyntax K (.snoc as p x e)

/-- Binding prefers a free path; indexed classification requires its absence. -/
inductive CoreBindingSyntax (K : AliasEnv) {R : RefTy} (q : SPath C Γ (.ref R)) :
    AliasLife → Prop where
  | stable : CorePathSyntax K true q → CoreBindingSyntax K q .stable
  | indexed : CorePathSyntax K false q → (¬ CorePathSyntax K true q) →
      CoreBindingSyntax K q .indexed

/-- Core assignment sources: scalar values or word-addressable static storage copies. -/
inductive CoreSourceSyntax (K : AliasEnv) : {T : Ty} → Src C Γ T → Prop where
  | val {p : PrimTy} {v : Val C Γ p} : CoreValSyntax K v → CoreSourceSyntax K (.val v)
  | copy {R : RefTy} {q : SPath C Γ (.ref R)} (hm : (Ty.ref R).mapFree = true)
      (hs : Evm.static (.ref R) = true) (fits : ∀ o ∈ Evm.leaves (.ref R), o < Evm.W) :
      CorePathSyntax K false q → CoreSourceSyntax K (.copy q hm)

/-- An absent push initializer is supported only for primitive elements. -/
inductive CorePushSyntax (K : AliasEnv) : {T : Ty} → Option (Src C Γ T) → Prop where
  | empty (p : PrimTy) : CorePushSyntax K (T := .prim p) none
  | value {T : Ty} {v : Src C Γ T} : CoreSourceSyntax K v → CorePushSyntax K (some v)

/-- Core calls export no value or one scalar; neither changes the caller context. -/
inductive CoreReturnSyntax : {rs Δ : Ctx} → CallRet Γ rs Δ → Prop where
  | none : CoreReturnSyntax .none
  | val (p : PrimTy) (r : Var) (dst : Option (Idx Γ (.val p))) :
      CoreReturnSyntax (.val p r dst)

end Solidity.Backend.CompilerTotalWide.Structural
