import Solidity.Source.WellFormed
import Solidity.Source.Resolved


namespace Solidity.Source

structure RModInv (E : Env) (Γ : RCtx) where
  modifier : Decl
  ps : List STy
  args : RConvArgs E Γ ps

structure RBody (E : Env) where
  ps : List STy
  rs : List STy
  inModifier : Bool
  locals : RCtx
  out : RCtx
  items : RItems E rs inModifier .body locals out
  mods : List (RModInv E locals) := []

structure RInit (E : Env) where
  var : Decl
  τ : STy
  hτ : var.varTy E = some τ
  e : RExpr E [] τ

structure RBaseArg (E : Env) (Γ : RCtx) where
  base : String
  ps : List STy
  args : RConvArgs E Γ ps

structure Program (E : Env) where
  body : Decl → Option (RBody E)
  consts : Decl → Option (RInit E)
  inits : String → List (RInit E)
  ctor : String → Option (RBody E)
  ctorLocals : String → RCtx
  baseArgs : (c : String) → List (RBaseArg E (ctorLocals c))
  contracts : List String

def Env.contracts (E : Env) : List String :=
  (E.decls.filter fun d => d.kind == .contract && d.scope == none).map (·.name)


def Decl.modInvs (d : Decl) : Syn (.list .modInv) :=
  match d.kind, d.top, d.node with
  | .function, _, .function _ _ _ _ ms _ _ _ _ => ms
  | .constructor, _, .constructor _ ms _ _ _ => ms
  | .fallback, _, .fallback _ _ _ ms _ _ _ => ms
  | .receive, _, .receive _ _ ms _ _ _ => ms
  | _, _, _ => .nil

def Syn.invList : Syn (.list .modInv) → List (IdPath × Syn (.opt .callArgs))
  | .nil => []
  | .cons (.modInv p a) rest => (p, a) :: rest.invList

def Syn.inheritList : Syn (.list .inherit) → List (IdPath × Syn (.opt .callArgs))
  | .nil => []
  | .cons (.inherit p a) rest => (p, a) :: rest.inheritList

def invArgs : Syn (.opt .callArgs) → Option (Syn (.list .expr))
  | .none => Option.some .nil
  | .some (.positional es) => Option.some es
  | _ => Option.none

def Env.ctorDecl (E : Env) (c : String) : Option Decl :=
  E.decls.find? fun d => d.kind == .constructor && d.scope == Option.some c

def Env.ctorFrame (E : Env) (c : String) : Option Frame :=
  (E.ctorDecl c).bind (·.frame? E)

def Env.ctorFrameLocals (E : Env) (c : String) : List (String × STy) :=
  match E.ctorFrame c with
  | Option.some f => f.locals
  | Option.none => []

def Env.ctorParams (E : Env) (c : String) : List STy :=
  match E.ctorFrame c with
  | Option.some f => f.ps
  | Option.none => []

def Env.modifierAt (E : Env) (scope : Option String) (p : IdPath) : Option (Decl × List STy) :=
  match E.lookupPath scope p with
  | [m] =>
    match m.kind, m.top, m.node with
    | .modifier, _, .modifier _ (.some ps) _ _ _ => (ps.tys E m.scope .memory).map fun τs => (m, τs)
    | .modifier, _, .modifier _ .none _ _ _ => Option.some (m, [])
    | _, _, _ => Option.none
  | _ => Option.none

def Env.contractAt (E : Env) (scope : Option String) (p : IdPath) : Option String :=
  match E.lookupPath scope p with
  | [b] => if b.kind == .contract then Option.some b.name else Option.none
  | _ => Option.none

def Env.inheritOf (E : Env) (c : String) : Syn (.list .inherit) :=
  match E.decls.find? fun d => d.kind == .contract && d.name == c && d.scope == Option.none with
  | Option.some d =>
    match d.kind, d.top, d.node with
    | .contract, _, .contract _ _ _ is _ => is
    | _, _, _ => .nil
  | Option.none => .nil

def anonLocals (L : List (String × STy)) : List (String × STy) := L.map fun p => ("", p.2)

def Env.inheritCtx (E : Env) (c : String) : Ctx :=
  { env := E, scope := Option.some c, locals := anonLocals (E.ctorFrameLocals c) }


def RConvArgs.DerivedIn (C : Ctx) (es : Syn (.list .expr)) {Γ : RCtx} (ps : List STy)
    (args : RConvArgs C.env Γ ps) : Prop :=
  ∃ (σs : List STy) (D : TypedArgs C es σs) (h : argsFit C.env.isBase C.env.mapFree σs ps = true),
    HEq args (RArgs.convert ps D.toR h)

def RInit.Derived (E : Env) (i : RInit E) : Prop :=
  ∃ (e : Syn .expr) (σ : STy) (D : Typed (Ctx.forInit E i.var.scope) e σ)
    (h : σ.implicit E.isBase E.mapFree i.τ = true), i.var.init? = some e ∧ i.e = .conv D.toR (.inl h)

def RModInv.Derived (E : Env) (d : Decl) (f : Frame) {Γ : RCtx} (m : RModInv E Γ) : Prop :=
  ∃ p a es, (p, a) ∈ d.modInvs.invList ∧ E.modifierAt d.scope p = some (m.modifier, m.ps) ∧
    invArgs a = some es ∧ RConvArgs.DerivedIn ((f.ctx E d.scope).at f.locals) es m.ps m.args

def RBody.Derived (E : Env) (d : Decl) (b : RBody E) : Prop :=
  ∃ f L', d.frame? E = some f ∧ (∃ D : ItemsD (f.ctx E d.scope) f.locals f.body L',
    b.ps = f.ps ∧ b.rs = f.rs ∧ b.inModifier = f.inModifier ∧ b.locals = tysOf f.locals ∧
    b.out = tysOf L' ∧ HEq b.items D.toR) ∧
  ∀ m ∈ b.mods, RModInv.Derived E d f m

def RBaseArg.Derived (E : Env) (c : String) {Γ : RCtx} (a : RBaseArg E Γ) : Prop :=
  a.ps = E.ctorParams a.base ∧
  ((∃ p es, (p, Syn.some (.positional es)) ∈ (E.inheritOf c).inheritList ∧
      E.contractAt Option.none p = some a.base ∧ RConvArgs.DerivedIn (E.inheritCtx c) es a.ps a.args) ∨
   (∃ d f p args es, E.ctorDecl c = some d ∧ d.frame? E = some f ∧ (p, args) ∈ d.modInvs.invList ∧
      E.contractAt d.scope p = some a.base ∧ invArgs args = some es ∧
      RConvArgs.DerivedIn ((f.ctx E d.scope).at f.locals) es a.ps a.args))

structure Elaborated where
  res : Resolution
  prog : Program res.env
  bodies_typed : ∀ d ∈ res.unit.decls, ∀ b, prog.body d = some b →
    ∃ f L', d.frame? res.env = some f ∧ ∃ D : ItemsD (f.ctx res.env d.scope) f.locals f.body L',
      b.ps = f.ps ∧ b.rs = f.rs ∧ b.inModifier = f.inModifier ∧ b.locals = tysOf f.locals ∧
      b.out = tysOf L' ∧ HEq b.items D.toR
  contracts_eq : prog.contracts = res.env.contracts
  mods_typed : ∀ d b, prog.body d = some b → ∃ f, d.frame? res.env = some f ∧
    ∀ m ∈ b.mods, RModInv.Derived res.env d f m
  ctor_typed : ∀ c b, prog.ctor c = some b → ∃ d ∈ res.env.decls,
    d.kind = .constructor ∧ d.scope = some c ∧ prog.body d = some b
  consts_typed : ∀ d i, prog.consts d = some i → i.var = d ∧ RInit.Derived res.env i
  inits_typed : ∀ c, ∀ i ∈ prog.inits c, i.var.scope = some c ∧ RInit.Derived res.env i
  baseArgs_typed : ∀ c, ∀ a ∈ prog.baseArgs c, RBaseArg.Derived res.env c a

def RBody.ofDerivation {E : Env} {scope : Option String} (f : Frame) {L' : List (String × STy)}
    (D : ItemsD (f.ctx E scope) f.locals f.body L') (mods : List (RModInv E (tysOf f.locals)) := []) :
    RBody E :=
  ⟨f.ps, f.rs, f.inModifier, tysOf f.locals, tysOf L', D.toR, mods⟩

theorem RBody.ofDerivation_typed {E : Env} {scope : Option String} (f : Frame) {L' : List (String × STy)}
    (D : ItemsD (f.ctx E scope) f.locals f.body L') (mods : List (RModInv E (tysOf f.locals))) :
    let b := RBody.ofDerivation f D mods
    b.ps = f.ps ∧ b.rs = f.rs ∧ b.inModifier = f.inModifier ∧ b.locals = tysOf f.locals ∧
      b.out = tysOf L' ∧ HEq b.items D.toR :=
  ⟨rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩

end Solidity.Source
