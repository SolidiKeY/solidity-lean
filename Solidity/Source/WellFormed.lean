import Solidity.Source.Typing
import Solidity.Roadmap.Contracts


namespace Solidity.Source

open Solidity.Roadmap (Pipeline AbiCoder Address)


structure Settings where
  pipeline : Pipeline
  links : List (String × Address) := []

def Syn.pragmaCoder : Syn .unit → AbiCoder
  | .unit xs => go xs
where
  go : Syn (.list .top) → AbiCoder := fun xs => (coders xs).headD .v2
  coders : {c : Cat} → Syn c → List AbiCoder
    | _, .cons x xs => coders x ++ coders xs
    | _, .pragma ["abicoder", "v1"] => [.v1]
    | _, .pragma ["abicoder", "v2"] => [.v2]
    | _, .pragma ["experimental", "ABIEncoderV2"] => [.v2]
    | _, _ => []

def Syn.abicoderPragmas : Syn .unit → Nat
  | .unit xs => (Syn.pragmaCoder.coders xs).length

def Settings.coder (s : Settings) (u : Syn .unit) : AbiCoder :=
  match s.pipeline with
  | .legacy => u.pragmaCoder
  | .viaIR => .v2

theorem Settings.coder_legacy {s : Settings} (u : Syn .unit) (h : s.pipeline = .legacy) :
    s.coder u = u.pragmaCoder := by
  simp only [Settings.coder, h]

theorem Settings.coder_viaIR {s : Settings} (u : Syn .unit) (h : s.pipeline = .viaIR) :
    s.coder u = .v2 := by
  simp only [Settings.coder, h]


structure Resolution where
  unit : Syn .unit
  env : Env
  pipeline : Pipeline
  coder : AbiCoder

def resolveUnit (s : Settings) (u : Syn .unit) : Resolution := ⟨u, u.env, s.pipeline, s.coder u⟩

def Resolves' (s : Settings) (u : Syn .unit) (r : Resolution) : Prop :=
  s.links = [] ∧ r = resolveUnit s u

theorem Resolves'.unique {s : Settings} {u : Syn .unit} {r r' : Resolution} (h : Resolves' s u r)
    (h' : Resolves' s u r') : r = r' := by
  rw [h.2, h'.2]

theorem resolveUnit_settings (s : Settings) (u : Syn .unit) :
    (resolveUnit s u).pipeline = s.pipeline ∧ (resolveUnit s u).coder = s.coder u := ⟨rfl, rfl⟩


structure Frame where
  names : List (Option String)
  ps : List STy
  rnames : List (Option String)
  rs : List STy
  body : Syn (.list (.item .body))
  msgValue : Bool
  inModifier : Bool

def Frame.mk? (E : Env) (scope : Option String) (ps rs : Syn (.list .param))
    (body : Syn (.list (.item .body))) (msgValue inModifier : Bool) : Option Frame :=
  match ps.tys E scope .memory, rs.tys E scope .memory with
  | Option.some a, Option.some r =>
    Option.some ⟨ps.paramNames, a, rs.paramNames, r, body, msgValue, inModifier⟩
  | _, _ => Option.none

def readsValue (vis : Option Visibility) (m : Option Mutability) : Bool :=
  m == Option.some .payable || vis == Option.some .internal || vis == Option.some .priv

def Decl.hasBody (d : Decl) : Bool :=
  match d.kind, d.top, d.node with
  | .function, _, .function _ _ _ _ _ _ _ _ (.some _) => true
  | .modifier, _, .modifier _ _ _ _ (.some _) => true
  | .constructor, _, .constructor _ _ _ _ _ => true
  | .fallback, _, .fallback _ _ _ _ _ _ (.some _) => true
  | .receive, _, .receive _ _ _ _ _ (.some _) => true
  | _, _, _ => false

def Decl.frame? (E : Env) (d : Decl) : Option Frame :=
  match d.kind, d.top, d.node with
  | .function, _, .function _ ps vis m _ _ _ rs (.some (.block b)) =>
    Frame.mk? E d.scope ps rs b (readsValue vis m) false
  | .modifier, _, .modifier _ (.some ps) _ _ (.some (.block b)) =>
    Frame.mk? E d.scope ps .nil b true true
  | .modifier, _, .modifier _ .none _ _ (.some (.block b)) =>
    Frame.mk? E d.scope .nil .nil b true true
  | .constructor, _, .constructor ps _ pay _ (.block b) =>
    Frame.mk? E d.scope ps .nil b pay false
  | .fallback, _, .fallback .fbNoParams _ m _ _ _ (.some (.block b)) =>
    Frame.mk? E d.scope .nil .nil b (m == Option.some .payable) false
  | .fallback, _, .fallback (.fbParams p ps rs) _ m _ _ _ (.some (.block b)) =>
    Frame.mk? E d.scope (.cons p ps) rs b (m == Option.some .payable) false
  | .receive, _, .receive _ _ _ _ _ (.some (.block b)) =>
    Frame.mk? E d.scope .nil .nil b true false
  | _, _, _ => Option.none

def Frame.locals (f : Frame) : List (String × STy) :=
  ((f.names ++ f.rnames).zip (f.ps ++ f.rs)).map (fun (n, τ) => (n.getD "", τ)) |>.reverse

def Frame.ctx (E : Env) (scope : Option String) (f : Frame) : Ctx :=
  { env := E, scope := scope, locals := [], rets := f.rs, msgValue := f.msgValue,
    inModifier := f.inModifier }

def Frame.distinct (f : Frame) : Prop := ((f.names ++ f.rnames).filterMap id).Nodup


def Decl.isSpecial (d : Decl) : Bool :=
  d.kind == .constructor || d.kind == .fallback || d.kind == .receive

def Decl.clash (E : Env) (d d' : Decl) : Bool :=
  (d.isSpecial && d.kind == d'.kind && d.scope == d'.scope) ||
  d.name != "" && d.name == d'.name && d.scope == d'.scope &&
    (if d.kind == .function && d'.kind == .function then
      match d.fnSig E, d'.fnSig E with
      | Option.some (a, _), Option.some (a', _) => STy.sameList a a'
      | _, _ => true
    else if d.kind == .event && d'.kind == .event then
      match d.paramTys E, d'.paramTys E with
      | Option.some a, Option.some a' => STy.sameList a a'
      | _, _ => true
    else true)

def Decl.init? (d : Decl) : Option (Syn .expr) :=
  match d.kind, d.top, d.node with
  | .stateVar, _, .stateVar _ _ _ _ _ _ (.some e) => Option.some e
  | .constant, _, .constant _ _ e => Option.some e
  | _, _, _ => Option.none

def Decl.isConst (d : Decl) : Bool :=
  match d.kind, d.top, d.node with
  | .stateVar, _, .stateVar _ _ (Option.some .constant) _ _ _ _ => true
  | .constant, _, _ => true
  | _, _, _ => false

def Decl.typesOK (E : Env) (d : Decl) : Bool :=
  match d.kind, d.top, d.node with
  | .stateVar, _, _ | .constant, _, _ => (d.varTy E).isSome
  | .function, _, _ => (d.fnSig E).isSome
  | .event, _, _ | .error, _, _ => (d.paramTys E).isSome
  | .struct, _, .struct _ m ms => (m.tys E d.scope .storage).isSome && (ms.tys E d.scope .storage).isSome
  | _, _, _ => true

def Env.scopeKind (E : Env) : Option String → Option DeclKind
  | Option.none => Option.none
  | Option.some c => (E.decls.find? fun d => d.scope == Option.none && d.name == c &&
      (d.kind == .contract || d.kind == .interface || d.kind == .library)).map (·.kind)

def Decl.receiveOK (d : Decl) : Bool :=
  match d.kind, d.top, d.node with
  | .receive, _, .receive ext pay _ _ _ _ => ext && pay
  | _, _, _ => true

def Decl.placementOK (E : Env) (d : Decl) : Bool :=
  let k := E.scopeKind d.scope
  match d.kind with
  | .function =>
    if d.top then d.fnVis.isNone && d.hasBody
    else if k == Option.some .interface then
      d.fnVis == Option.some .external && !d.hasBody
    else d.fnVis.isSome
  | .modifier => k != Option.some .interface
  | .constructor => k != Option.some .interface && k != Option.some .library
  | .stateVar => k != Option.some .interface && (k != Option.some .library || d.isConst)
  | .receive => k != Option.some .library && d.receiveOK
  | .fallback => k != Option.some .library
  | _ => true


def Syn.pragmas : {c : Cat} → Syn c → List (List String)
  | _, .unit xs => Syn.pragmas xs
  | _, .cons x xs => Syn.pragmas x ++ Syn.pragmas xs
  | _, .pragma ws => [ws]
  | _, _ => []

def knownPragma : List String → Bool
  | "solidity" :: _ => true
  | ["abicoder", "v1"] | ["abicoder", "v2"] | ["experimental", "ABIEncoderV2"] => true
  | _ => false


def Ctx.forInit (E : Env) (scope : Option String) : Ctx := { env := E, scope := scope, locals := [] }

structure WellFormed (r : Resolution) : Prop where
  bases : r.env.basesOK = true
  linearizes : ∀ d ∈ r.unit.decls, d.kind = .contract ∨ d.kind = .interface →
    (r.env.linearize d.name).isSome
  noClash : r.unit.decls.Pairwise fun d d' => d.clash r.env d' = false
  pragmas : ∀ ws ∈ r.unit.pragmas, knownPragma ws = true
  oneCoder : r.unit.abicoderPragmas ≤ 1
  types : ∀ d ∈ r.unit.decls, d.typesOK r.env = true
  placement : ∀ d ∈ r.unit.decls, d.placementOK r.env = true
  constInit : ∀ d ∈ r.unit.decls, d.isConst = true → d.init?.isSome
  inits : ∀ d ∈ r.unit.decls, ∀ e, d.init? = Option.some e → ∃ τ σ, d.varTy r.env = Option.some τ ∧
    HasType (Ctx.forInit r.env d.scope) e σ ∧ σ.implicit (Ctx.forInit r.env d.scope).isBase (Ctx.forInit r.env d.scope).mapFree τ = true
  bodies : ∀ d ∈ r.unit.decls, d.hasBody = true → ∃ f L', d.frame? r.env = Option.some f ∧
    f.distinct ∧ ItemsOK (f.ctx r.env d.scope) f.locals f.body L'

def InProfileSyntax (r : Resolution) : Prop := r.unit.rejections = []

end Solidity.Source
