import Solidity.Source.Types
import Solidity.Source.CalldataLayout
import Solidity.Source.Resolve


namespace Solidity.Source


def IdPath.last (p : IdPath) : String := p.tail.getLast?.getD p.head

def Env.lookupPath (E : Env) (scope : Option String) (p : IdPath) : List Decl :=
  match p.tail with
  | [] => E.lookup scope p.head
  | [x] => E.declared (Option.some p.head) x
  | _ => []

def Env.userTy (E : Env) (scope : Option String) (loc : DataLoc) (p : IdPath) : Option STy :=
  match E.lookupPath scope p with
  | [d] =>
    match d.kind with
    | .struct => Option.some (.struct loc ⟨d.scope, d.name⟩)
    | .enum => Option.some (.enum ⟨d.scope, d.name⟩)
    | .udvt => Option.some (.udvt ⟨d.scope, d.name⟩)
    | .contract | .interface => Option.some (.contract ⟨d.scope, d.name⟩)
    | _ => Option.none
  | _ => Option.none

def Env.keyTy (E : Env) (scope : Option String) : MapKey → Option STy
  | .elem e _ => Option.some (e.ty .memory)
  | .path p =>
    match E.userTy scope .memory p with
    | Option.some (.struct _ _) => Option.none
    | τ => τ

def arrayLen : Syn (.opt .expr) → Option (Option Nat)
  | .none => Option.some Option.none
  | .some e =>
    match e.const with
    | Option.some q => if q.isInt ∧ 0 < q.toInt then Option.some (Option.some q.toInt.toNat) else Option.none
    | Option.none => Option.none

def Syn.tys (E : Env) (scope : Option String) (loc : DataLoc) : {c : Cat} → Syn c → Option (List STy)
  | _, .elem e => Option.some [e.ty loc]
  | _, .userType p => (E.userTy scope loc p).map ([·])
  | _, .array t len =>
    match t.tys E scope loc, arrayLen len with
    | Option.some [τ], Option.some n => Option.some [.array loc τ n]
    | _, _ => Option.none
  | _, .mapping k _ v _ =>
    if loc = .storage then
      match E.keyTy scope k, v.tys E scope .storage with
      | Option.some τk, Option.some [τv] => Option.some [.mapping τk τv]
      | _, _ => Option.none
    else Option.none
  | _, .fnType ps vis mutability rs =>
    match ps.tys E scope .memory, rs.tys E scope .memory with
    | Option.some a, Option.some r => Option.some [.fn (vis == Option.some .external) a r mutability]
    | _, _ => Option.none
  | _, .param t l _ => t.tys E scope (l.getD loc)
  | _, .eventParam t _ _ => t.tys E scope .memory
  | _, .errorParam t _ => t.tys E scope .memory
  | _, .structMember t _ => t.tys E scope loc
  | _, .varDecl t l _ => t.tys E scope (l.getD loc)
  | _, .nil => Option.some []
  | _, .cons x xs =>
    match x.tys E scope loc, xs.tys E scope loc with
    | Option.some a, Option.some b => Option.some (a ++ b)
    | _, _ => Option.none
  | _, _ => Option.none

def Syn.ty (E : Env) (scope : Option String) (loc : DataLoc) (t : Syn .typeName) : Option STy :=
  match t.tys E scope loc with
  | Option.some [τ] => Option.some τ
  | _ => Option.none

def Syn.paramNames : {c : Cat} → Syn c → List (Option String)
  | _, .cons x xs => x.paramNames ++ xs.paramNames
  | _, .param _ _ n => [n]
  | _, _ => []


def Decl.varTy (E : Env) (d : Decl) : Option STy :=
  match d.kind, d.top, d.node with
  | .stateVar, _, .stateVar t _ _ _ _ _ _ => t.ty E d.scope .storage
  | .constant, _, .constant t _ _ => t.ty E d.scope .memory
  | _, _, _ => Option.none

def Decl.mutable (d : Decl) : Bool :=
  match d.kind, d.top, d.node with
  | .stateVar, _, .stateVar _ _ Option.none _ _ _ _ => true
  | _, _, _ => false

def Decl.fnSig (E : Env) (d : Decl) : Option (List STy × List STy) :=
  match d.kind, d.top, d.node with
  | .function, _, .function _ ps _ _ _ _ _ rs _ =>
    match ps.tys E d.scope .memory, rs.tys E d.scope .memory with
    | Option.some a, Option.some r => Option.some (a, r)
    | _, _ => Option.none
  | _, _, _ => Option.none

def Decl.fnVis (d : Decl) : Option Visibility :=
  match d.kind, d.top, d.node with
  | .function, _, .function _ _ v _ _ _ _ _ _ => v
  | _, _, _ => Option.none

def Decl.callableFrom (d : Decl) (scope : Option String) : Bool :=
  match d.fnVis with
  | Option.some .external => false
  | Option.some .priv => d.scope == scope
  | _ => true

def Decl.paramTys (E : Env) (d : Decl) : Option (List STy) :=
  match d.kind, d.top, d.node with
  | .event, _, .event _ ps _ => ps.tys E d.scope .memory
  | .error, _, .error _ ps => ps.tys E d.scope .memory
  | _, _, _ => Option.none


def STy.bytes32 : STy := .fixedBytes 32 (by decide)
def STy.bytes20 : STy := .fixedBytes 20 (by decide)

def Builtin.memberTy : Builtin → String → Option STy
  | .msg, "sender" => Option.some (.address false)
  | .msg, "value" => Option.some (.int IntTy.u256)
  | .block, "timestamp" => Option.some (.int IntTy.u256)
  | _, _ => Option.none

def STy.isStringy : STy → Bool
  | .string _ | .stringLit _ => true
  | _ => false

def STy.isZeroConst : STy → Bool
  | .rational q | .hexConst q _ => q.num == 0
  | _ => false

def Builtin.callTy (isBase : DeclName → DeclName → Bool) (mapFree : DeclName → Bool) : Builtin → List STy → Option STy
  | .require, [c] | .assert, [c] => if c matches .bool then Option.some (.tuple []) else Option.none
  | .require, [c, m] =>
    if (c matches .bool) && m.isStringy then Option.some (.tuple []) else Option.none
  | .revert, [] => Option.some (.tuple [])
  | .revert, [m] => if m.isStringy then Option.some (.tuple []) else Option.none
  | .keccak256, [b] => if b.implicit isBase mapFree (.bytes .memory) then Option.some .bytes32 else Option.none
  | .sha256, [b] => if b.implicit isBase mapFree (.bytes .memory) then Option.some .bytes32 else Option.none
  | .ripemd160, [b] => if b.implicit isBase mapFree (.bytes .memory) then Option.some .bytes20 else Option.none
  | .addmod, [x, y, k] | .mulmod, [x, y, k] =>
    if [x, y, k].all (·.implicit isBase mapFree (.int IntTy.u256)) && !k.isZeroConst then
      Option.some (.int IntTy.u256)
    else Option.none
  | .ecrecover, [h, v, r, s] =>
    if h.implicit isBase mapFree .bytes32 && v.implicit isBase mapFree (.int IntTy.u8) &&
      r.implicit isBase mapFree .bytes32 && s.implicit isBase mapFree .bytes32 then Option.some (.address false)
    else Option.none
  | _, _ => Option.none


structure Ctx where
  env : Env
  scope : Option String
  locals : List (String × STy)
  rets : List STy := []
  msgValue : Bool := true
  inModifier : Bool := false

def Env.isBase (E : Env) (d d' : DeclName) : Bool :=
  d == d' || (d.scope == Option.none && d'.scope == Option.none &&
    ((E.linearize d.name).getD []).contains d'.name)

namespace Ctx

abbrev isBase (Γ : Ctx) : DeclName → DeclName → Bool := Γ.env.isBase

def resolve (Γ : Ctx) (x : String) : Option Denot :=
  Γ.env.resolve (Γ.locals.map Prod.fst) Γ.scope x

def tys (Γ : Ctx) : List STy := Γ.locals.map Prod.snd

def functions (Γ : Ctx) (x : String) : List Decl :=
  match Γ.resolve x with
  | Option.some (.decls ds) => ds.filter fun d => d.kind == .function && d.callableFrom Γ.scope
  | _ => []

def convTarget (Γ : Ctx) (x : String) : Option STy :=
  match Γ.resolve x with
  | Option.some (.decls [d]) =>
    match d.kind with
    | .contract | .interface => Option.some (.contract ⟨d.scope, d.name⟩)
    | .enum => Option.some (.enum ⟨d.scope, d.name⟩)
    | _ => Option.none
  | _ => Option.none

def declsOf (Γ : Ctx) (k : DeclKind) (x : String) : List Decl :=
  match Γ.resolve x with
  | Option.some (.decls ds) => ds.filter (·.kind == k)
  | _ => []

def push (Γ : Ctx) (x : String) (τ : STy) : Ctx := { Γ with locals := (x, τ) :: Γ.locals }

end Ctx


def Q.mobileInt? (q : Q) : Option IntTy :=
  if q.isInt then
    ((List.range 32).filterMap fun k =>
      if h : 8 * (k + 1) % 8 = 0 ∧ 8 ≤ 8 * (k + 1) ∧ 8 * (k + 1) ≤ 256 then
        let t : IntTy := ⟨decide (q.toInt < 0), 8 * (k + 1), h⟩
        if t.lo ≤ q.toInt ∧ q.toInt ≤ t.hi then Option.some t else Option.none
      else Option.none).head?
  else Option.none

def STy.mobile : STy → STy
  | .rational q => match q.mobileInt? with
    | Option.some t => .int t
    | Option.none => .rational q
  | .hexConst q n => match q.mobileInt? with
    | Option.some t => .int t
    | Option.none => .hexConst q n
  | .stringLit _ => .string .memory
  | τ => τ

def STy.isConstTy : STy → Bool
  | .rational _ | .hexConst _ _ => true
  | _ => false

def STy.isFixedBytes : STy → Bool
  | .fixedBytes _ _ => true
  | _ => false

def STy.common? (isBase : DeclName → DeclName → Bool) (mapFree : DeclName → Bool) (a b : STy) : Option STy :=
  if a.isConstTy && (b.isConstTy || b.isFixedBytes) then Option.none
  else if b.implicit isBase mapFree a.mobile then Option.some a.mobile
  else if a.implicit isBase mapFree b.mobile then Option.some b.mobile else Option.none

def STy.shiftTy : STy → STy
  | .rational q =>
    if q.FitsInt IntTy.u256 then .int IntTy.u256
    else if q.FitsInt ⟨true, 256, by decide⟩ then .int ⟨true, 256, by decide⟩ else .rational q
  | .hexConst q n =>
    if q.FitsInt IntTy.u256 then .int IntTy.u256
    else if q.FitsInt ⟨true, 256, by decide⟩ then .int ⟨true, 256, by decide⟩ else .hexConst q n
  | τ => τ

def STy.isNumeric : STy → Bool
  | .int _ | .fixed _ => true
  | _ => false

def STy.isInt : STy → Bool
  | .int _ => true
  | _ => false

def STy.isBits : STy → Bool
  | .int _ | .fixedBytes _ _ => true
  | _ => false

def STy.isAmount : STy → Bool
  | .int t => !t.signed
  | .rational q | .hexConst q _ => q.isInt && decide (0 ≤ q.toInt)
  | _ => false

def STy.isOrdered : STy → Bool
  | .int _ | .fixed _ | .fixedBytes _ _ | .address _ | .enum _ => true
  | _ => false

def STy.hasEq : STy → Bool
  | .int _ | .fixed _ | .fixedBytes _ _ | .address _ | .enum _ | .bool => true
  | .fn ext _ _ _ => ext
  | _ => false

def STy.isIndex : STy → Bool
  | .int t => !t.signed
  | .rational q | .hexConst q _ => decide (q.FitsInt IntTy.u256)
  | _ => false

def inBounds (σ : STy) (n : Option Nat) : Bool :=
  match σ, n with
  | .rational q, Option.some len | .hexConst q _, Option.some len => decide (q.toInt < len)
  | _, _ => true

def STy.isRef : STy → Bool
  | .bytes _ | .string _ | .array _ _ _ | .struct _ _ | .mapping _ _ => true
  | _ => false

def STy.storageRef : STy → Bool
  | .bytes l | .string l | .array l _ _ | .struct l _ => l == .storage
  | .mapping _ _ => true
  | _ => false

def locOK (τ : STy) (l : Option DataLoc) (init : Bool) : Bool :=
  match τ with
  | .mapping _ _ => l == Option.some .storage && init
  | τ => if τ.isRef then l.isSome && (l != Option.some .storage || init) else l.isNone

inductive BinKind where
  | arith
  | bit
  | shift
  | exp
  | order
  | eq
  | logic
  deriving DecidableEq, Repr

def Syn.binOp? : Syn .expr → Option (BinKind × Syn .expr × Syn .expr)
  | .mulDivMod _ a b | .addSub _ a b => Option.some (.arith, a, b)
  | .bitAnd a b | .bitOr a b | .bitXor a b => Option.some (.bit, a, b)
  | .shift _ a b => Option.some (.shift, a, b)
  | .exp a b => Option.some (.exp, a, b)
  | .order _ a b => Option.some (.order, a, b)
  | .equality _ a b => Option.some (.eq, a, b)
  | .and a b | .or a b => Option.some (.logic, a, b)
  | _ => Option.none

def AssignOp.kind? : AssignOp → Option BinKind
  | .assign => Option.none
  | .bitOr | .bitXor | .bitAnd => Option.some .bit
  | .shl | .sar | .shr => Option.some .shift
  | .add | .sub | .mul | .div | .mod => Option.some .arith

def AssignOp.fits (isBase : DeclName → DeclName → Bool) (mapFree : DeclName → Bool) (op : AssignOp) (σ τ : STy) : Bool :=
  match op.kind? with
  | Option.some .arith => σ.implicit isBase mapFree τ && τ.isNumeric
  | Option.some .bit => σ.implicit isBase mapFree τ && τ.isBits
  | Option.some _ => τ.isBits && σ.isAmount
  | Option.none => false

def STy.lengthTy : STy → Option STy
  | .array _ _ _ | .bytes _ => Option.some (.int IntTy.u256)
  | .fixedBytes _ _ => Option.some (.int IntTy.u8)
  | _ => Option.none

def STy.ret (rs : List STy) : STy :=
  match rs with
  | [r] => r
  | _ => .tuple rs

def Syn.isDivMod : Syn .expr → Bool
  | .mulDivMod .div _ _ | .mulDivMod .mod _ _ => true
  | _ => false

def Syn.isAddressLit : {c : Cat} → Syn c → Bool
  | _, .lit (.num (.hex ds true)) => ds.length == 40
  | _, .tuple (.some e) .nil => e.isAddressLit
  | _, _ => false

def Syn.hexLen? : {c : Cat} → Syn c → Option Nat
  | _, .lit (.num (.hex ds _)) =>
    if ds.length % 2 = 0 ∧ 2 ≤ ds.length ∧ ds.length ≤ 64 ∧ ¬ (39 ≤ ds.length ∧ ds.length ≤ 41) then
      Option.some (ds.length / 2)
    else Option.none
  | _, .tuple (.some e) .nil => e.hexLen?
  | _, _ => Option.none

def Ctx.namesLocal (Γ : Ctx) : {c : Cat} → Syn c → Bool
  | _, .ident x =>
    match Γ.resolve x with
    | Option.some (.loc _) => true
    | _ => false
  | _, .tuple (.some e) .nil => Γ.namesLocal e
  | _, _ => false

def STy.calldataRef : STy → Bool
  | .bytes l | .string l | .array l _ _ | .struct l _ => l == .calldata
  | _ => false

def Ctx.deleteRefused (Γ : Ctx) (τ : STy) (e : Syn .expr) : Bool :=
  τ.storageRef && Γ.namesLocal e || τ.calldataRef

def rethrowVar? (body : Syn (.list .yulStmt)) : Option String :=
  match body with
  | .cons (.yulExprStmt (.yulCall "revert" (.cons (.yulCall "add" (.cons (.yulPath d [])
      (.cons (.yulLit (.dec 32)) .nil))) (.cons (.yulCall "mload" (.cons (.yulPath d' []) .nil))
      .nil)))) .nil => if d == d' then Option.some d else Option.none
  | _ => Option.none

def Syn.isUnderscore : {c : Cat} → Syn c → Bool
  | _, .ident "_" => true
  | _, _ => false

def Syn.isDecl {k : SCtx} : Syn (.stmt k) → Bool
  | .simpleStmt (.declVar _ _) | .simpleStmt (.declTuple _ _ _ _) => true
  | _ => false


def argsFit (isBase : DeclName → DeclName → Bool) (mapFree : DeclName → Bool) (σs ps : List STy) : Bool :=
  σs.length == ps.length && (List.zip σs ps).all (fun p => p.1.implicit isBase mapFree p.2)

def Decl.fitsParams (E : Env) (isBase : DeclName → DeclName → Bool) (mapFree : DeclName → Bool) (σs : List STy) (d : Decl) : Bool :=
  match d.paramTys E with
  | Option.some ps => argsFit isBase mapFree σs ps
  | Option.none => false



def Syn.memberNames : {c : Cat} → Syn c → List String
  | _, .cons x xs => x.memberNames ++ xs.memberNames
  | _, .structMember _ n => [n]
  | _, _ => []

def Decl.structFields (E : Env) (d : Decl) (l : DataLoc) : Option (List (String × STy)) :=
  match d.kind, d.top, d.node with
  | .struct, _, .struct _ m ms =>
    match (Syn.cons m ms).tys E d.scope l with
    | Option.some τs => Option.some ((Syn.cons m ms).memberNames.zip τs)
    | Option.none => Option.none
  | _, _, _ => Option.none

def Env.declOf (E : Env) (k : DeclKind) (dn : DeclName) : Option Decl :=
  E.decls.find? fun d => d.kind == k && d.scope == dn.scope && d.name == dn.name

def Env.structFields (E : Env) (dn : DeclName) (l : DataLoc) : Option (List (String × STy)) :=
  (E.declOf .struct dn).bind (·.structFields E l)

def STy.mapsWith (f : DeclName → Bool) : STy → Bool
  | .mapping _ _ => true
  | .array _ σ _ => σ.mapsWith f
  | .struct _ d => f d
  | _ => false

def Env.hasMapping (E : Env) : Nat → STy → Bool
  | 0, τ => τ.mapsWith fun _ => false
  | n + 1, τ => τ.mapsWith fun d => ((E.structFields d .storage).getD []).any fun f => E.hasMapping n f.2

def Env.structCount (E : Env) : Nat := (E.decls.filter (·.kind == .struct)).length

def Syn.mappingRefs : {c : Cat} → Syn c → Bool × List IdPath
  | _, .mapping _ _ _ _ => (true, [])
  | _, .array t _ => t.mappingRefs
  | _, .structMember t _ => t.mappingRefs
  | _, .userType p => (false, [p])
  | _, .cons x xs => let a := x.mappingRefs; let b := xs.mappingRefs; (a.1 || b.1, a.2 ++ b.2)
  | _, _ => (false, [])

def Env.structHoldsMapping (E : Env) : Nat → Option String → IdPath → Bool
  | 0, _, _ => false
  | n + 1, scope, p =>
    match E.lookupPath scope p with
    | [d] =>
      match d.kind, d.top, d.node with
      | .struct, _, .struct _ m ms =>
        let r := (Syn.cons m ms).mappingRefs
        r.1 || r.2.any (E.structHoldsMapping n d.scope)
      | _, _, _ => false
    | _ => false

def Env.mapFree (E : Env) (d : DeclName) : Bool :=
  match E.declOf .struct d with
  | Option.some dc =>
    match dc.kind, dc.top, dc.node with
    | .struct, _, .struct _ m ms =>
      let r := (Syn.cons m ms).mappingRefs
      !(r.1 || r.2.any (E.structHoldsMapping E.structCount dc.scope))
    | _, _, _ => true
  | Option.none => true

abbrev Ctx.mapFree (Γ : Ctx) : DeclName → Bool := Γ.env.mapFree

def Ctx.assignsMapping (Γ : Ctx) (τ : STy) : Bool := Γ.env.hasMapping (Γ.env.structCount + 1) τ

def Ctx.assignRefused (Γ : Ctx) (τ : STy) (a : Syn .expr) : Bool := Γ.assignsMapping τ && !Γ.namesLocal a

def Env.fieldTy? (E : Env) (dn : DeclName) (l : DataLoc) (i : Nat) : Option STy :=
  (E.structFields dn l).bind fun fs => (fs[i]?).map Prod.snd

def Env.fieldAt (E : Env) (dn : DeclName) (l : DataLoc) (x : String) : Option (Nat × STy) :=
  (E.structFields dn l).bind fun fs =>
    ((fs.zipIdx).find? (·.1.1 == x)).map fun (p, i) => (i, p.2)

def Ctx.structOf (Γ : Ctx) (x : String) : Option DeclName :=
  match Γ.resolve x with
  | Option.some (.decls [d]) => if d.kind == .struct then Option.some ⟨d.scope, d.name⟩ else Option.none
  | _ => Option.none

def Decl.fnMut (d : Decl) : Option Mutability :=
  match d.kind, d.top, d.node with
  | .function, _, .function _ _ _ m _ _ _ _ _ => m
  | _, _, _ => Option.none

def Env.extFunctions (E : Env) (dn : DeclName) (f : String) : List Decl :=
  (E.lookup (Option.some dn.name) f).filter fun d =>
    d.kind == .function && (d.fnVis == Option.some .external || d.fnVis == Option.some .pub)

def extOverloads (E : Env) (B : DeclName → DeclName → Bool) (M : DeclName → Bool) (dn : DeclName) (f : String)
    (σs : List STy) : List Decl :=
  (E.extFunctions dn f).filter fun d' => match d'.fnSig E with
    | Option.some (ps', _) => argsFit B M σs ps'
    | Option.none => false

inductive AbiKind where
  | encode | encodePacked | encodeWithSelector | encodeWithSignature
  deriving DecidableEq, Repr

def AbiKind.ofMember : String → Option AbiKind
  | "encode" => Option.some .encode
  | "encodePacked" => Option.some .encodePacked
  | "encodeWithSelector" => Option.some .encodeWithSelector
  | "encodeWithSignature" => Option.some .encodeWithSignature
  | _ => Option.none

def STy.abiArg : STy → Bool
  | .int _ | .bool | .address _ | .fixedBytes _ _ | .fixed _ | .enum _ | .udvt _ | .contract _ => true
  | .fn ext _ _ _ => ext
  | .rational q | .hexConst q _ => q.isInt
  | .stringLit _ | .bytes .memory | .string .memory => true
  | _ => false

def AbiKind.argsOK (B : DeclName → DeclName → Bool) (M : DeclName → Bool) : AbiKind → List STy → Bool
  | .encode, σs | .encodePacked, σs => σs.all STy.abiArg
  | .encodeWithSelector, σ :: σs => σ.implicit B M (.fixedBytes 4 (by decide)) && σs.all STy.abiArg
  | .encodeWithSignature, σ :: σs => σ.isStringy && σs.all STy.abiArg
  | _, _ => false


def Ctx.typeNameOf (Γ : Ctx) (x : String) : Option STy :=
  match Γ.resolve x with
  | Option.some (.decls [d]) =>
    match d.kind with
    | .struct => Option.some (.struct .memory ⟨d.scope, d.name⟩)
    | .enum => Option.some (.enum ⟨d.scope, d.name⟩)
    | .udvt => Option.some (.udvt ⟨d.scope, d.name⟩)
    | .contract | .interface => Option.some (.contract ⟨d.scope, d.name⟩)
    | _ => Option.none
  | _ => Option.none

def Syn.typeExprs (Γ : Ctx) : {c : Cat} → Syn c → Option (List STy)
  | _, .elemType el _ => Option.some [el.ty .memory]
  | _, .ident x => (Γ.typeNameOf x).map ([·])
  | _, .index t o =>
    match t.typeExprs Γ, arrayLen o with
    | Option.some [σ], Option.some k => Option.some [.array .memory σ k]
    | _, _ => Option.none
  | _, .some x => x.typeExprs Γ
  | _, .nil => Option.some []
  | _, .cons x xs =>
    match x.typeExprs Γ, xs.typeExprs Γ with
    | Option.some a, Option.some b => Option.some (a ++ b)
    | _, _ => Option.none
  | _, _ => Option.none

def STy.payableTop : STy → STy
  | .address _ => .address true
  | τ => τ

def Ctx.decodeTys (Γ : Ctx) (e : Syn .expr) : Option (List STy) :=
  (match e with
   | .tuple o s => (Syn.cons o s).typeExprs Γ
   | e => e.typeExprs Γ).map (fun τs : List STy => τs.map STy.payableTop)

def STy.decodeSrc : STy → Bool
  | .bytes .memory | .bytes .storage | .bytes .calldata | .stringLit _ => true
  | _ => false

def STy.common (B : DeclName → DeclName → Bool) (M : DeclName → Bool) (a b : STy) : Option STy :=
  if b.implicit B M a.mobile then Option.some a.mobile
  else if a.mobile.implicit B M b.mobile then Option.some b.mobile else Option.none

def STy.commonOf (B : DeclName → DeclName → Bool) (M : DeclName → Bool) (a : STy) : List STy → Option STy
  | [] => Option.some a.mobile
  | b :: bs => match STy.common B M a b with
    | Option.some c => STy.commonOf B M c bs
    | Option.none => Option.none

def STy.newable : STy → Bool
  | .bytes .memory | .string .memory => true
  | .array .memory σ none => σ.oneWord
  | _ => false

def STy.sliceable : STy → Bool
  | .bytes .calldata | .string .calldata => true
  | .array .calldata σ none => 0 < σ.cdStaticWords
  | _ => false

def STy.wordElem : STy → Bool
  | .int _ | .bool | .address _ | .fixedBytes _ _ | .enum _ | .contract _ => true
  | _ => false

def Env.udvtUnderlying (E : Env) (d : DeclName) : STy :=
  match E.declOf .udvt d with
  | Option.some ⟨.udvt, _, _, _, .udvt _ el⟩ => el.ty .memory
  | _ => .bool

def STy.decodableElem (E : Env) : STy → Bool
  | .udvt d => (E.udvtUnderlying d).wordElem
  | τ => τ.wordElem

def STy.decodable (E : Env) : STy → Bool
  | .bytes .memory | .string .memory => true
  | .array .memory σ none => σ.decodableElem E
  | τ => τ.decodableElem E

def STy.copiesTo (σ τ : STy) : Bool :=
  match σ, τ with
  | .stringLit _, .bytes .storage | .stringLit _, .string .storage => true
  | .bytes l, .bytes .storage | .string l, .string .storage => l != .storage
  | .array l σ n, .array .storage τ n' => l != .storage && n == n' && STy.same (σ.withLoc .storage) τ
  | .struct l d, .struct .storage d' => l != .storage && d == d'
  | _, _ => false


mutual

inductive Typed (Γ : Ctx) : Syn .expr → STy → Type where
  | const {e : Syn .expr} {q : Q} : e.const = Option.some q → e.isAddressLit = false →
      e.hexLen? = Option.none → Typed Γ e (.rational q)
  | litBytes {n : NumLit} {len : Nat} : (Syn.lit (.num n)).hexLen? = Option.some len →
      Typed Γ (.lit (.num n)) (.hexConst n.value len)
  | litAddress {ds : List (Fin 16)} : ds.length = 40 → Typed Γ (.lit (.num (.hex ds true))) (.address false)
  | bool (b : Bool) : Typed Γ (.lit (.bool b)) .bool
  | str (bs : List UInt8) : Typed Γ (.lit (.str bs)) (.stringLit bs)
  | hexStr (bs : List UInt8) : Typed Γ (.lit (.hexStr bs)) (.stringLit bs)
  | unicodeStr (bs : List UInt8) : Typed Γ (.lit (.unicodeStr bs)) (.stringLit bs)
  | loc {x : String} {i : Nat} {τ : STy} : Γ.resolve x = Option.some (.loc i) →
      Γ.tys[i]? = Option.some τ → Typed Γ (.ident x) τ
  | state {x : String} {d : Decl} {τ : STy} : Γ.resolve x = Option.some (.decls [d]) →
      d.varTy Γ.env = Option.some τ → Typed Γ (.ident x) τ
  | this {c : String} : Γ.resolve "this" = Option.some (.builtin .this) → Γ.scope = Option.some c →
      Typed Γ (.ident "this") (.contract ⟨Option.none, c⟩)
  | paren {e : Syn .expr} {τ : STy} : Typed Γ e τ → Typed Γ (.tuple (.some e) .nil) τ
  | tuple {e : Syn .expr} {s : Syn (.list (.opt .expr))} {τ : STy} {τs : List STy} :
      Typed Γ e τ → TypedSlots Γ s τs → τs ≠ [] →
      Typed Γ (.tuple (.some e) s) (.tuple (τ.mobile :: τs.map STy.mobile))
  | neg {e : Syn .expr} {t : IntTy} : Typed Γ e (.int t) → t.signed = true →
      Typed Γ (.unaryPrefix .neg e) (.int t)
  | negFixed {e : Syn .expr} {f : FixTy} : Typed Γ e (.fixed f) →
      Typed Γ (.unaryPrefix .neg e) (.fixed f)
  | not {e : Syn .expr} : Typed Γ e .bool → Typed Γ (.unaryPrefix .not e) .bool
  | bitNot {e : Syn .expr} {τ : STy} : Typed Γ e τ → τ.isBits = true → Typed Γ (.unaryPrefix .bitNot e) τ
  | incDec {e : Syn .expr} {op : PrefixOp} {τ : STy} : op = .inc ∨ op = .dec → LVal Γ e τ →
      τ.isNumeric = true → Typed Γ (.unaryPrefix op e) τ
  | incDecSuffix {e : Syn .expr} {op : SuffixOp} {τ : STy} : LVal Γ e τ → τ.isNumeric = true →
      Typed Γ (.unarySuffix op e) τ
  | delete {e : Syn .expr} {τ : STy} : LVal Γ e τ → (τ matches .mapping _ _) = false →
      Γ.deleteRefused τ e = false →
      Typed Γ (.unaryPrefix .delete e) (.tuple [])
  | arith {e a b : Syn .expr} {τa τb τ : STy} : e.binOp? = Option.some (.arith, a, b) →
      Typed Γ a τa → Typed Γ b τb → STy.common? Γ.isBase Γ.mapFree τa τb = Option.some τ →
      τ.isNumeric = true → (e.isDivMod && τb.isZeroConst) = false → Typed Γ e τ
  | bit {e a b : Syn .expr} {τa τb τ : STy} : e.binOp? = Option.some (.bit, a, b) →
      Typed Γ a τa → Typed Γ b τb → STy.common? Γ.isBase Γ.mapFree τa τb = Option.some τ →
      τ.isBits = true → Typed Γ e τ
  | shift {e a b : Syn .expr} {τa τb : STy} : e.binOp? = Option.some (.shift, a, b) →
      Typed Γ a τa → Typed Γ b τb → τa.shiftTy.isBits = true → τb.isAmount = true →
      (a.const.isSome && b.const.isSome) = false → Typed Γ e τa.shiftTy
  | exp {e a b : Syn .expr} {τa τb : STy} : e.binOp? = Option.some (.exp, a, b) →
      Typed Γ a τa → Typed Γ b τb → τa.shiftTy.isInt = true → τb.isAmount = true →
      (a.const.isSome && b.const.isSome) = false → Typed Γ e τa.shiftTy
  | order {e a b : Syn .expr} {τa τb τ : STy} : e.binOp? = Option.some (.order, a, b) →
      Typed Γ a τa → Typed Γ b τb → STy.common? Γ.isBase Γ.mapFree τa τb = Option.some τ →
      τ.isOrdered = true → Typed Γ e .bool
  | eq {e a b : Syn .expr} {τa τb τ : STy} : e.binOp? = Option.some (.eq, a, b) →
      Typed Γ a τa → Typed Γ b τb → STy.common? Γ.isBase Γ.mapFree τa τb = Option.some τ →
      τ.hasEq = true → Typed Γ e .bool
  | compareConst {e a b : Syn .expr} {k : BinKind} {qa qb : Q} :
      e.binOp? = Option.some (k, a, b) → k = .order ∨ k = .eq → a.const = Option.some qa →
      b.const = Option.some qb → Typed Γ e .bool
  | logic {e a b : Syn .expr} : e.binOp? = Option.some (.logic, a, b) → Typed Γ a .bool →
      Typed Γ b .bool → Typed Γ e .bool
  | cond {c a b : Syn .expr} {τa τb τ : STy} : Typed Γ c .bool → Typed Γ a τa → Typed Γ b τb →
      STy.common? Γ.isBase Γ.mapFree τa.mobile τb.mobile = Option.some τ → Typed Γ (.cond c a b) τ
  | assign {a b : Syn .expr} {τ σ : STy} : LVal Γ a τ → Typed Γ b σ →
      σ.implicit Γ.isBase Γ.mapFree τ = true → Γ.assignRefused τ a = false → Typed Γ (.assign .assign a b) τ
  | compound {a b : Syn .expr} {op : AssignOp} {τ σ : STy} :
      LVal Γ a τ → Typed Γ b σ → op.fits Γ.isBase Γ.mapFree σ τ = true → Typed Γ (.assign op a b) τ
  | indexArray {a i : Syn .expr} {l : DataLoc} {τ σ : STy} {n : Option Nat} :
      Typed Γ a (.array l τ n) → Typed Γ i σ → σ.isIndex = true → inBounds σ n = true →
      Typed Γ (.index a (.some i)) τ
  | indexMapping {a i : Syn .expr} {τk τv σ : STy} : Typed Γ a (.mapping τk τv) → Typed Γ i σ →
      σ.implicit Γ.isBase Γ.mapFree τk = true → Typed Γ (.index a (.some i)) τv
  | indexBytes {a i : Syn .expr} {τ σ : STy} : Typed Γ a τ →
      (match τ with | .bytes _ => true | .fixedBytes _ _ => true | _ => false) = true →
      Typed Γ i σ → σ.isIndex = true →
      inBounds σ (match τ with | .fixedBytes n _ => Option.some n | _ => Option.none) = true →
      Typed Γ (.index a (.some i)) (.fixedBytes 1 (by decide))
  | length {a : Syn .expr} {τ ρ : STy} : Typed Γ a τ → τ.lengthTy = Option.some ρ →
      Typed Γ (.member a "length") ρ
  | convElem {x : Syn .expr} {el : Elem} {h : el ≠ .addressPayable} {σ τ : STy} : Typed Γ x σ →
      τ = el.ty (match σ with | .bytes l => l | .string l => l | _ => .memory) →
      σ.explicit Γ.isBase Γ.mapFree τ = true →
      Typed Γ (.call (.elemType el h) (.positional (.cons x .nil))) τ
  | convUser {x : Syn .expr} {n : String} {τ σ : STy} : Γ.convTarget n = Option.some τ →
      Typed Γ x σ → σ.explicit Γ.isBase Γ.mapFree τ = true →
      Typed Γ (.call (.ident n) (.positional (.cons x .nil))) τ
  | payable {x : Syn .expr} {σ : STy} : Typed Γ x σ →
      (match σ with | .address _ => true | .contract _ => true | _ => false) = true →
      Typed Γ (.payableConv (.positional (.cons x .nil))) (.address true)
  | callInternal {f : String} {args : Syn (.list .expr)} {d : Decl} {ps rs σs : List STy} :
      TypedArgs Γ args σs →
      (Γ.functions f).filter (fun d' => match d'.fnSig Γ.env with
        | Option.some (ps', _) => argsFit Γ.isBase Γ.mapFree σs ps'
        | Option.none => false) = [d] →
      d.fnSig Γ.env = Option.some (ps, rs) →
      Typed Γ (.call (.ident f) (.positional args)) (STy.ret rs)
  | magic {g m : String} {b : Builtin} {τ : STy} {feature : String} :
      Γ.resolve g = Option.some (.builtin b) → b.memberStatus m = Option.some (.admitted feature) →
      b.memberTy m = Option.some τ → (b == .msg && m == "value" && !Γ.msgValue) = false →
      Typed Γ (.member (.ident g) m) τ
  | balance {a : Syn .expr} {p : Bool} : Typed Γ a (.address p) →
      Typed Γ (.member a "balance") (.int IntTy.u256)
  | builtinCall {f : String} {args : Syn (.list .expr)} {b : Builtin} {σs : List STy} {τ : STy}
      {feature : String} : Γ.resolve f = Option.some (.builtin b) →
      b.status = .admitted feature → TypedArgs Γ args σs →
      b.callTy Γ.isBase Γ.mapFree σs = Option.some τ → Typed Γ (.call (.ident f) (.positional args)) τ
  | member {a : Syn .expr} {x : String} {l : DataLoc} {dn : DeclName} {i : Nat} {τ : STy} :
      Typed Γ a (.struct l dn) → Γ.env.fieldAt dn l x = Option.some (i, τ) → Typed Γ (.member a x) τ
  | structNew {S : String} {args : Syn (.list .expr)} {dn : DeclName} {fs : List (String × STy)}
      {σs : List STy} : Γ.structOf S = Option.some dn → Γ.env.structFields dn .memory = Option.some fs →
      TypedArgs Γ args σs → argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true →
      Typed Γ (.call (.ident S) (.positional args)) (.struct .memory dn)
  | extCall {c : Syn .expr} {f : String} {args : Syn (.list .expr)} {dn : DeclName} {d : Decl}
      {ps rs σs : List STy} : Typed Γ c (.contract dn) → TypedArgs Γ args σs →
      extOverloads Γ.env Γ.isBase Γ.mapFree dn f σs = [d] → d.fnSig Γ.env = Option.some (ps, rs) →
      Typed Γ (.call (.member c f) (.positional args)) (STy.ret rs)
  | extCallValue {c v : Syn .expr} {f : String} {args : Syn (.list .expr)} {dn : DeclName} {d : Decl}
      {ps rs σs : List STy} {σ : STy} : Typed Γ c (.contract dn) → Typed Γ v σ →
      σ.implicit Γ.isBase Γ.mapFree (.int IntTy.u256) = true → TypedArgs Γ args σs →
      extOverloads Γ.env Γ.isBase Γ.mapFree dn f σs = [d] → d.fnSig Γ.env = Option.some (ps, rs) →
      d.fnMut = Option.some .payable →
      Typed Γ (.call (.callOptions (.member c f) (.namedArg "value" v) .nil) (.positional args)) (STy.ret rs)
  | transfer {a v : Syn .expr} {σ : STy} : Typed Γ a (.address true) → Typed Γ v σ →
      σ.implicit Γ.isBase Γ.mapFree (.int IntTy.u256) = true →
      Typed Γ (.call (.member a "transfer") (.positional (.cons v .nil))) (.tuple [])
  | send {a v : Syn .expr} {σ : STy} : Typed Γ a (.address true) → Typed Γ v σ →
      σ.implicit Γ.isBase Γ.mapFree (.int IntTy.u256) = true →
      Typed Γ (.call (.member a "send") (.positional (.cons v .nil))) .bool
  | abiEncode {g m : String} {args : Syn (.list .expr)} {σs : List STy} {k : AbiKind} :
      Γ.resolve g = Option.some (.builtin .abi) → AbiKind.ofMember m = Option.some k →
      TypedArgs Γ args σs → k.argsOK Γ.isBase Γ.mapFree σs = true →
      Typed Γ (.call (.member (.ident g) m) (.positional args)) (.bytes .memory)
  | assignCopy {a b : Syn .expr} {τ σ : STy} : LVal Γ a τ → Typed Γ b σ → σ.copiesTo τ = true →
      Γ.namesLocal a = false → Typed Γ (.assign .assign a b) τ
  | slice {a s e : Syn .expr} {τ σ ρ : STy} : Typed Γ a τ → τ.sliceable = true →
      Typed Γ s σ → σ.isIndex = true → Typed Γ e ρ → ρ.isIndex = true →
      Typed Γ (.slice a (.some s) (.some e)) τ
  | sliceFrom {a s : Syn .expr} {τ σ : STy} : Typed Γ a τ → τ.sliceable = true →
      Typed Γ s σ → σ.isIndex = true → Typed Γ (.slice a (.some s) .none) τ
  | sliceTo {a e : Syn .expr} {τ ρ : STy} : Typed Γ a τ → τ.sliceable = true →
      Typed Γ e ρ → ρ.isIndex = true → Typed Γ (.slice a .none (.some e)) τ
  | sliceAll {a : Syn .expr} {τ : STy} : Typed Γ a τ → τ.sliceable = true →
      Typed Γ (.slice a .none .none) τ
  | abiDecode {g : String} {x ts : Syn .expr} {σ : STy} {τs : List STy} :
      Γ.resolve g = Option.some (.builtin .abi) → Typed Γ x σ → σ.decodeSrc = true →
      Γ.decodeTys ts = Option.some τs → τs.all (STy.decodable Γ.env) = true →
      Typed Γ (.call (.member (.ident g) "decode") (.positional (.cons x (.cons ts .nil)))) (STy.ret τs)
  | inlineArray {e : Syn .expr} {es : Syn (.list .expr)} {τ σ : STy} {τs : List STy} :
      Typed Γ e τ → TypedArgs Γ es τs → STy.commonOf Γ.isBase Γ.mapFree τ τs = Option.some σ → σ.oneWord = true →
      argsFit Γ.isBase Γ.mapFree (τ :: τs) (List.replicate (τs.length + 1) σ) = true →
      Typed Γ (.inlineArray e es) (.array .memory σ (Option.some (τs.length + 1)))
  | newArray {t : Syn .typeName} {x : Syn .expr} {τ σ : STy} :
      t.ty Γ.env Γ.scope .memory = Option.some τ → τ.newable = true → Typed Γ x σ → σ.isIndex = true →
      Typed Γ (.call (.new t) (.positional (.cons x .nil))) τ

inductive TypedArgs (Γ : Ctx) : Syn (.list .expr) → List STy → Type where
  | nil : TypedArgs Γ .nil []
  | cons {e : Syn .expr} {es : Syn (.list .expr)} {τ : STy} {τs : List STy} :
      Typed Γ e τ → TypedArgs Γ es τs → TypedArgs Γ (.cons e es) (τ :: τs)

inductive TypedSlots (Γ : Ctx) : Syn (.list (.opt .expr)) → List STy → Type where
  | nil : TypedSlots Γ .nil []
  | cons {e : Syn .expr} {es : Syn (.list (.opt .expr))} {τ : STy} {τs : List STy} :
      Typed Γ e τ → TypedSlots Γ es τs → TypedSlots Γ (.cons (.some e) es) (τ :: τs)

inductive LVal (Γ : Ctx) : Syn .expr → STy → Type where
  | loc {x : String} {i : Nat} {τ : STy} : Γ.resolve x = Option.some (.loc i) →
      Γ.tys[i]? = Option.some τ → LVal Γ (.ident x) τ
  | state {x : String} {d : Decl} {τ : STy} : Γ.resolve x = Option.some (.decls [d]) →
      d.varTy Γ.env = Option.some τ → d.mutable = true → LVal Γ (.ident x) τ
  | paren {e : Syn .expr} {τ : STy} : LVal Γ e τ → LVal Γ (.tuple (.some e) .nil) τ
  | indexArray {a i : Syn .expr} {l : DataLoc} {τ σ : STy} {n : Option Nat} :
      Typed Γ a (.array l τ n) → l ≠ .calldata → Typed Γ i σ → σ.isIndex = true →
      inBounds σ n = true → LVal Γ (.index a (.some i)) τ
  | indexMapping {a i : Syn .expr} {τk τv σ : STy} : Typed Γ a (.mapping τk τv) → Typed Γ i σ →
      σ.implicit Γ.isBase Γ.mapFree τk = true → LVal Γ (.index a (.some i)) τv
  | indexBytes {a i : Syn .expr} {l : DataLoc} {σ : STy} : Typed Γ a (.bytes l) → l ≠ .calldata →
      Typed Γ i σ → σ.isIndex = true → LVal Γ (.index a (.some i)) (.fixedBytes 1 (by decide))
  | member {a : Syn .expr} {x : String} {l : DataLoc} {dn : DeclName} {i : Nat} {τ : STy} :
      Typed Γ a (.struct l dn) → l ≠ .calldata → Γ.env.fieldAt dn l x = Option.some (i, τ) →
      LVal Γ (.member a x) τ

end

def HasType (Γ : Ctx) (e : Syn .expr) (τ : STy) : Prop := Nonempty (Typed Γ e τ)

end Solidity.Source
