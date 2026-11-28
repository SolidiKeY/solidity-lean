
namespace Solidity.Source

structure IdPath where
  head : String
  tail : List String := []
  deriving DecidableEq, Repr

structure FixDims where
  bits : Nat
  digits : Nat
  valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256 ∧ digits ≤ 80
  deriving DecidableEq, Repr

inductive Elem where
  | address
  | addressPayable
  | bool
  | string
  | bytes
  | int (signed : Bool) (bits : Nat) (h : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
  | fixedBytes (n : Nat) (h : 1 ≤ n ∧ n ≤ 32)
  | fixed (signed : Bool) (dims : Option FixDims)
  deriving DecidableEq, Repr

inductive Visibility where
  | internal | external | priv | pub
  deriving DecidableEq, Repr

inductive Mutability where
  | pure | view | payable
  deriving DecidableEq, Repr

inductive CtorVis where
  | internal | pub
  deriving DecidableEq, Repr

inductive StateVis where
  | pub | priv | internal
  deriving DecidableEq, Repr

inductive Constness where
  | constant | immutable
  deriving DecidableEq, Repr

inductive DataLoc where
  | memory | storage | calldata
  deriving DecidableEq, Repr

inductive FnName where
  | ident (name : String)
  | fallback
  | receive
  deriving DecidableEq, Repr

inductive UserOp where
  | bitAnd | bitNot | bitOr | bitXor | add | div | mod | mul | sub
  | eq | gt | ge | lt | le | ne
  deriving DecidableEq, Repr

inductive Denom where
  | wei | gwei | ether | seconds | minutes | hours | days | weeks | years
  deriving DecidableEq, Repr

inductive NumLit where
  | dec (mantissa fracDigits : Nat) (exp : Int)
  | hex (digits : List (Fin 16)) (checksummed : Bool)
  deriving DecidableEq, Repr

inductive Lit where
  | str (bytes : List UInt8)
  | hexStr (bytes : List UInt8)
  | unicodeStr (bytes : List UInt8)
  | bool (b : Bool)
  | num (n : NumLit)
  deriving DecidableEq, Repr

inductive PrefixOp where
  | inc | dec | not | bitNot | delete | neg
  deriving DecidableEq, Repr

inductive SuffixOp where
  | inc | dec
  deriving DecidableEq, Repr

inductive MulOp where
  | mul | div | mod
  deriving DecidableEq, Repr

inductive AddOp where
  | add | sub
  deriving DecidableEq, Repr

inductive ShiftOp where
  | shl | sar | shr
  deriving DecidableEq, Repr

inductive OrderOp where
  | lt | gt | le | ge
  deriving DecidableEq, Repr

inductive EqOp where
  | eq | ne
  deriving DecidableEq, Repr

inductive AssignOp where
  | assign | bitOr | bitXor | bitAnd | shl | sar | shr | add | sub | mul | div | mod
  deriving DecidableEq, Repr

inductive MapKey where
  | elem (e : Elem) (h : e ≠ .addressPayable)
  | path (p : IdPath)
  deriving DecidableEq, Repr

inductive YulLit where
  | dec (n : Nat)
  | hex (n : Nat)
  | str (bytes : List UInt8)
  | hexStr (bytes : List UInt8)
  | bool (b : Bool)
  deriving DecidableEq, Repr

structure SCtx where
  loop : Bool
  unchecked : Bool
  deriving DecidableEq, Repr

def SCtx.body : SCtx := ⟨false, false⟩

inductive Cat where
  | unit
  | top
  | importAlias
  | part (top : Bool)
  | inherit
  | callArgs
  | namedArg
  | modInv
  | param
  | structMember
  | eventParam
  | errorParam
  | usingAlias
  | using
  | fallbackSig
  | typeName
  | varDecl
  | expr
  | simple
  | stmt (k : SCtx)
  | item (k : SCtx)
  | block (k : SCtx)
  | catchClause (k : SCtx)
  | yulStmt
  | yulExpr
  | yulCase
  | list (c : Cat)
  | opt (c : Cat)
  deriving DecidableEq, Repr

inductive Syn : Cat → Type where
  | nil {c : Cat} : Syn (.list c)
  | cons {c : Cat} : Syn c → Syn (.list c) → Syn (.list c)
  | none {c : Cat} : Syn (.opt c)
  | some {c : Cat} : Syn c → Syn (.opt c)
  | unit : Syn (.list .top) → Syn .unit
  | pragma (words : List String) : Syn .top
  | importPath (path : String) (alias : Option String) : Syn .top
  | importSymbols : Syn .importAlias → Syn (.list .importAlias) → (path : String) → Syn .top
  | importStar (alias path : String) : Syn .top
  | importAlias (symbol : String) (alias : Option String) : Syn .importAlias
  | contract (abstract : Bool) (name : String) : Syn (.opt .expr) → Syn (.list .inherit) →
      Syn (.list (.part false)) → Syn .top
  | interface (name : String) : Syn (.list .inherit) → Syn (.list (.part false)) → Syn .top
  | library (name : String) : Syn (.list (.part false)) → Syn .top
  | topPart : Syn (.part true) → Syn .top
  | inherit (base : IdPath) : Syn (.opt .callArgs) → Syn .inherit
  | constructor : Syn (.list .param) → Syn (.list .modInv) → (payable : Bool) →
      (vis : Option CtorVis) → Syn (.block .body) → Syn (.part false)
  | function {t : Bool} (name : FnName) : Syn (.list .param) → (vis : Option Visibility) →
      (mutability : Option Mutability) → Syn (.list .modInv) → (virtual : Bool) →
      (override : Option (List IdPath)) → (returns : Syn (.list .param)) →
      Syn (.opt (.block .body)) → Syn (.part t)
  | modifier (name : String) : Syn (.opt (.list .param)) → (virtual : Bool) →
      (override : Option (List IdPath)) → Syn (.opt (.block .body)) → Syn (.part false)
  | fallback : Syn .fallbackSig → (external : Bool) → (mutability : Option Mutability) →
      Syn (.list .modInv) → (virtual : Bool) → (override : Option (List IdPath)) →
      Syn (.opt (.block .body)) → Syn (.part false)
  | fbNoParams : Syn .fallbackSig
  | fbParams : Syn .param → Syn (.list .param) → (returns : Syn (.list .param)) → Syn .fallbackSig
  | receive (external : Bool) (payable : Bool) : Syn (.list .modInv) → (virtual : Bool) →
      (override : Option (List IdPath)) → Syn (.opt (.block .body)) → Syn (.part false)
  | struct {t : Bool} (name : String) : Syn .structMember → Syn (.list .structMember) → Syn (.part t)
  | structMember : Syn .typeName → (name : String) → Syn .structMember
  | enum {t : Bool} (name : String) (first : String) (rest : List String) : Syn (.part t)
  | udvt {t : Bool} (name : String) (underlying : Elem) : Syn (.part t)
  | stateVar : Syn .typeName → (vis : Option StateVis) → (const : Option Constness) →
      (override : Option (List IdPath)) → (transient : Bool) → (name : String) →
      Syn (.opt .expr) → Syn (.part false)
  | constant : Syn .typeName → (name : String) → Syn .expr → Syn (.part true)
  | event {t : Bool} (name : String) : Syn (.list .eventParam) → (anonymous : Bool) → Syn (.part t)
  | eventParam : Syn .typeName → (indexed : Bool) → (name : Option String) → Syn .eventParam
  | error {t : Bool} (name : String) : Syn (.list .errorParam) → Syn (.part t)
  | errorParam : Syn .typeName → (name : Option String) → Syn .errorParam
  | usingPart {t : Bool} : Syn .using → Syn (.part t)
  | usingPath (lib : IdPath) : Syn (.opt .typeName) → (global : Bool) → Syn .using
  | usingAliases : Syn .usingAlias → Syn (.list .usingAlias) → Syn (.opt .typeName) →
      (global : Bool) → Syn .using
  | usingAlias (fn : IdPath) (op : Option UserOp) : Syn .usingAlias
  | positional : Syn (.list .expr) → Syn .callArgs
  | named : Syn (.list .namedArg) → Syn .callArgs
  | namedArg (name : String) : Syn .expr → Syn .namedArg
  | modInv (name : IdPath) : Syn (.opt .callArgs) → Syn .modInv
  | param : Syn .typeName → (loc : Option DataLoc) → (name : Option String) → Syn .param
  | elem (e : Elem) : Syn .typeName
  | fnType : Syn (.list .param) → (vis : Option Visibility) → (mutability : Option Mutability) →
      (returns : Syn (.list .param)) → Syn .typeName
  | mapping (key : MapKey) (keyName : Option String) : Syn .typeName →
      (valueName : Option String) → Syn .typeName
  | userType (path : IdPath) : Syn .typeName
  | array : Syn .typeName → Syn (.opt .expr) → Syn .typeName
  | varDecl : Syn .typeName → (loc : Option DataLoc) → (name : String) → Syn .varDecl
  | index : Syn .expr → Syn (.opt .expr) → Syn .expr
  | slice : Syn .expr → Syn (.opt .expr) → Syn (.opt .expr) → Syn .expr
  | member : Syn .expr → (name : String) → Syn .expr
  | callOptions : Syn .expr → Syn .namedArg → Syn (.list .namedArg) → Syn .expr
  | call : Syn .expr → Syn .callArgs → Syn .expr
  | payableConv : Syn .callArgs → Syn .expr
  | metaType : Syn .typeName → Syn .expr
  | unaryPrefix (op : PrefixOp) : Syn .expr → Syn .expr
  | unarySuffix (op : SuffixOp) : Syn .expr → Syn .expr
  | exp : Syn .expr → Syn .expr → Syn .expr
  | mulDivMod (op : MulOp) : Syn .expr → Syn .expr → Syn .expr
  | addSub (op : AddOp) : Syn .expr → Syn .expr → Syn .expr
  | shift (op : ShiftOp) : Syn .expr → Syn .expr → Syn .expr
  | bitAnd : Syn .expr → Syn .expr → Syn .expr
  | bitXor : Syn .expr → Syn .expr → Syn .expr
  | bitOr : Syn .expr → Syn .expr → Syn .expr
  | order (op : OrderOp) : Syn .expr → Syn .expr → Syn .expr
  | equality (op : EqOp) : Syn .expr → Syn .expr → Syn .expr
  | and : Syn .expr → Syn .expr → Syn .expr
  | or : Syn .expr → Syn .expr → Syn .expr
  | cond : Syn .expr → Syn .expr → Syn .expr → Syn .expr
  | assign (op : AssignOp) : Syn .expr → Syn .expr → Syn .expr
  | new : Syn .typeName → Syn .expr
  | tuple : Syn (.opt .expr) → Syn (.list (.opt .expr)) → Syn .expr
  | inlineArray : Syn .expr → Syn (.list .expr) → Syn .expr
  | ident (name : String) : Syn .expr
  | lit (l : Lit) : Syn .expr
  | litUnit (n : NumLit) (u : Denom) : Syn .expr
  | elemType (e : Elem) (h : e ≠ .addressPayable) : Syn .expr
  | declVar : Syn .varDecl → Syn (.opt .expr) → Syn .simple
  | declTuple (holes : Nat) : Syn .varDecl → Syn (.list (.opt .varDecl)) → Syn .expr → Syn .simple
  | exprStmt : Syn .expr → Syn .simple
  | blockStmt {k : SCtx} : Syn (.block k) → Syn (.stmt k)
  | simpleStmt {k : SCtx} : Syn .simple → Syn (.stmt k)
  | ifStmt {k : SCtx} : Syn .expr → Syn (.stmt k) → Syn (.opt (.stmt k)) → Syn (.stmt k)
  | forStmt {l u : Bool} : Syn (.opt .simple) → Syn (.opt .expr) → Syn (.opt .expr) →
      Syn (.stmt ⟨true, u⟩) → Syn (.stmt ⟨l, u⟩)
  | whileStmt {l u : Bool} : Syn .expr → Syn (.stmt ⟨true, u⟩) → Syn (.stmt ⟨l, u⟩)
  | doWhile {l u : Bool} : Syn (.stmt ⟨true, u⟩) → Syn .expr → Syn (.stmt ⟨l, u⟩)
  | continueStmt {u : Bool} : Syn (.stmt ⟨true, u⟩)
  | breakStmt {u : Bool} : Syn (.stmt ⟨true, u⟩)
  | tryStmt {k : SCtx} : Syn .expr → (returns : Syn (.list .param)) → Syn (.block k) →
      Syn (.catchClause k) → Syn (.list (.catchClause k)) → Syn (.stmt k)
  | catchPlain {k : SCtx} : Syn (.block k) → Syn (.catchClause k)
  | catchSig {k : SCtx} (name : Option String) : Syn .param → Syn (.list .param) →
      Syn (.block k) → Syn (.catchClause k)
  | returnStmt {k : SCtx} : Syn (.opt .expr) → Syn (.stmt k)
  | emit {k : SCtx} : Syn .expr → Syn .callArgs → Syn (.stmt k)
  | revert {k : SCtx} : Syn .expr → Syn .callArgs → Syn (.stmt k)
  | assembly {k : SCtx} (evmasm : Bool) (flags : List String) : Syn (.list .yulStmt) → Syn (.stmt k)
  | block {k : SCtx} : Syn (.list (.item k)) → Syn (.block k)
  | stmtItem {k : SCtx} : Syn (.stmt k) → Syn (.item k)
  | uncheckedItem {l : Bool} : Syn (.block ⟨l, true⟩) → Syn (.item ⟨l, false⟩)
  | yulBlock : Syn (.list .yulStmt) → Syn .yulStmt
  | yulLet (first : String) (rest : List String) : Syn (.opt .yulExpr) → Syn .yulStmt
  | yulAssign (first : List String) (rest : List (List String)) : Syn .yulExpr → Syn .yulStmt
  | yulExprStmt : Syn .yulExpr → Syn .yulStmt
  | yulIf : Syn .yulExpr → Syn (.list .yulStmt) → Syn .yulStmt
  | yulFor : Syn (.list .yulStmt) → Syn .yulExpr → Syn (.list .yulStmt) → Syn (.list .yulStmt) →
      Syn .yulStmt
  | yulSwitch : Syn .yulExpr → Syn (.list .yulCase) → Syn (.opt (.list .yulStmt)) → Syn .yulStmt
  | yulCase (l : YulLit) : Syn (.list .yulStmt) → Syn .yulCase
  | yulLeave : Syn .yulStmt
  | yulBreak : Syn .yulStmt
  | yulContinue : Syn .yulStmt
  | yulFun (name : String) (args rets : List String) : Syn (.list .yulStmt) → Syn .yulStmt
  | yulPath (head : String) (tail : List String) : Syn .yulExpr
  | yulCall (fn : String) : Syn (.list .yulExpr) → Syn .yulExpr
  | yulLit (l : YulLit) : Syn .yulExpr

end Solidity.Source
