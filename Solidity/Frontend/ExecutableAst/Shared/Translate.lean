import Solidity.Frontend.ExecutableAst.Shared.Boundary
import Solidity.Syntax.Elab.Context
import Solidity.Frontend.SolcJson.Contract

/-! # Existing executable AST translation

Extracted from Tools.DirectRuntime at the frozen dispatch base. Recursive
one-step functions accept explicit readers for owned extension modules.
Narrow locals retain their source spelling. The executable reader opts into
marked parameters and state roots for specified functions.
This module depends on neither Frontend.Import nor Frontend.Testing.
Producer migration and parity are separate required gates.
-/
namespace Solidity.Frontend.ExecutableAst.Shared
open Lean Solidity.Frontend

def field (j : Json) (s : String) : Except String Json := j.getObjVal? s
def str (j : Json) (s : String) : Except String String := j.getObjValAs? String s
def arr (j : Json) (s : String) : Except String (Array Json) := j.getObjValAs? (Array Json) s
def arrDefault (j : Json) (s : String) : Except String (Array Json) :=
  match j.getObjVal? s with | .error _ => pure #[] | .ok v => v.getArr?
def node (j : Json) : Except String String := str j "nodeType"
def optional (j : Json) (s : String) : Option Json :=
  match j.getObjVal? s with | .ok .null => none | .ok v => some v | _ => none
def prim (j : Json) : Except String Ty := do
  let t ← str (← field j "typeDescriptions") "typeString"
  match t with
  | "uint256" => return .prim .uint
  | "int256" => return .prim .int
  | "bool" => return .prim .bool
  | _ => throw s!"compact verifier: unsupported type {t}"

/-- Shape gate for primitive expression leaves in local tuples. Width semantics
remain with each declaration's retained RawTy spelling and existing elaboration.
Parameter decoding deliberately keeps `prim`, since Ty alone erases width. -/
def localPrim (j : Json) : Except String Ty := do
  let spelling ← str (← field j "typeDescriptions") "typeString"
  if let some (p, _) := narrowTy? spelling then return .prim p
  if (bytesTy? spelling).isSome || spelling == "address" then return .prim .uint
  prim j

def typeNameStep (read : Json → Except String (Ty × RawTy)) (j : Json) : Except String (Ty × RawTy) := do
  match ← node j with
  | "ElementaryTypeName" =>
    let name ← str j "name"
    let p ← match name with
      | "uint" | "uint256" => pure PrimTy.uint
      | "int" | "int256" => pure PrimTy.int
      | "bool" => pure PrimTy.bool
      | _ => throw s!"compact verifier: unsupported type {name}"
    return (.prim p, .named p.toStr)
  | "ArrayTypeName" =>
    let (t, raw) ← read (← field j "baseType")
    if let some len := optional j "length" then
      let some n := (constVal len).bind Q.int? | throw "array length"
      unless n ≥ 0 do throw "negative array length"
      return (.fixed t n.toNat, .fixed raw n.toNat)
    return (.array t, .array raw)
  | "Mapping" =>
    let (.prim k, rk) ← read (← field j "keyType") | throw "mapping key"
    let (v, rv) ← read (← field j "valueType")
    return (.mapping k v, .mapping rk rv)
  | _ => throw "compact verifier: unsupported type declaration"

partial def typeName (j : Json) : Except String (Ty × RawTy) :=
  typeNameStep typeName j

/-- A primitive local retains its source narrow spelling for the existing
width-aware declaration elaborator. Parameters and state roots still use their
original readers: returning only `Ty` there would discard width metadata. -/
def localTypeName (j : Json) : Except String (Ty × RawTy) :=
  match node j with
  | .error e => .error e
  | .ok kind =>
    if kind == "ElementaryTypeName" then
      match str j "name" with
      | .error e => .error e
      | .ok name =>
        match narrowTy? name with
        | some (p, _) => .ok (.prim p, .named name)
        | none =>
          match bytesTy? name with
          | some _ => .ok (.prim .uint, .named name)
          | none => typeName j
    else typeName j

/-- Every canonical narrow local keeps its exact spelling; this is a decoder
fact, not an adequacy theorem for compiler expressions or intrinsic programs. -/
theorem localTypeName_of_narrow (j : Json) (name : String) (p : PrimTy) (width : Nat)
    (hkind : node j = .ok "ElementaryTypeName") (hname : str j "name" = .ok name)
    (hwidth : narrowTy? name = some (p, width)) :
    localTypeName j = .ok (.prim p, .named name) := by
  simp only [localTypeName, hkind, beq_self_eq_true, ↓reduceIte, hname, hwidth]

/-- Canonical fixed-byte locals retain their exact marker-bearing spelling.
This general decoder fact is not an AST/source or intrinsic adequacy theorem. -/
theorem localTypeName_of_fixedBytes (j : Json) (name : String) (size : Nat)
    (hkind : node j = .ok "ElementaryTypeName") (hname : str j "name" = .ok name)
    (hnarrow : narrowTy? name = none) (hbytes : bytesTy? name = some size) :
    localTypeName j = .ok (.prim .uint, .named name) := by
  simp only [localTypeName, hkind, beq_self_eq_true, ↓reduceIte, hname, hnarrow, hbytes]

/-- One local-type dispatch: explicitly nonpayable addresses retain their marker;
other shapes use the existing narrow/fixed-byte local reader. This is a shape
choice, not retrying a failed translation. Missing/payable metadata stays refused. -/
def localValueTypeName (j : Json) : Except String (Ty × RawTy) :=
  if (node j).toOption == some "ElementaryTypeName" &&
      (str j "name").toOption == some "address" then
    if (str j "stateMutability").toOption == some "nonpayable" then
      .ok (.prim .uint, .named "address")
    else typeName j
  else localTypeName j

/-- Explicit nonpayable address metadata retains its exact marker-bearing spelling.
This general decoder equation is not a source/ABI adequacy theorem. -/
theorem localValueTypeName_of_address (j : Json)
    (hkind : node j = .ok "ElementaryTypeName") (hname : str j "name" = .ok "address")
    (hmut : str j "stateMutability" = .ok "nonpayable") :
    localValueTypeName j = .ok (.prim .uint, .named "address") := by
  simp only [localValueTypeName, hkind, hname, hmut, Except.toOption,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]

/-- Guards existing environment reads against ordinary member/name confusion.
Only compiler magic roots with negative builtin identity and the expected result
spelling use the existing EnvKey map. Other members stay on the field path.
This metadata decoder is not a source/environment adequacy certificate. -/
def environmentMember? (base : Json) (member resultType : String) : Option EnvKey := do
  if (node base).toOption != some "Identifier" then none else do
  let root ← (str base "name").toOption
  let key ← EnvKey.ofParts root member
  let expectedMagic ← match root with
    | "msg" => some "t_magic_message"
    | "block" => some "t_magic_block"
    | _ => none
  let metadata ← (field base "typeDescriptions").toOption
  if (str metadata "typeIdentifier").toOption != some expectedMagic then none else do
  if !(J.ref? base).any (· < 0) then none else do
  let expectedType := match key with | .msgSender => "address" | _ => "uint256"
  if resultType != expectedType then none else some key

/-- One shared inversion of every successful environment decode: existing map
entry, negative builtin reference and selected result spelling. This guards
metadata/type confusion, not compiler identity or source/world adequacy. -/
theorem environmentMember?_guards (base : Json) (member resultType : String)
    (key : EnvKey) (success : environmentMember? base member resultType = some key) :
    (∃ root : String, (str base "name").toOption = some root ∧
      EnvKey.ofParts root member = some key) ∧ (J.ref? base).any (· < 0) = true ∧
      resultType = (fun selected : EnvKey =>
        match selected with | .msgSender => "address" | _ => "uint256") key := by
  unfold environmentMember? at success
  split at success
  next => cases success
  next =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at success
    rcases success with ⟨root, hroot, mapped, hmap, success⟩
    split at success <;>
      simp only [Option.bind_some, Option.bind_none, Option.bind_eq_some_iff] at success
    all_goals try contradiction
    all_goals
      rcases success with ⟨metadata, hmetadata, success⟩
      split at success
      next => cases success
      next =>
        split at success
        next => cases success
        next notnegative =>
          let expectedType : EnvKey → String := fun selected =>
            match selected with | .msgSender => "address" | _ => "uint256"
          by_cases hresult : (resultType != expectedType mapped) = true
          · rw [if_pos hresult] at success
            cases success
          · rw [if_neg hresult] at success
            have same : mapped = key := Option.some.inj success
            subst mapped
            have validType : resultType = expectedType key := by
              simpa only [bne_iff_ne, Decidable.not_not] using hresult
            refine ⟨⟨_, hroot, hmap⟩, ?_, validType⟩
            cases hn : (J.ref? base).any (· < 0) with
            | false => exact False.elim (notnegative (by rw [hn]; rfl))
            | true => rfl

/-- A successful environment decoder selects an existing EnvKey map entry and
has a negative builtin reference. This general guard inversion is not compiler
identity authentication or a source/world adequacy theorem. -/
theorem environmentMember?_guard (base : Json) (member resultType : String)
    (key : EnvKey) (success : environmentMember? base member resultType = some key) :
    (∃ root : String, (str base "name").toOption = some root ∧
      EnvKey.ofParts root member = some key) ∧ (J.ref? base).any (· < 0) = true := by
  let guards := environmentMember?_guards base member resultType key success
  exact ⟨guards.1, guards.2.1⟩

/-- All explicit builtin metadata guards suffice for the existing decoder. This
construction theorem guards accidental refusal of valid metadata; it does not
authenticate compiler identities or establish source/world adequacy. -/
theorem environmentMember?_of_metadata (base metadata : Json)
    (root member magic resultType : String) (key : EnvKey)
    (hkind : (node base).toOption = some "Identifier")
    (hroot : (str base "name").toOption = some root)
    (hkey : EnvKey.ofParts root member = some key)
    (hmagic : (fun name : String => match name with
      | "msg" => some "t_magic_message"
      | "block" => some "t_magic_block"
      | _ => none) root = some magic)
    (hmetadata : (field base "typeDescriptions").toOption = some metadata)
    (hidentifier : (str metadata "typeIdentifier").toOption = some magic)
    (href : (J.ref? base).any (· < 0) = true)
    (htype : resultType = (fun selected : EnvKey =>
      match selected with | .msgSender => "address" | _ => "uint256") key) :
    environmentMember? base member resultType = some key := by
  dsimp only at hmagic
  split at hmagic <;> simp only [Option.some.injEq, reduceCtorEq] at hmagic
  all_goals try contradiction
  all_goals subst magic
  all_goals
    simp only [environmentMember?, hkind, hroot, hkey, hmetadata, hidentifier,
      href, htype, Option.bind_eq_bind, Option.bind_some, bne_self_eq_false,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte]

/-- Successful environment decoding enforces the selected key's result type.
This invariant guards metadata/result-type confusion for arbitrary JSON inputs;
it is not a compiler type-soundness or source/world adequacy theorem. -/
theorem environmentMember?_resultType (base : Json) (member resultType : String)
    (key : EnvKey) (success : environmentMember? base member resultType = some key) :
    resultType = (fun selected : EnvKey =>
      match selected with | .msgSender => "address" | _ => "uint256") key := by
  exact (environmentMember?_guards base member resultType key success).2.2

def expressionStep (read : Json → Except String RawExpr) (j : Json) : Except String RawExpr := do
  let kind ← node j
  let type := ((j.getObjVal? "typeDescriptions").toOption.bind fun d => (d.getObjValAs? String "typeString").toOption).getD ""
  if kind != "Literal" && type.isEmpty then throw "missing expression type"
  if constTy j then
    let some n := (constVal j).bind Q.int? | throw "nonintegral compiler constant"
    return if n < 0 then .unop .neg (.num n.natAbs) else .num n.toNat
  match kind with
  | "Literal" =>
    match ← str j "kind" with
    | "bool" => return .bool ((← str j "value") == "true")
    | "number" =>
      -- Constant expressions, units and nondecimal spelling use the full reader.
      if (optional j "subdenomination").isSome then throw "literal units"
      let s ← str j "value"
      let some n := s.toNat? | throw "nondecimal literal"
      return .num n
    | _ => throw "literal kind"
  | "FunctionCall" =>
    let fn ← field j "expression"
    unless J.str? j "kind" == some "typeConversion" &&
        J.kind fn == "ElementaryTypeNameExpression" && J.tyStr fn == "type(address)" &&
        J.tyStr j == "address" && J.str? ((J.opt fn "typeName").getD .null) "name" == some "address" do
      throw "compact verifier: unsupported expression"
    let [a] := (← arr j "arguments").toList | throw "address conversion arity"
    unless J.kind a == "Literal" && constTy a do throw "address conversion needs a literal"
    let some n := (constVal a).bind Q.int? | throw "noninteger address literal"
    unless 0 ≤ n && n < (2 : Int) ^ 160 do throw "out-of-range address literal"
    return .call "address" [← read a]
  | "Identifier" => return .name (← str j "name")
  | "IndexAccess" =>
    let base ← read (← field j "baseExpression")
    let key ← read (← field j "indexExpression")
    return .index base key
  | "MemberAccess" =>
    let base ← field j "expression"
    let decoded ← read base
    let member ← str j "memberName"
    if let some key := environmentMember? base member type then return .env key
    return .field decoded member
  | "BinaryOperation" =>
    let some op := BinOp.ofSym? (← str j "operator") | throw "binary operator"
    return .binop op (← read (← field j "leftExpression")) (← read (← field j "rightExpression"))
  | "UnaryOperation" =>
    let op ← match ← str j "operator" with
      | "-" => pure UnOp.neg | "!" => pure UnOp.not | "~" => pure UnOp.bnot
      | _ => throw "unary operator"
    return .unop op (← read (← field j "subExpression"))
  | "Conditional" =>
    let c ← read (← field j "condition")
    let a ← read (← field j "trueExpression")
    let b ← read (← field j "falseExpression")
    return .ternary c a b
  | _ => throw "compact verifier: unsupported expression"

partial def expression (j : Json) : Except String RawExpr :=
  expressionStep expression j

def tokens (s : String) : Except String (List String) := do
  let original := specTokens s
  let raw := original.flatMap fun token =>
    if token.contains '.' then String.intercalate " . " (token.splitOn ".") |>.splitOn " " else [token]
  if (original.zip original.tail).any (fun (a,b) =>
      (a == "\\" && b.toList.any Char.isWhitespace) ||
      (a.endsWith "." && b.toList.any Char.isWhitespace) ||
      (a.toList.any Char.isWhitespace && b.startsWith ".") ||
      ["--", "/-", "-/"].contains (a ++ b)) then
    throw "specification whitespace or comment syntax uses the full parser"
  let rec merge : List String → List String
    | "<" :: "-" :: ">" :: rest => "<->" :: merge rest
    | a :: b :: rest => if ["==", "!=", "<=", ">=", "&&", "||", "**", "->"].contains (a ++ b)
      then (a ++ b) :: merge rest else a :: merge (b :: rest)
    | rest => rest
  return (merge raw).filter (fun t => !(t.toList.all Char.isWhitespace))

def precedence : String → Nat
  | "||" => 1 | "&&" => 2 | "==" | "!=" => 3
  | "<" | ">" | "<=" | ">=" => 4
  | "+" | "-" => 5 | "*" | "/" | "%" => 6 | _ => 0

private def specIdentifier (s : String) : Bool :=
  !["net", "address", "true", "false"].contains s &&
    s.toList.head?.any (fun c => c.isAlpha || c == '_') &&
    s.toList.all (fun c => c.isAlphanum || c == '_')

partial def specExpr (min : Nat) (ts : List String) : Except String (SpecExpr × List String) := do
  let (left, rest) ← atom ts
  loop left rest none
where
  atom : List String → Except String (SpecExpr × List String)
    | [] => throw "empty specification"
    | "net" :: "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      let ")" :: tail := rest | throw "specification call parenthesis"
      return (.net e, tail)
    | "address" :: "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      let ")" :: tail := rest | throw "address parenthesis"
      return (e, tail)
    | "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      match rest with | ")" :: tail => return (e, tail) | _ => throw "specification parenthesis"
    | "\\" :: "result" :: rest => return (.result, rest)
    | "\\" :: "old" :: "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      match rest with | ")" :: tail => return (.old e, tail) | _ => throw "old parenthesis"
    | "\\" :: q :: ty :: name :: ";" :: rest => do
      unless q == "forall" || q == "exists" do throw "unsupported quantifier"
      unless specIdentifier name do throw "invalid quantifier binder"
      let some p := PrimTy.ofName? ty | throw "quantifier type"
      let (body, tail) ← specExpr 0 rest
      return (if q == "forall" then .all p name body else .ex p name body, tail)
    | "!" :: rest => do let (e, rest) ← specExpr 7 rest; return (.unop .not e, rest)
    | "-" :: rest => do let (e, rest) ← specExpr 7 rest; return (.unop .neg e, rest)
    | "true" :: rest => return (.bool true, rest)
    | "false" :: rest => return (.bool false, rest)
    | s :: rest =>
      if let some n := s.toNat? then return (.num n, rest)
      else if specIdentifier s then return (.name s, rest)
      else throw s!"unsupported specification token {s}"
  loop (left : SpecExpr) (ts : List String) (previous : Option Nat) : Except String (SpecExpr × List String) := do
    match ts with
    | "[" :: rest =>
      let (key, tail) ← specExpr 0 rest
      let "]" :: tail := tail | throw "specification index"
      loop (.index left key) tail previous
    | "." :: name :: rest =>
      unless specIdentifier name do throw "invalid specification member"
      loop (.field left name) rest previous
    | "<->" :: rest =>
      if min > 0 then return (left, ts)
      let (right, tail) ← specExpr 1 rest
      loop (.iff left right) tail none
    | "->" :: rest =>
      if min > 1 then return (left, ts)
      let (right, tail) ← specExpr 1 rest
      loop (.imp left right) tail none
    | op :: rest =>
      let p := precedence op
      if p < min || p == 0 then return (left, ts)
      if (p == 3 || p == 4) && previous == some p then throw "nonassociative comparison"
      let some b := BinOp.ofSym? op | throw "specification operator"
      let (right, rest) ← specExpr (p + 1) rest
      loop (.binop b left right) rest (some p)
    | [] => return (left, [])

def specification (j : Json) : Except String FunSpec := do
  let mut out : FunSpec := {}
  for clause in ← keyClauses (docText j) do
    if clause.kind == "box" then continue
    if ledgerAssignable clause then throw "assignable ledger location outside storage frame"
    unless clause.kind == "requires" || clause.kind == "ensures" do throw "specification directive"
    let (e, rest) ← specExpr 0 (← tokens clause.text)
    unless rest.isEmpty do throw "unsupported specification suffix"
    if clause.kind == "requires" then out := { out with requires := out.requires ++ [e] }
    else out := { out with ensures := out.ensures ++ [e] }
  return out

partial def rawSpec : SpecExpr → Except String RawExpr
  | .num n => pure (.num n)
  | .bool b => pure (.bool b)
  | .name n => pure (.name n)
  | .field e f => return .field (← rawSpec e) f
  | .index e k => return .index (← rawSpec e) (← rawSpec k)
  | .binop op a b => return .binop op (← rawSpec a) (← rawSpec b)
  | .unop op a => return .unop op (← rawSpec a)
  | _ => throw "unsupported loop expression"

partial def rawInvariant : SpecExpr → Except String RawInv
  | .all p n e => return .all p n (← rawInvariant e)
  | .imp a b => return .imp (← rawSpec a) (← rawSpec b)
  | e => return .expr (← rawSpec e)

def loopSpec (j : Json) : Except String RawLoopSpec := do
  let mut spec : RawLoopSpec := {}
  for annotation in ← arrDefault j "loopSpec" do
    let text ← annotation.getStr?
    let ts ← tokens text
    match ts with
    | "invariant" :: rest =>
      let (e, tail) ← specExpr 0 rest
      unless tail.isEmpty do throw "loop invariant suffix"
      spec := { spec with qinv := spec.qinv ++ [← rawInvariant e] }
    | "decreases" :: rest =>
      if spec.dec.isSome then throw "duplicate loop decreases"
      let (e, tail) ← specExpr 0 rest
      unless tail.isEmpty do throw "loop decreases suffix"
      spec := { spec with dec := some (← rawSpec e) }
    | "unwind" :: [n] =>
      let some bound := n.toNat? | throw "loop unwind bound"
      if spec.unwind.isSome then throw "duplicate loop unwind"
      spec := { spec with unwind := bound }
    | _ => throw "loop annotation"
  return spec

def statementsStep
    (readExpr : Json → Except String RawExpr)
    (readStmts : Json → Except String (List RawStmt))
    (readType : Json → Except String (Ty × RawTy)) (j : Json) : Except String (List RawStmt) := do
  match ← node j with
  | "Block" => return [.block (← (← arr j "statements").toList.mapM readStmts).flatten]
  | "UncheckedBlock" =>
    let body ← (← arr j "statements").toList.mapM readStmts
    return [.block [.unchecked body.flatten]]
  | "Return" => return [.ret (← (optional j "expression").mapM readExpr)]
  | "IfStatement" => return [.ite (← readExpr (← field j "condition"))
      (← readStmts (← field j "trueBody")) (← match optional j "falseBody" with
        | none => pure [] | some e => readStmts e)]
  | "VariableDeclarationStatement" =>
    let ds ← arr j "declarations"
    unless ds.size == 1 do throw "tuple declaration"
    let d := ds[0]!
    let (t, raw) ← readType (← field d "typeName")
    let .prim _ := t | throw "reference declaration"
    return [.decl raw (← str d "name") (← (optional j "initialValue").mapM readExpr)]
  | "WhileStatement" =>
    return [.whileLoop (← loopSpec j) (← readExpr (← field j "condition")) (← readStmts (← field j "body"))]
  | "ForStatement" =>
    return [.forLoop (← loopSpec j) ((← (optional j "initializationExpression").mapM readStmts).getD [])
      (← (optional j "condition").mapM readExpr)
      ((← (optional j "loopExpression").mapM readStmts).getD []) (← readStmts (← field j "body"))]
  | "Break" => return [.brk]
  | "Continue" => return [.cont]
  | "ExpressionStatement" =>
    let e ← field j "expression"
    match ← node e with
    | "Assignment" =>
      let l ← readExpr (← field e "leftHandSide")
      let r ← readExpr (← field e "rightHandSide")
      match ← str e "operator" with
      | "=" => return [.assign l r]
      | op =>
        let some b := BinOp.ofSym? (op.take (op.length - 1)) | throw "assignment operator"
        unless op.endsWith "=" && b.hasCompoundAssign do throw "assignment operator"
        return [.opAssign b l r]
    | "UnaryOperation" =>
      if (← str e "operator") == "delete" then return [.delete (← readExpr (← field e "subExpression"))]
      let op ← match ← str e "operator" with
        | "++" => pure IncDec.postInc | "--" => pure IncDec.postDec
        | _ => throw "statement unary operator"
      return [.incDec op (← readExpr (← field e "subExpression"))]
    | "FunctionCall" =>
      let fn ← field e "expression"
      if (← node fn) == "MemberAccess" then
        let name ← str fn "memberName"
        unless name == "push" || name == "pop" do throw "non-builtin member call"
        return [.call (.field (← readExpr (← field fn "expression")) name)
          (← (← arr e "arguments").toList.mapM readExpr)]
      unless (← node fn) == "Identifier" do throw "call receiver"
      let name ← str fn "name"
      let some identity := (fn.getObjValAs? Int "referencedDeclaration").toOption
        | throw "missing builtin declaration identity"
      if identity < 0 && name == "revert" then
        unless (← arr e "arguments").isEmpty do throw "revert with data"
        return [.revert]
      if identity > 0 && name != "assert" && name != "require" then
        throw s!"non-builtin call to {name}: direct runtime lacks callee context"
      unless identity < 0 && (name == "assert" || name == "require") do
        throw "non-builtin call"
      let args ← arr e "arguments"
      unless args.size == 1 do throw "call arguments"
      let condition ← readExpr args[0]!
      match ← str fn "name" with
      | "assert" => return [.assert condition]
      | "require" => return [.require condition]
      | _ => throw "function call"
    | _ => throw "expression statement"
  | _ => throw "compact verifier: unsupported statement"


partial def statements (j : Json) : Except String (List RawStmt) :=
  statementsStep expression statements localValueTypeName j

def params (j : Json) (returns : Bool) (fresh : String) : Except String (List (String × Ty)) := do
  (← arr j "parameters").toList.zipIdx.mapM fun (p, i) => do
    let n ← str p "name"
    if n.isEmpty && !returns then throw "unnamed parameter"
    return (if n.isEmpty then s!"{fresh}{i}" else n, ← prim p)

/-- Existing executable readers. Extensions capture resolved declaration tables
in these functions and route recursive children through the one-step APIs.
An error is final; it is never a signal to retry another translation path. -/
def reader : Reader := { typeName, expression, statements, params, specification }

/-- Address declarations must preserve their marker, including under mapping
keys and array elements. Keep the unmarked primitive reader unchanged. -/
private def addressType (j : Json) (key : Bool) : Except String (Ty × RawTy) := do
  let d ← field j "typeDescriptions"
  let payable := J.tyStr j == "address payable"
  -- solc omits mutability on mapping keys. Require the exact nonpayable
  -- compiler identity there. Both forms use Syntax.Contract's addressRows.
  let mutability := if payable then "payable" else "nonpayable"
  unless J.kind j == "ElementaryTypeName" && J.str? j "name" == some "address" &&
      (J.tyStr j == "address" || payable) &&
      J.str? d "typeIdentifier" == some (if payable then "t_address_payable" else "t_address") &&
      (J.str? j "stateMutability" == some mutability ||
        (key && !payable && !(field j "stateMutability").isOk)) do
    throw "inconsistent address type metadata"
  return (.prim .uint, .named "address")

private partial def specifiedType (j : Json) : Except String (Ty × RawTy) := do
  if J.kind j == "ElementaryTypeName" && J.str? j "name" == some "address" then
    return ← addressType j false
  if J.kind j == "Mapping" then
    let k ← field j "keyType"
    if J.str? k "name" == some "address" then
      let (_, raw) ← addressType k true
      let (v, rv) ← specifiedType (← field j "valueType")
      return (.mapping .uint v, .mapping raw rv)
  typeNameStep specifiedType j

private def specifiedParams (j : Json) (returns : Bool) (fresh : String) :
    Except String (List (String × Ty) × List (String × Nat)) := do
  let mut widths := []
  let mut ps : List (String × Ty) := []
  for (p, i) in (← arr j "parameters").toList.zipIdx do
    let n ← str p "name"
    if n.isEmpty && !returns then throw "unnamed parameter"
    let name := if n.isEmpty then s!"{fresh}{i}" else n
    if ["address", "address payable"].contains (J.tyStr p) then
      let t ← field p "typeName"
      let _ ← addressType t false
      unless J.tyStr p == J.tyStr t && (← field p "typeDescriptions") == (← field t "typeDescriptions") do
        throw "inconsistent address parameter"
      widths := widths ++ addressRows.map fun (path, w) => (name ++ path, w)
      ps := ps ++ [(name, .prim .uint)]
    else ps := ps ++ [(name, ← prim p)]
  return (ps, widths)

private def decodeDeclaration (read : Reader) (j : Json) (avoid : String) : Except String FunDecl := do
  unless (← str j "kind") == "function" && (← arrDefault j "modifiers").isEmpty do throw "constructor or modifiers"
  let spec ← read.specification j
  let mut fresh := "__solidity_direct_return_"
  while (avoid.splitOn fresh).length > 1 do fresh := fresh ++ "_"
  let decode := fun p ret =>
    -- Only the obligation builder sees both declaration and contract clauses.
    -- Keep address markers here and enforce the plain refusal at that boundary.
    if read.specifiedAddresses then
      specifiedParams p ret fresh
    else do pure (← read.params p ret fresh, [])
  let (ps, inputs) ← decode (← field j "parameters") false
  let (rs, outputs) ← decode (← field j "returnParameters") true
  let rawBody ← field j "body"
  unless (← node rawBody) == "Block" do throw "function body"
  let body := (← (← arr rawBody "statements").toList.mapM read.statements).flatten
  let payable := (← str j "stateMutability") == "payable"
  return { params := ps, rets := rs, body, spec, payable, widths := inputs ++ outputs }

/-- Keep the source name explicit for the Playground name-preservation proof. -/
private def decodeFunction (read : Reader) (j : Json) (avoid : String) : Except String (String × FunDecl) := do
  let d ← decodeDeclaration read j avoid
  return (← str j "name", d)

/-- Resolve local enum names by compiler identity. Their declaration order is
the numeric encoding used by both enumLit? and SpecExpr.term. -/
private def enumTable (members : Array Json) :
    Except String (List (String × List String)) := do
  let mut enums : List (String × List String) := []
  for n in members do
    if J.kind n != "EnumDefinition" then continue
    let name ← str n "name"
    if ["msg", "block", "tx", "this"].contains name then
      throw "enum name conflicts with environment"
    let values ← (← arr n "members").toList.mapM fun v => do
      unless J.kind v == "EnumValue" do throw "malformed enum member"
      str v "name"
    unless (J.id? n).any (· > 0) && !name.isEmpty && !values.isEmpty &&
        values.length ≤ 256 && values.eraseDups == values &&
        !(enums.any (·.1 == name)) do throw "malformed enum declaration"
    enums := enums ++ [(name, values)]
  return enums

private def enumState (members : Array Json) (t : Json) : Except String (Ty × RawTy) := do
  let some id := J.ref? t | throw "missing state type identity"
  let [e] := members.toList.filter (fun n => J.id? n == some id)
    | throw "unresolved or ambiguous state type"
  unless J.kind e == "EnumDefinition" do throw "state type is not a local enum"
  let name ← str e "name"
  let path ← field t "pathNode"
  unless J.ref? path == some id && J.str? path "name" == some name &&
      J.tyStr t == "enum " ++ (← str e "canonicalName") do throw "inconsistent local enum type"
  return (.prim .uint, .named name)

/-- A compiler-folded, unreferenced uint constant is neither a mutable cell
nor an entry hypothesis. Check both resolved references and unbound NatSpec
and loop text. Reject even ambiguous textual occurrences conservatively. -/
private def unusedConstant (c n : Json) : Bool := Id.run do
  let some id := J.id? n | return false
  let some name := J.str? n "name" | return false
  if id ≤ 0 || name.isEmpty || J.tyStr n != "uint256" ||
      J.opt n "constant" != some (.bool true) then return false
  let some v := J.opt n "value" | return false
  let some value := (constVal v).bind Q.int? | return false
  unless constTy v && value ≥ 0 && value < (2 : Int) ^ 256 do return false
  return !(J.nodes c).any fun x =>
    J.ref? x == some id || (J.kind x == "Identifier" && J.str? x "name" == some name) ||
    ((docText x).splitOn name).length > 1 ||
    (J.opt x "loopSpec").any (fun tags => (tags.compress.splitOn name).length > 1)

private structure ContractFields where
  vars : List (String × Ty)
  inv : List SpecExpr
  widths : List (String × Nat)
  inits : List (String × RawExpr)
  enums : List (String × List String)

private def decodeFields (read : Reader) (j : Json) : Except String ContractFields := do
  unless (← str j "contractKind") == "contract" && (← arrDefault j "baseContracts").isEmpty do throw "inheritance or interface"
  let mut inv := []
  let clauses ← directContractClauses (docText j)
  for clause in clauses do
    -- obligation checks callsBack false on every output (including retries).
    if clause.kind == "noCallback" then continue
    unless clause.kind == "invariant" do throw s!"unsupported contract directive {clause.kind}"
    let (e, rest) ← specExpr 0 (← tokens clause.text)
    unless rest.isEmpty do throw "unsupported contract invariant suffix"
    inv := inv ++ [e]
  let mut vars := []
  let mut widths := []
  let mut inits := []
  let members ← arr j "nodes"
  let enums ← enumTable members
  let marked := read.specifiedAddresses && (!clauses.isEmpty || members.any fun n =>
    J.kind n == "FunctionDefinition" && isSpecified ((keyClauses (docText n)).toOption.getD []))
  for n in members do
    match ← node n with
    | "VariableDeclaration" =>
      if (← str n "mutability") == "constant" && read.specifiedAddresses then
        unless unusedConstant j n do throw "constant needs resolved substitution or evaluation"
        continue
      unless (← str n "mutability") == "mutable" do throw "state initializer or constant"
      if J.opt n "constant" == some (.bool true) then throw "inconsistent constant declaration"
      if (n.getObjValAs? String "storageLocation").toOption == some "transient" then throw "transient storage"
      let name ← str n "name"
      let t ← field n "typeName"
      let localEnum := J.kind t == "UserDefinedTypeName" && !enums.isEmpty
      let (ty, raw) ← if localEnum then enumState members t
        else if marked then specifiedType t else read.typeName t
      if marked || localEnum then
        let (_, rows) ← elabTyW { vars := [], enums } raw
        widths := widths ++ rows.map fun (path, w) => (name ++ path, w)
      if let some value := optional n "value" then
        -- Initializers run at deployment only. Never assume them at call entry.
        unless (← node value) == "Literal" && (ty matches .prim _) do
          throw "state initializer requires deployment elaboration"
        inits := inits ++ [(name, ← read.expression value)]
      vars := vars ++ [(name, ty)]
    | "ModifierDefinition" =>
      -- Applied modifiers are still refused by decodeFunction.
      unless (← keyClauses (docText n)).isEmpty do throw "modifier specification"
      unless (J.id? n).any (· > 0) && (J.opt n "body").isSome do throw "incomplete modifier declaration"
    | "FunctionDefinition" | "EnumDefinition" => pure ()
    | _ => throw "contract member"
  return { vars, inv, widths, inits, enums }

/-- The reader supplies only source fields. Construction fixes evaluation
order independently of how those fields were decoded. -/
private def decodeContract (read : Reader) (j : Json) : Except String Contract := do
  let fields ← decodeFields read j
  let vars := fields.vars
  if h : vars.all (fun nt => nt.2.okDeep) = true then
    if hn : Semantics.nodupKeysB vars = true then
      return {
        vars, inv := fields.inv, widths := fields.widths, inits := fields.inits,
        enums := fields.enums, vars_ok := h, vars_nodup := hn }
    else throw "duplicate storage root"
  else throw "ill-formed storage type"

/-- Metadata-only validation after a complete legacy root has decoded.
The existing J.nodes walker also visits constant-folded children. This pass
constructs no Raw syntax, term, program, formula, or alternate translator. -/
def validateMetadata (j : Json) : Except String Unit := do
  for n in J.nodes j do
    if ["Identifier", "Literal", "UnaryOperation", "BinaryOperation", "Conditional",
        "Assignment", "IndexAccess", "MemberAccess", "FunctionCall", "NewExpression",
        "IndexRangeAccess", "TupleExpression"].contains (J.kind n) && (J.tyStr n).isEmpty then
      throw "expression lacks its compiler type"
    if J.kind n == "UnaryOperation" && !(n.getObjValAs? Bool "prefix").isOk then
      throw "unary expression lacks its prefix flag"
    if J.kind n == "BinaryOperation" &&
        ((J.opt n "commonType").bind (J.str? · "typeString")).all (·.isEmpty) then
      throw "binary expression lacks its common type"
    if J.kind n == "Literal" && J.str? n "kind" == some "bool" then
      let value ← str n "value"
      unless value == "true" || value == "false" do throw "a malformed boolean literal"
    if J.hasOperatorFunction n then
      let some id := J.operatorFunction? n |
        throw "a malformed resolved operator function annotation"
      unless id > 0 do throw "an operator alias must name a positive declaration identity"
      throw "compact verifier: unsupported operator alias"

/-- Standalone expression admission: one legacy decode, then metadata checks.
A legacy refusal is returned before any new metadata refusal is considered. -/
def checkedExpression (j : Json) : Except String RawExpr := do
  let result ← expression j
  validateMetadata j
  return result

/-- Standalone statement-root admission with the same two-phase ordering. -/
def checkedStatements (j : Json) : Except String (List RawStmt) := do
  let result ← statements j
  validateMetadata j
  return result

/-- The public function boundary validates only after the entire legacy decode.
Raw Reader callbacks remain decoding inputs; they do not certify admission. -/
def function (read : Reader) (j : Json) (avoid : String) : Except String (String × FunDecl) := do
  let result ← decodeFunction read j avoid
  unless J.kind j == "FunctionDefinition" do throw "compact verifier: expected function definition"
  validateMetadata j
  return result

/-- Validate admitted storage metadata without inspecting sibling function bodies.
The original whole-contract refusal retains priority over new metadata checks. -/
def contract (read : Reader) (j : Json) : Except String Contract := do
  let result ← decodeContract read j
  unless J.kind j == "ContractDefinition" do throw "compact verifier: expected contract definition"
  for member in ← arr j "nodes" do
    if (← node member) == "VariableDeclaration" then validateMetadata member
  return result

end Solidity.Frontend.ExecutableAst.Shared
