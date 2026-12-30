import Solidity.Frontend.ExecutableAst.Shared.Boundary
import Solidity.Frontend.SolcJson.Contract

/-! # Existing executable AST translation

Extracted from Tools.DirectRuntime at the frozen dispatch base. Recursive
one-step functions accept explicit readers for owned extension modules.
H90 adds primitive narrow locals with their source spelling; parameter/state
readers and unrelated refusal paths retain the original fragment/errors.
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

/-- A parameter's or return's type: `prim`'s, and an `address` (payable or
not) a `uint` (`valueRows?`), its marker row the declaration's
(`addressParamRows`), as `expandParamsW` records it. -/
def paramPrim (j : Json) : Except String Ty := do
  match ← str (← field j "typeDescriptions") "typeString" with
  | "address" | "address payable" => return .prim .uint
  | _ => prim j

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

/-- A state variable's type: `typeName`'s, with `address` (payable or not) at
any position a `uint` spelled `address`, and an enum of the contract (`enums`,
by declaration identity) a `uint` spelled by its name, as `expandStateTyW` reads
both. Locals keep `localValueTypeName`'s stricter address gate. -/
partial def stateTypeName (enums : List (Int × String)) (structs : List (Int × String × String))
    (j : Json) : Except String (Ty × RawTy) :=
  if (node j).toOption == some "ElementaryTypeName" && (str j "name").toOption == some "address" then
    .ok (.prim .uint, .named "address")
  else if (node j).toOption == some "UserDefinedTypeName" then
    match (J.ref? j).bind (Semantics.lookupBy · enums), (J.ref? j).bind (Semantics.lookupBy · structs) with
    | some e, _ => .ok (.prim .uint, .named e)
    -- a struct of the contract: its name in the table (`contractStructs`)
    | none, some (n, e) => .ok (.ref (.struct e), .named n)
    | none, none => typeNameStep (stateTypeName enums structs) j
  else typeNameStep (stateTypeName enums structs) j

/-- A struct member's type as `spellTy` spells it in a struct's name
(`StructEnc`): a primitive type by its name (`address` as written), a narrow
integer as written, an enum of the contract `uint`, a struct of the contract
by its name in the table (`none` while that one is not yet spelled), `T[]`,
`T[n]`, `mapping(K=>V)`. Other types (byte strings, function types, outside
declarations) are refused by name. -/
partial def structMemberSpelling (enums : List (Int × String)) (pending : List Int)
    (structs : List (Int × String × String)) (j : Json) : Except String (Option String) := do
  let read := structMemberSpelling enums pending structs
  match ← node j with
  | "ElementaryTypeName" =>
    let name ← str j "name"
    if name == "address" || (narrowTy? name).isSome then return some name
    match PrimTy.ofName? name with
    | some p => return some p.toStr
    | none => throw s!"struct member of type {name}"
  | "UserDefinedTypeName" =>
    let some id := J.ref? j | throw "struct member type lacks declaration identity"
    if (Semantics.lookupBy id enums).isSome then return some "uint"
    if let some (_, e) := Semantics.lookupBy id structs then return some e
    if pending.contains id then return none
    throw "struct member of a type declared outside the contract"
  | "ArrayTypeName" =>
    let some base ← read (← field j "baseType") | return none
    match optional j "length" with
    | none => return some s!"{base}[]"
    | some len =>
      let some n := (constVal len).bind Q.int? | throw "array length"
      unless n ≥ 0 do throw "negative array length"
      return some s!"{base}[{n.toNat}]"
  | "Mapping" =>
    let some k ← read (← field j "keyType") | return none
    let some v ← read (← field j "valueType") | return none
    return some s!"mapping({k}=>{v})"
  | kind => throw s!"struct member of type {kind}"

/-- A contract's structs (`StructDefinition` members), each with its name in
the struct table, as `expandStructs` chooses it: the table's struct of that
name when it has exactly these members (and narrow widths), else the name that
spells them (`StructEnc.decode`). A struct is spelled once the structs its
members name are; one that contains itself, a duplicate member or a spelling
past the table's rank bound is refused. -/
def contractStructs (enums : List (Int × String)) (nodes : Array Json) :
    Except String (List (Int × String × String)) := do
  let defs ← nodes.toList.filterMapM fun n => do
    if (← node n) != "StructDefinition" then return none
    let some id := J.id? n | throw "struct lacks declaration identity"
    return some (id, ← str n "name", (← arr n "members").toList)
  let mut done : List (Int × String × String) := []
  for _ in defs do
    for (id, name, members) in defs do
      if (Semantics.lookupBy id done).isSome then continue
      let pending := (defs.filter fun d => (Semantics.lookupBy d.1 done).isNone).map (·.1)
      let fields ← members.mapM fun m => do
        let ty ← structMemberSpelling enums pending done (← field m "typeName")
        let member ← str m "name"
        return ty.map fun t => s!"{member}:{t}"
      -- a member waits for a struct of the contract not yet spelled
      unless fields.all Option.isSome do continue
      let fields ← fields.mapM fun f => match f with | some f => pure f | none => throw "internal: struct member"
      if fields.isEmpty then throw s!"struct {name} has no member"
      let enc := name ++ "{" ++ ";".intercalate fields ++ "}"
      let some fs := Semantics.StructEnc.decode enc | throw s!"struct {name}: its members do not spell a struct"
      if (Semantics.dupKey? fs).isSome then throw s!"struct {name}: a member declared twice"
      -- the table's structs carry no `address` marker (`addressRows`)
      let ws := (Semantics.StructEnc.widths enc).filter (·.1.endsWith "#address" == false)
      let e := if Semantics.structDef name == fs && Semantics.structWidths name == ws then name else enc
      unless Semantics.structDef e == fs do
        throw s!"struct {name}: nested past the struct table's rank bound"
      done := done ++ [(id, name, e)]
  if let some (_, name, _) := defs.find? fun d => (Semantics.lookupBy d.1 done).isNone then
    throw s!"struct {name} contains itself"
  return done

/-- The marker rows of a type read by `stateTypeName`, keyed by their path below
`k` as `expandStateTyW` keys them (`[]` an element or a mapping's value, `{}` a
mapping's key): `addressRows` for an `address`, `enumRows` for an enum of
`enums` (by name). -/
def markerRowsOf (enums : List String) : RawTy → String → List (String × Nat)
  | .named s, k =>
    let rows := if s == "address" then addressRows else if enums.contains s then enumRows else []
    rows.map fun (m, n) => (k ++ m, n)
  | .array t, k | .fixed t _, k => markerRowsOf enums t (k ++ "[]")
  | .mapping kt vt, k => markerRowsOf enums kt (k ++ "{}") ++ markerRowsOf enums vt (k ++ "[]")

/-- The marker row of a parameter or return `x` of type `address`
(`expandParamsW`: `x#address ↦ 20`). -/
def addressParamRows (p : Json) (x : String) : List (String × Nat) :=
  match ((field p "typeDescriptions").toOption.bind fun d => (str d "typeString").toOption) with
  | some "address" | some "address payable" => markerRowsOf [] (.named "address") x
  | _ => []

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

/-- The source name of an enum type `j` (`pathNode`'s, possibly qualified). -/
def localEnumName? (j : Json) : Option String := do
  let t ← ((field j "typeDescriptions").toOption.bind fun d => (str d "typeString").toOption)
  unless t.startsWith "enum " do none
  ((field j "pathNode").toOption.bind fun p => (str p "name").toOption)

/-- One local-type dispatch: explicitly nonpayable addresses retain their marker;
other shapes use the existing narrow/fixed-byte local reader. This is a shape
choice, not retrying a failed translation. Missing/payable metadata stays refused. -/
def localValueTypeName (j : Json) : Except String (Ty × RawTy) :=
  if (node j).toOption == some "ElementaryTypeName" &&
      (str j "name").toOption == some "address" then
    if (str j "stateMutability").toOption == some "nonpayable" then
      .ok (.prim .uint, .named "address")
    -- `address payable`: the same word; a `transfer` or `send` on it is
    -- refused where it is called
    else if (str j "stateMutability").toOption == some "payable" then
      .ok (.prim .uint, .named "address")
    else typeName j
  else if (node j).toOption == some "UserDefinedTypeName" then
    -- an enum local, spelled as the source names it: the elaborator resolves
    -- the name among the contract's enums (`elabDeclTy`) and refuses any other
    match localEnumName? j with
    | some e => .ok (.prim .uint, .named e)
    | none => localTypeName j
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
    -- `address(this).balance`, as `sol_expr` reads it
    if member == "balance" && (match decoded with
        | .call "address" [.name "this"] => true | _ => false) then return .env .selfBalance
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
  -- `address(e)` and `payable(e)`, solc's type conversions to an address:
  -- `RawExpr.call "address" [e]`, as `sol_expr` reads both
  | "FunctionCall" =>
    let callee ← field j "expression"
    let target := match node callee with
      | .ok "ElementaryTypeNameExpression" =>
        ((field callee "typeName").toOption.bind fun t => (str t "name").toOption)
      | _ => none
    let args ← arr j "arguments"
    if (← str j "kind") == "typeConversion" && target == some "address" && args.size == 1 then
      return .call "address" [← read args[0]!]
    throw s!"compact verifier: unsupported expression FunctionCall ({← str j "kind"})"
  | kind => throw s!"compact verifier: unsupported expression {kind}"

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
    | a :: b :: rest => if ["==", "!=", "<=", ">=", "&&", "||", "**", "->"].contains (a ++ b)
      then (a ++ b) :: merge rest else a :: merge (b :: rest)
    | rest => rest
  -- `<->` after `->` is merged: only adjacent characters, as `->` is
  let rec iff : List String → List String
    | "<" :: "->" :: rest => "<->" :: iff rest
    | a :: rest => a :: iff rest
    | [] => []
  return (iff (merge raw)).filter (fun t => !(t.toList.all Char.isWhitespace))

def precedence : String → Nat
  | "||" => 1 | "&&" => 2 | "==" | "!=" => 3
  | "<" | ">" | "<=" | ">=" => 4
  | "+" | "-" => 5 | "*" | "/" | "%" => 6 | _ => 0

partial def specExpr (min : Nat) (ts : List String) : Except String (SpecExpr × List String) := do
  let (left, rest) ← atom ts
  loop left rest none
where
  atom : List String → Except String (SpecExpr × List String)
    | [] => throw "empty specification"
    | "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      match rest with | ")" :: tail => return (e, tail) | _ => throw "specification parenthesis"
    | "\\" :: "result" :: rest => return (.result, rest)
    | "\\" :: "old" :: "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      match rest with | ")" :: tail => return (.old e, tail) | _ => throw "old parenthesis"
    | "\\" :: "forall" :: ty :: name :: ";" :: rest => do
      let some p := PrimTy.ofName? ty | throw "quantifier type"
      let (body, tail) ← specExpr 0 rest
      return (.all p name body, tail)
    | "\\" :: "exists" :: ty :: name :: ";" :: rest => do
      let some p := PrimTy.ofName? ty | throw "quantifier type"
      let (body, tail) ← specExpr 0 rest
      return (.ex p name body, tail)
    -- the builtin heads `net(e)`, `address(e)` (`e`) and `uint(n)`, as
    -- `spec_expr` reads them (`expandSpec`, `specBuiltinHead`)
    | "net" :: "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      match rest with | ")" :: tail => return (.net e, tail) | _ => throw "net parenthesis"
    | "address" :: "(" :: rest => do
      let (e, rest) ← specExpr 0 rest
      match rest with | ")" :: tail => return (e, tail) | _ => throw "address parenthesis"
    | "uint" :: "(" :: n :: ")" :: rest =>
      match n.toNat? with
      | some v => return (.uintLit v, rest)
      | none => throw "uint(…) of a non-literal"
    | "!" :: rest => do let (e, rest) ← specExpr 7 rest; return (.unop .not e, rest)
    | "-" :: rest => do let (e, rest) ← specExpr 7 rest; return (.unop .neg e, rest)
    | "true" :: rest => return (.bool true, rest)
    | "false" :: rest => return (.bool false, rest)
    | s :: rest =>
      if let some n := s.toNat? then return (.num n, rest)
      else if !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_' || c == '$') &&
          !(s.toList.head!).isDigit then return (.name s, rest)
      else throw s!"unsupported specification token {s}"
  loop (left : SpecExpr) (ts : List String) (previous : Option Nat) : Except String (SpecExpr × List String) := do
    match ts with
    | "[" :: rest =>
      let (key, tail) ← specExpr 1 rest
      let "]" :: tail := tail | throw "specification index"
      loop (.index left key) tail previous
    | "." :: name :: rest => loop (.field left name) rest previous
    | "->" :: rest =>
      if min > 1 then return (left, ts)
      let (right, tail) ← specExpr 1 rest
      loop (.imp left right) tail previous
    -- `<->` binds loosest and to the left (`spec_expr`, precedence 20 to
    -- `->`'s 25): only a full expression (`min = 0`) reads it
    | "<->" :: rest =>
      if min > 0 then return (left, ts)
      let (right, tail) ← specExpr 1 rest
      loop (.iff left right) tail previous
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
      let (e, tail) ← specExpr 1 rest
      unless tail.isEmpty do throw "loop invariant suffix"
      spec := { spec with qinv := spec.qinv ++ [← rawInvariant e] }
    | "decreases" :: rest =>
      if spec.dec.isSome then throw "duplicate loop decreases"
      let (e, tail) ← specExpr 1 rest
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
        unless name == "push" || name == "pop" do throw s!"non-builtin member call `{name}`"
        return [.call (.field (← readExpr (← field fn "expression")) name)
          (← (← arr e "arguments").toList.mapM readExpr)]
      unless (← node fn) == "Identifier" do throw "call receiver"
      let name ← str fn "name"
      let some identity := (fn.getObjValAs? Int "referencedDeclaration").toOption
        | throw "missing builtin declaration identity"
      -- the builtin `revert();`, no data: `RawStmt.revert` (a reason or a
      -- custom error stays refused)
      if identity < 0 && name == "revert" then
        unless (← arr e "arguments").isEmpty do throw "revert with data"
        return [.revert]
      unless identity < 0 && (name == "assert" || name == "require") do
        throw s!"non-builtin call `{name}`"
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
    return (if n.isEmpty then s!"{fresh}{i}" else n, ← paramPrim p)

/-- Existing executable readers. Extensions capture resolved declaration tables
in these functions and route recursive children through the one-step APIs.
An error is final; it is never a signal to retry another translation path. -/
def reader : Reader := { typeName, expression, statements, params, specification }

private def decodeFunction (read : Reader) (j : Json) (avoid : String) : Except String (String × FunDecl) := do
  unless (← str j "kind") == "function" && (← arrDefault j "modifiers").isEmpty do throw "constructor or modifiers"
  let spec ← read.specification j
  let mut fresh := "__solidity_direct_return_"
  while (avoid.splitOn fresh).length > 1 do fresh := fresh ++ "_"
  let ps ← read.params (← field j "parameters") false fresh
  let rs ← read.params (← field j "returnParameters") true fresh
  let rawBody ← field j "body"
  unless (← node rawBody) == "Block" do throw "function body"
  let body := (← (← arr rawBody "statements").toList.mapM read.statements).flatten
  let payable := (← str j "stateMutability") == "payable"
  -- an `address` parameter or return keeps its marker row, as `expandParamsW`'s
  let markers (key : String) (decoded : List (String × Ty)) : Except String (List (String × Nat)) := do
    let sources := (← arr (← field j key) "parameters").toList
    return (sources.zip decoded).flatMap fun (p, (x, _)) => addressParamRows p x
  let widths := (← markers "parameters" ps) ++ (← markers "returnParameters" rs)
  return (← str j "name", { params := ps, rets := rs, body, spec, payable, widths })

/-- A contract's `@custom:key` clauses, as `keyClauses` reads them, with
solkey's contract-only directive `noCallback` (`KeyNatspec.Kind.NOCALLBACK`,
no argument) besides. -/
def contractClauses (doc : String) : Except String (List KeyClause) := do
  let clause (body : String) : Except String KeyClause := do
    match (body.split Char.isWhitespace).filter (· != "") with
    | ["noCallback"] => pure { kind := "noCallback", text := "" }
    | "noCallback" :: rest => throw s!"`@custom:key noCallback` takes no argument, got `{" ".intercalate rest}`"
    | _ => keyClause body
  let mut out : Array KeyClause := #[]
  let mut cur : Option String := none
  for l in doc.splitOn "\n" do
    match tagWord? l with
    | some (w, rest) =>
      if let some b := cur then out := out.push (← clause b)
      cur := if w == "@custom:key" then some rest else none
    | none => cur := cur.map (· ++ "\n" ++ l)
  if let some b := cur then out := out.push (← clause b)
  pure out.toList

/-- A contract's invariant clauses, each read by the function clauses' reader
(`specification`): solkey's `CInv`, `Contract.inv`. `noCallback` chooses
`transferSemantics:noCallback`, the reading the direct checker decides
(`Assumptions.callback = false`), so it adds nothing here. solkey reads no other
directive on a contract (`SolidityProblemSynthesizer.CONTRACT_CLAUSES`). -/
def contractInvariants (j : Json) : Except String (List SpecExpr) := do
  let mut out := []
  for clause in ← contractClauses (docText j) do
    match clause.kind with
    | "noCallback" => pure ()
    | "invariant" =>
      let (e, rest) ← specExpr 0 (← tokens clause.text)
      unless rest.isEmpty do throw "unsupported specification suffix"
      out := out ++ [e]
    | kind => throw s!"contract specification: `{kind}` is not a contract clause"
  return out

private def decodeContract (read : Reader) (j : Json) : Except String Contract := do
  unless (← str j "contractKind") == "contract" && (← arrDefault j "baseContracts").isEmpty do throw "inheritance or interface"
  let inv ← contractInvariants j
  -- the contract's enums, each a `uint` with its members in order (`Contract.enums`)
  let mut enums := []
  let mut enumIds := []
  for n in ← arr j "nodes" do
    if (← node n) == "EnumDefinition" then
      let name ← str n "name"
      let some id := J.id? n | throw "enum lacks declaration identity"
      enums := enums ++ [(name, ← (← arr n "members").toList.mapM (str · "name"))]
      enumIds := enumIds ++ [(id, name)]
  let structs ← contractStructs enumIds (← arr j "nodes")
  let mut vars := []
  let mut widths := []
  let mut inits := []
  for n in ← arr j "nodes" do
    match ← node n with
    | "VariableDeclaration" =>
      match ← str n "mutability" with
      -- a `constant` or an `immutable` is a storage root with an initializer,
      -- as solkey and `contract!` read it (`sol_member`); no function writes it
      | "mutable" | "constant" | "immutable" =>
        if (n.getObjValAs? String "storageLocation").toOption == some "transient" then throw "transient storage"
        let name ← str n "name"
        let (T, raw) ← stateTypeName enumIds structs (← field n "typeName")
        vars := vars ++ [(name, T)]
        widths := widths ++ markerRowsOf (enums.map (·.1)) raw name
        -- the initializer runs in a deployment only (`elabCtor`), never in a
        -- function's obligation; it is kept as read, or the contract refused
        if let some e := optional n "value" then
          inits := inits ++ [(name, ← (read.expression e).mapError (s!"state initializer: {·}"))]
      | m => throw s!"state variable mutability {m}"
    | "FunctionDefinition" => pure ()
    -- no storage and no code of their own: a use of an event, an error or a
    -- modifier is refused where it is read; structs and enums are read above
    | "EventDefinition" | "ErrorDefinition" | "ModifierDefinition" | "StructDefinition"
    | "EnumDefinition" => pure ()
    | kind => throw s!"contract member {kind}"
  if h : vars.all (fun nt => nt.2.okDeep) = true then
    if hn : Semantics.nodupKeysB vars = true then
      let structs := structs.map (·.2)
      return { vars, vars_ok := h, vars_nodup := hn, inv, widths, inits, enums, structs }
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
    -- `statementsStep` selects the array's `push` and `pop` by name; a function
    -- attached by `using for` has its own positive declaration identity
    if let some callee := J.opt n "expression" then
      if J.kind n == "FunctionCall" && J.kind callee == "MemberAccess" then
        if let some name := J.str? callee "memberName" then
          if (name == "push" || name == "pop") && !nativeMember callee then
            throw s!"compact verifier: member call `{name}` is not the array builtin"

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
