import Solidity.Syntax.Elab

/-! Entry-only serialization of primitive and bytes/string memory returns, in
any order (lane FU2-C: `smoke/bytes_and_strings.sol`'s `(string, string)` and
`(string, uint, string)`), over the existing single-memory-result call. Original source lowering
runs once; encoding reads its actual return locals in declaration order.
The original contract, self-call lookup and source obligation remain unchanged. -/
namespace Solidity.Tools.EntryReturn
open Semantics

/-- These names are confined to the synthetic entry frame, never source entries. -/
def wrapperName : String := "__upstream_encoded_entry"
def resultName : String := "__upstream_encoded_result"

/-- Every return is a primitive or a `bytes`/`string` memory value (its
byte markers retained), and at least one is the latter. -/
def byteRets (d : FunDecl) : Bool :=
  d.rets.any (fun (_, T) => T matches .ref _) &&
  d.rets.all fun (n, T) => match T with
    | .prim _ => true
    | .ref R => R == bytesR &&
        lookupBy (n ++ "[]#bytes") d.widths == some 1 &&
        lookupBy (n ++ "[]") d.widths == some 8

/-- Deliberately bounded admission: no function/reference arguments, storage
results or recursive source entry; reference results only `bytes`/`string`
memory values (`byteRets`). -/
def admitted (C : Contract) (f : String) (d : FunDecl) : Bool :=
  d.params.all (fun (_, T) => T matches .prim _) &&
  !(d.widths.any (fun (n, _) => (n.splitOn "#function").length > 1)) &&
  d.rets.length > 1 && d.retMem && !d.retStorage &&
  byteRets d &&
  !isRecursiveC C f &&
  !(C.funs.any (fun (n, _) => n == wrapperName || n == resultName)) &&
  !(C.vars.any (fun (n, _) => n == wrapperName || n == resultName)) &&
  !((d.params ++ d.rets).any (fun (n, _) => n == resultName)) &&
  !(d.body.any (·.mentions resultName))

def returnType (d : FunDecl) (n : String) (T : Ty) : RawTy :=
  match fnRow? d.widths n with
  | some signature => .named signature
  | none => abiRawTy T d.widths n

def serialize (C : Contract) (d : FunDecl) : ElabM FunDecl := do
  let frame : ECtx := ((d.params ++ d.rets).map fun (n, T) =>
    (n, match T with
      | .prim p => LocalTy.val p ((lookupBy n d.widths).getD 256) (shapeUnder d.widths n)
      | .ref R => LocalTy.mem R (shapeUnder d.widths n))).reverse
  let original ← calleeBody C d [] false false frame
  let declarations := d.rets.map fun (n, T) =>
    match T with
    | .prim _ => RawStmt.decl (returnType d n T) n none
    | .ref _ => RawStmt.declMemory (returnType d n T) n none
  pure { d with
    sourceDecl := none, rets := [(resultName, .ref bytesR)],
    retMem := true, retStorage := false, mods := [], spec := {},
    widths := [(resultName ++ "[]", 8), (resultName ++ "[]#bytes", 1)] ++ d.widths,
    body := declarations ++ original ++
      [.ret (some (.call "abi.encode" (d.rets.map fun (n, _) => .name n)))] }

/-- The memory entry admission (`admitted`, widened by lane FU2-C to every
primitive/bytes/string mix). -/
def prepare (C : Contract) (f : String) : ElabM FunDecl := do
  let some d := lookupBy f C.funs | throw "entry return bridge has no exact source declaration"
  unless admitted C f d do throw "entry return bridge needs primitive and bytes/string memory results only"
  serialize C d

/-- The additional output-only fragment: one no-argument external-void function
value in an otherwise primitive tuple. Function arguments remain refused. -/
def functionTupleAdmitted (C : Contract) (f : String) (d : FunDecl) : Bool :=
  d.params.all (fun (_, T) => T matches .prim _) &&
  !(d.params.any (fun (n, _) => (fnRow? d.widths n).isSome)) &&
  d.rets.length > 1 && !d.retMem && !d.retStorage &&
  d.rets.all (fun (n, T) => (T matches .prim _) &&
    match fnRow? d.widths n with
    | none => true
    | some signature => fnParts? signature == some ([], [], true)) &&
  (d.rets.filter (fun (n, _) => (fnRow? d.widths n).isSome)).length == 1 &&
  !isRecursiveC C f &&
  !(C.funs.any (fun (n, _) => n == wrapperName || n == resultName)) &&
  !(C.vars.any (fun (n, _) => n == wrapperName || n == resultName)) &&
  !((d.params ++ d.rets).any (fun (n, _) => n == resultName)) &&
  !(d.body.any (·.mentions resultName))


def prepareFunctionTuple (C : Contract) (f : String) : ElabM FunDecl := do
  let some d := lookupBy f C.funs | throw "function return bridge has no exact source declaration"
  unless functionTupleAdmitted C f d do throw "function return bridge needs one external-void function result and no function inputs"
  serialize C d

/-- Local extraction choice, not a semantic/callback/profile option. -/
inductive Plan where
  | memory
  | functionTuple

/-- Preserve the original nonrecursive function's exact rank/prefix scope.
The original entry is resolved by the same name; it is never replaced in C. -/
def scope (C : Contract) (f : String) (plan : Plan := .memory) : ElabM (List (String × FunDecl)) := do
  let some rank := C.funs.findIdx? (fun (n, _) => n == f)
    | throw "entry return bridge has no exact source rank"
  let wrapper ← match plan with
    | .memory => prepare C f
    | .functionTuple => prepareFunctionTuple C f
  pure (C.funs.take rank ++ [(wrapperName, wrapper)])

end Solidity.Tools.EntryReturn
