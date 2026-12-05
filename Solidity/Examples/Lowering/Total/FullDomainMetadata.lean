import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Metadata
import Solidity.Correctness.Lowering.Total.Decode.Self

/-! Controls for the metadata component of the full-domain decoder: roots whose
Source form the metadata fixes, metadata-selected calls, return slots, the
refusals, the constness obstruction and a frozen-success request. Execution
agreement is not checked. -/
namespace Solidity.Examples.Lowering.Total.FullDomainMetadata

open Solidity.Correctness.Lowering.Total Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.Metadata
open Source (Syn)

/-- `function <name>(<t> p) internal returns (uint r) { <body> }` -/
def fn (name : String) (t : PrimTy) (body : List RawStmt) : FunDecl :=
  { sourceDecl := some { name, callable := .local .internalFn }, params := [("p", .prim t)],
    rets := [("r", .prim .uint)], body }

/-- `uint8 n = 1; uint transient t; mapping(address => uint[]) m;` and two
overloads of `f`, the second under the model alias `f_1`, calling the first. -/
def C : Contract :=
  { vars := [("n", .uint), ("t", .uint), ("m", .ref (.mapping .uint (.ref (.array .uint))))]
    widths := [("n", 8), ("m{}#address", 20)]
    transientRoots := ["t"]
    inits := [("n", .num 1)]
    funs := [("f", fn "f" .uint [.ret (some (.name "p"))]),
             ("f_1", fn "f" .bool [.ret (some (.call "f" [.num 2]))])] }

def req (C : Contract) (raw : List RawStmt) (slots : Option (List String) := none)
    (callee : Option CalleeRequest := none) (scope : ElabScope := { funs := C.funs }) : Request :=
  ⟨C, ⟨.ofPrefixes "se" "sp" "ie" "mv", slots, raw, scope, ⟨([("x", .val .uint)], 0), {}⟩⟩, callee⟩

def envOf (C : Contract) : Source.Env := ((unit tablesT [] C).toOption.map Syn.env).getD ⟨[]⟩

/-! ### Metadata-dependent roots -/

-- Every root once, in order; `t` alone transient; both entries under the retained name.
#guard (unit tablesT [] C).toOption.map (·.decls.map fun d => (d.kind, d.name, d.isTransient)) ==
  some [(.contract, "C", false), (.stateVar, "n", false), (.stateVar, "t", true),
    (.stateVar, "m", false), (.function, "f", false), (.function, "f", false)]
-- The width row, the address marker and the storage location of the reference root.
#guard ((envOf C).stateVarsOf "C").map (·.varTy (envOf C)) ==
  [some (.int ⟨false, 8, by decide⟩), some (.int ⟨false, 256, by decide⟩),
    some (.mapping (.address false) (.array .storage (.int ⟨false, 256, by decide⟩) none))]
#guard (((envOf C).stateVarsOf "C").filter (·.init?.isSome)).map (·.name) == ["n"]
-- A transient root with an initializer is refused by name, not made persistent.
#guard (unit tablesT [] { C with inits := [("t", .num 1)] }).toOption.isNone
example {u} (h : unit tablesT [] C = .ok u) := unit_roots tablesT [] h
example {u} (h : unit tablesT [] C = .ok u) := unit_callees tablesT [] h

/-- The obstruction: an immutable and a plain `uint x` have one retained view. -/
example : TransientDecode.stateView (.stateVar (.elem uintElem) none (some .immutable) none false
      "x" .none) =
    TransientDecode.stateView (.stateVar (.elem uintElem) none none none false "x" .none) :=
  ((constness_unrecorded _ _ _ _).1 _).trans ((constness_unrecorded _ _ _ _).1 _).symm

/-! ### Metadata-selected calls -/

/-- The alias `f_1` is written by its retained name, also where it is nested in
its own argument list. -/
example : spell tablesT [] C (.call "f_1" [.call "f_1" [.bool true]]) =
    some (.call (.ident "f") (.positional (.cons
      (.call (.ident "f") (.positional (.cons (.lit (.bool true)) .nil))) .nil))) :=
  (spell_alias tablesT [] rfl rfl rfl _).trans rfl

/-- A name that is no alias is kept. -/
example : spell tablesT [] C (.call "gasleft" []) = some (.call (.ident "gasleft") (.positional .nil)) :=
  (spell_other tablesT [] rfl rfl _).trans rfl

/-- An entry with no retained identity is refused, at any argument list. -/
example (args : List RawExpr) :
    spell tablesT [] { C with funs := [("g", { params := [], body := [] })] } (.call "g" args) = none :=
  spell_unretained tablesT [] rfl rfl rfl args

-- The whole request decodes: Source inference selects the `bool` overload for
-- the alias and the `uint` one for `f`; the callee body's own call is renamed.
#guard (decode tablesT [] (req C [.assign (.name "x") (.call "f_1" [.bool true])])).isSome
#guard (decode tablesT [] (req C [.assign (.name "x") (.call "f" [.name "x"])])).isSome
-- Open (`CalleeSelection.entry_selected`): the overload is Source's choice by
-- argument type, here the first entry although the alias names the second.
#guard (decode tablesT [] (req C [.assign (.name "x") (.call "f_1" [.name "x"])])).isSome
-- The frozen decoder refuses every request of this contract.
#guard (Decode.decode (req C [.assign (.name "x") (.call "f_1" [.bool true])])).isNone

/-! ### Return slots -/

-- Without slots the body's Source frame returns nothing: `return x` is untyped.
#guard (decode tablesT [] (req C [.ret (some (.name "x"))])).isNone
#guard (decode tablesT [] (req C [.ret (some (.name "x"))] (some ["x"]))).map (·.returns) ==
  some [.int ⟨false, 256, by decide⟩]
-- A slot that is no local is a gap.
#guard (decode tablesT [] (req C [.ret (some (.name "x"))] (some ["y"]))).isNone
-- A callee body returns into its declaration's slots, whatever the input names.
#guard (decode tablesT [] (req C [.ret (some (.name "x"))] (some [])
    (some ⟨fn "f" .uint [], [], false, false, [("x", .val .uint)], C.funs, 0⟩))).map (·.returns) ==
  some [.int ⟨false, 256, by decide⟩]
-- The checkedness guard is kept for the parent to replace.
#guard (decode tablesT [] (req C [] (scope := { funs := [], unchecked := true }))).isNone

/-! ### Frozen success -/

def plainReq : Request := req { vars := [("n", .uint)] } [.assign (.name "x") (.name "n")]

/-- A request the frozen decoder decodes is decoded to the same program. -/
example : (Decode.decode plainReq).isSome = true ∧
    decode tables1 [] plainReq = Decode.decode plainReq :=
  ⟨by decide, decode_eq_frozen (by decide)⟩

end Solidity.Examples.Lowering.Total.FullDomainMetadata
