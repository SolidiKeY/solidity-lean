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

/-- `uint8 n = 1; uint transient t; mapping(address => uint[]) m;`, a function
`g` under the model alias `g_0`, and `h` calling it. -/
def C : Contract :=
  { vars := [("n", .uint), ("t", .uint), ("m", .ref (.mapping .uint (.ref (.array .uint))))]
    widths := [("n", 8), ("m{}#address", 20)]
    transientRoots := ["t"]
    inits := [("n", .num 1)]
    funs := [("g_0", fn "g" .uint [.ret (some (.name "p"))]),
             ("h", fn "h" .bool [.ret (some (.call "g_0" [.num 2]))])] }

/-- Two overloads of `f`, the second under the model alias `f_1`. -/
def overloaded : Contract :=
  { vars := [], funs := [("f", fn "f" .uint []), ("f_1", fn "f" .bool [])] }

def req (C : Contract) (raw : List RawStmt) (slots : Option (List String) := none)
    (callee : Option CalleeRequest := none) (scope : ElabScope := { funs := C.funs }) : Request :=
  ⟨C, ⟨.ofPrefixes "se" "sp" "ie" "mv", slots, raw, scope, ⟨([("x", .val .uint)], 0), {}⟩⟩, callee⟩

def envOf (C : Contract) : Source.Env := ((unit tablesT [] C).toOption.map Syn.env).getD ⟨[]⟩

/-! ### Metadata-dependent roots -/

-- Every root once, in order; `t` alone transient; the entries under their retained names.
#guard (unit tablesT [] C).toOption.map (·.decls.map fun d => (d.kind, d.name, d.isTransient)) ==
  some [(.contract, "C", false), (.stateVar, "n", false), (.stateVar, "t", true),
    (.stateVar, "m", false), (.function, "g", false), (.function, "h", false)]
-- The width row, the address marker and the storage location of the reference root.
#guard ((envOf C).stateVarsOf "C").map (·.varTy (envOf C)) ==
  [some (.int ⟨false, 8, by decide⟩), some (.int ⟨false, 256, by decide⟩),
    some (.mapping (.address false) (.array .storage (.int ⟨false, 256, by decide⟩) none))]
#guard (((envOf C).stateVarsOf "C").filter (·.init?.isSome)).map (·.name) == ["n"]
-- A transient root with an initializer is refused, not made persistent.
#guard (unit tablesT [] { C with inits := [("t", .num 1)] }).toOption.isNone
example {u} (h : unit tablesT [] C = .ok u) :=
  And.intro (unit_roots tablesT [] h) (unit_callees tablesT [] h)

/-- The obstruction: an immutable and a plain `uint x` have one `stateView`. -/
example : TransientDecode.stateView (.stateVar (.elem uintElem) none (some .immutable) none false
      "x" .none) =
    TransientDecode.stateView (.stateVar (.elem uintElem) none none none false "x" .none) :=
  ((constness_unrecorded _ _ _ _).1 _).trans ((constness_unrecorded _ _ _ _).1 _).symm

/-! ### Metadata-selected calls -/

/-- The alias `g_0` is written by its retained name, also where it is nested in
its own argument list. -/
example : spell tablesT [] C (.call "g_0" [.call "g_0" [.num 1]]) =
    some (.call (.ident "g") (.positional (.cons
      (.call (.ident "g") (.positional (.cons (num 1) .nil))) .nil))) :=
  (spell_alias tablesT [] rfl rfl rfl rfl _).trans rfl

/-- A name that is no alias is kept. -/
example : spell tablesT [] C (.call "gasleft" []) = some (.call (.ident "gasleft") (.positional .nil)) :=
  (spell_other tablesT [] rfl rfl _).trans rfl

/-- An entry with no retained identity is refused, at any argument list. -/
example (args : List RawExpr) :
    spell tablesT [] { C with funs := [("g", { params := [], body := [] })] } (.call "g" args) = none :=
  spell_unretained tablesT [] rfl rfl rfl args

/-- An overloaded retained name is refused, at either alias. -/
example (args : List RawExpr) : spell tablesT [] overloaded (.call "f_1" args) = none ∧
    spell tablesT [] overloaded (.call "f" args) = none :=
  ⟨spell_overloaded tablesT [] rfl rfl rfl rfl args, spell_overloaded tablesT [] rfl rfl rfl rfl args⟩

-- The requests decode, by alias and through `h`, whose body calls the alias.
#guard (decode tablesT [] (req C [.assign (.name "x") (.call "g_0" [.name "x"])])).isSome
#guard (decode tablesT [] (req C [.assign (.name "x") (.call "h" [.bool true])])).isSome
-- The alias is no Source name: with the retained name as written the unit has no `g_0`.
#guard (Calls.decode tablesT [] (req C [.assign (.name "x") (.call "g_0" [.name "x"])])).isNone
-- Why overloads are refused: written by name alone, the `bool` alias `f_1` on a
-- `uint` argument is typed by Source, which can only be the first entry.
#guard ((ReferenceStatePlacement.assemble tablesT [] overloaded "C" overloaded.funs).toOption.map
  fun u => (Source.ItemsD.infer (k := .body) { env := u.env, scope := some "C", locals := [] }
    [("x", .int ⟨false, 256, by decide⟩)]
    (.cons (.stmtItem (.simpleStmt (.exprStmt (.call (.ident "f")
      (.positional (.cons (.ident "x") .nil)))))) .nil)).isSome) == some true

/-! ### Return slots -/

-- Without slots the body's Source frame returns nothing: `return x` is untyped.
#guard (decode tablesT [] (req C [.ret (some (.name "x"))])).isNone
#guard (decode tablesT [] (req C [.ret (some (.name "x"))] (some ["x"]))).map (·.returns) ==
  some [.int ⟨false, 256, by decide⟩]
-- A slot that is no local is a gap.
#guard (decode tablesT [] (req C [.ret (some (.name "x"))] (some ["y"]))).isNone
-- A callee body returns into its declaration's slots, whatever the input names.
#guard (decode tablesT [] (req C [.ret (some (.name "x"))] (some [])
    (some ⟨fn "g" .uint [.ret (some (.name "x"))], [], false, false, [("x", .val .uint)], C.funs,
      0⟩))).map (·.returns) == some [.int ⟨false, 256, by decide⟩]
example (E) : Slots.read tablesT [] (req C [] (some ["x"])) E [("x", .bool)] = some ⟨[.bool], true⟩ :=
  (slots_caller tablesT [] rfl rfl _ _).trans rfl
example {r : Request} {c} (hc : r.callee = some c) (E L) := slots_callee tablesT [] hc E L
/-- A callee with a renamed local is not read here. -/
example : calleeDecl tablesT [] C ⟨fn "g" .uint [], [("p", "p_1")], false, false, [], C.funs, 0⟩ =
    none := calleeDecl_indirect tablesT [] rfl
/-- The checkedness guard is kept for the parent to replace. -/
example {r s} (h : decode tablesT [] r = some s) := decode_checked tablesT [] h
#guard (decode tablesT [] (req C [] (scope := { funs := [], unchecked := true }))).isNone

/-! ### Frozen success -/

def plainReq : Request := req { vars := [("n", .uint)] } [.assign (.name "x") (.name "n")]

/-- A request the frozen decoder decodes is decoded to the same program. -/
example : (Decode.decode plainReq).isSome = true ∧
    decode tables1 [] plainReq = Decode.decode plainReq :=
  ⟨by decide, decode_eq_frozen (by decide)⟩

end Solidity.Examples.Lowering.Total.FullDomainMetadata
