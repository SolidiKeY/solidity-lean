import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive
import Solidity.Correctness.Lowering.Total.Decode.Callee.Units

/-! Controls for the recursive full-domain decoding component: a recursive
callee input, doubly nested loops whose innermost body is a lone declaration
(directly, and under a block and an `unchecked` item), a frozen-success case,
and the kept refusals. They check the decoder's readings only; no request here
is claimed to succeed, and no coverage or semantic statement is made. -/
namespace Solidity.Examples.Lowering.Total.FullDomainRecursive

open Solidity.Correctness.Lowering Solidity.Correctness.Lowering.Total
open Decode Decode.FullDomain

def names : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

/-- A caller request over one Boolean local, in the empty contract. -/
def callerRequest (raw : List RawStmt) : Request :=
  ⟨{ vars := [] },
    ⟨names, none, raw, { funs := [] }, ⟨([("b", .val .bool)], 0), {}⟩⟩, none⟩

def loopOf (body : List RawStmt) : RawStmt := .whileLoop {} (.name "b") body

def declaration : RawStmt := .decl (.named "uint") "x" (some (.num 1))

/-! ### Doubly nested loops -/

/-- `while (b) while (b) { uint x = 1; }`: the frozen decoder reads the inner
body unbraced, which Source refuses; the component keeps its block. -/
def nested : Request := callerRequest [loopOf [loopOf [declaration]]]

example : Decode.decode nested = none := rfl
example : (Recursive.decode tables1 [] nested).isSome = true := rfl

/-- The same inner loop under a block and an `unchecked` item. -/
def nestedUnder : Request :=
  callerRequest [loopOf [.block [.unchecked [loopOf [declaration]]]]]

example : Decode.decode nestedUnder = none := rfl
example : (Recursive.decode tables1 [] nestedUnder).isSome = true := rfl

/-! ### A frozen-success case -/

def frozen : Request :=
  callerRequest [loopOf [loopOf [.assign (.name "b") (.bool false)]]]

example : (Decode.decode frozen).isSome = true := rfl

/-- The component decodes it to the frozen decoder's program. -/
example : Recursive.decode tables1 [] frozen = Decode.decode frozen := by
  cases h : Decode.decode frozen with
  | none => exact absurd (show (Decode.decode frozen).isSome = true from rfl) (by simp [h])
  | some s => exact Recursive.decode_frozen h

/-! ### A recursive callee input -/

/-- `function f(uint n) internal returns (uint r) { while (r < n) r = f(n); }` -/
def recursive : FunDecl :=
  { sourceDecl := some { name := "f", callable := .local .internalFn }
    params := [("n", .prim .uint)], rets := [("r", .prim .uint)]
    body := [.whileLoop {} (.binop .lt (.name "r") (.name "n"))
      [.assign (.name "r") (.call "f" [.name "n"])]] }

/-- `while (r < n) { uint x = 1; }`, a nested body inside the callee. -/
def loopOf' : RawStmt := .whileLoop {} (.binop .lt (.name "r") (.name "n")) [declaration]

/-- The landed tables with the contract's functions assembled into the unit by
the landed `Callee.withFunctions`. -/
def unitTables : Tables :=
  { tables1 with unit := fun C => Callee.withFunctions tables1 [] contractName .nil C.funs }

/-- The entered body of `f`, with a recursive frame of `f` recorded in the
request's scope and the call site's renaming and frame context. -/
def calleeRequest (d : FunDecl) (ctor self : Bool) : Request :=
  ⟨{ vars := [], funs := [("f", recursive)] },
    ⟨names, none, d.body,
      { funs := [("f", recursive)],
        recs := [⟨"f", [], [], 1, ⟨{ vars := [] }, [], default⟩⟩] },
      ⟨([], 0), {}⟩⟩,
    some ⟨d, [("r", "r1"), ("n", "n1")], ctor, self,
      [("r1", .val .uint), ("n1", .val .uint)], [("f", recursive)], 0⟩⟩

-- The recursive body is decoded. Source's typing of the call `f(n)` does not
-- reduce in the kernel, so the whole reading is checked by evaluation; its frame,
-- and the reading of the same entry with the call left out, are checked by `rfl`.
#guard (Recursive.decode unitTables [] (calleeRequest recursive false false)).isSome

example : (Recursive.decode unitTables []
    (calleeRequest { recursive with body := [loopOf'] } false false)).isSome = true := rfl

example : ((calleeRequest recursive false false).callee.bind
    (Recursive.frame unitTables [] (calleeRequest recursive false false))).isSome = true := rfl

/-- Every landed decoder refuses the same request. -/
example : Calls.decode unitTables [] (calleeRequest recursive false false) = none := rfl

/-! ### Kept refusals -/

example : Recursive.decode unitTables [] (calleeRequest recursive true false) = none := rfl
example : Recursive.decode unitTables [] (calleeRequest recursive false true) = none := rfl
example : Recursive.decode unitTables []
    (calleeRequest { recursive with
      mods := [{ name := "m", params := [], args := [], body := [.hole] }] } false false) =
    none := rfl

end Solidity.Examples.Lowering.Total.FullDomainRecursive
