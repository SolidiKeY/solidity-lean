import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive
import Solidity.Correctness.Lowering.Total.Decode.Callee.Units

/-! Controls for the recursive full-domain decoding component: doubly nested
loops with a lone-declaration body, a frozen-success case, a recursive callee
input, and the kept refusals. Readings only: no request is claimed to succeed. -/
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

def frozen : Request :=
  callerRequest [loopOf [loopOf [.assign (.name "b") (.bool false)]]]

example : (Decode.decode frozen).isSome = true := rfl

/-- The component decodes it to the frozen decoder's program. -/
example : Recursive.decode tables1 [] frozen = Decode.decode frozen := by
  cases h : Decode.decode frozen with
  | none => exact absurd (show (Decode.decode frozen).isSome = true from rfl) (by simp [h])
  | some s =>
    rw [← Recursive.decodeV2_program tables1 [] frozen]
    exact Recursive.decodeV2_frozen h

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
        recs := [⟨"f", [.user "n1"], [.user "r1"], 1,
          ⟨{ vars := [], funs := [("f", recursive)] }, [.val .uint, .val .uint], default⟩⟩] },
      ⟨([], 0), {}⟩⟩,
    some ⟨d, [("r", "r1"), ("n", "n1")], ctor, self,
      [("r1", .val .uint), ("n1", .val .uint)], [("f", recursive)], 0⟩⟩

-- Evaluated control only; this does not prove Request.Succeeds or thunk fidelity.
#guard (Recursive.decode unitTables [] (calleeRequest recursive false false)).isSome

example : (Recursive.decode unitTables []
    (calleeRequest { recursive with body := [loopOf'] } false false)).isSome = true := rfl

example : ((calleeRequest recursive false false).callee.bind
    (Recursive.frame unitTables [] (calleeRequest recursive false false))).isSome = true := rfl

/-- Every landed decoder refuses the same request. -/
example : Calls.decode unitTables [] (calleeRequest recursive false false) = none := rfl

example : Recursive.decode unitTables [] (calleeRequest recursive true false) = none := rfl
example {T : Tables} {R : CallSpellExt.Registry} {r : Request} {c : CalleeRequest}
    (h : c.declaration.mods.isEmpty = false) : Recursive.callee T R r c = none :=
  Recursive.callee_refused (by simp only [Recursive.bare, h, Bool.false_and])
example (r : Request) : Recursive.decode unitTables [] { r with input.scope.recs := [] } =
    Recursive.decode unitTables [] r := Recursive.decode_frames [] r [] r.input.scope.inlined
example (r : Request) (c : CalleeRequest) :
    Recursive.callee unitTables [] { r with input.returnSlots := some [] } c =
      Recursive.callee unitTables [] r c :=
  Recursive.decode_site [] r c c.names c.locals c.scope c.start (some []) r.input.scope.unchecked
example {r : Request} {c : CalleeRequest} {E : Source.Env} {f : Source.Frame}
    (h : Recursive.frame unitTables [] r c = some (E, f)) :
    f.names = c.declaration.params.map (fun p => some p.1) := (Recursive.frame_faithful h).1

example (r : Request) : ((Recursive.decodeV2 unitTables [] r).2).map Prod.fst =
    r.input.scope.recs := Recursive.recordedFrames_original _ _ _ _

example (r : Request) (rf : RecFrame) : Recursive.recordedFrames unitTables [] r [rf] =
    [(rf, Recursive.recordedFrame unitTables [] r rf)] :=
  Recursive.recordedFrames_cons _ _ _ _ []
#guard (Recursive.decodeV2 unitTables [] (calleeRequest recursive false false)).2.all
  (fun entry => entry.2.isSome)
end Solidity.Examples.Lowering.Total.FullDomainRecursive
