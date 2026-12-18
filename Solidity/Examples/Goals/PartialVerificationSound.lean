import Solidity.Frontend.SolcJson.HavocSound
import Solidity.Frontend.SolcJson.HavocPlan

/-- info: proved Solidity.Goals.partialVerificationSound ← Solidity.Frontend.Havoc.partialVerificationSound_proof plan ag5-partial-verification -/
#guard_msgs in
#roadmap_goal Solidity.Goals.partialVerificationSound

open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``Solidity.Frontend.Havoc.partialVerificationSound_proof
  unless dependencies.all (fun name =>
      [``propext, ``Classical.choice, ``Quot.sound].contains name) do
    throwError "unexpected logical dependencies: {dependencies}"

namespace Solidity.Frontend.Havoc.Checks

open Solidity Solidity.Frontend.Havoc

theorem partialVerificationSound_checked : Solidity.Goals.partialVerificationSound :=
  partialVerificationSound_proof

/-- A row on a body holding an assembly hole lists `havoc=assembly`, and
`--deny havoc=assembly` refuses it while `--deny havoc=external` keeps it. -/
example {C : Contract} : (HProg.hole (C := C) (Γ := []) .assembly {}).kinds = [.assembly] := rfl
example : HavocKind.allows [.assembly] [.assembly] = false ∧
    HavocKind.allows [.external] [.assembly] = true := ⟨rfl, rfl⟩

/-- Doing nothing is a run of every hole: the abstraction never excludes a
construct that turns out to be a no-op. -/
example {C : Contract} (σ : State C []) (fp : Footprint []) :
    (HProg.hole .assembly fp).Runs havoc σ (.ok ⟨σ, List.prefix_refl _⟩) :=
  .hole (fp.leaves_self σ)

/-- Any halt is a run of a hole: a reverting construct is covered. -/
example {C : Contract} (σ : State C []) (fp : Footprint []) (h : THalt) :
    (HProg.hole .external fp).Runs havoc σ (.error h) := .hole trivial

/-- A hole without storage in its footprint cannot change storage. -/
example {C : Contract} (σ : State C []) (o : Out C σ.H [])
    (h : (HProg.hole (C := C) .assembly ({} : Footprint [])).Runs havoc σ (.ok o)) :
    o.st.storage = σ.storage := by
  cases h with
  | hole hl => exact hl.2.1 rfl

end Solidity.Frontend.Havoc.Checks

namespace Solidity.Frontend.HavocPlan.Checks

open Lean (Json)
open Solidity.Frontend.HavocPlan

def ident (name src : String) : Json :=
  Json.mkObj [("nodeType", "YulIdentifier"), ("name", name), ("src", src)]

def callOf (f : String) (args : List Json) : Json :=
  Json.mkObj [("nodeType", "YulFunctionCall"),
    ("functionName", Json.mkObj [("nodeType", "YulIdentifier"), ("name", f)]),
    ("arguments", Json.arr args.toArray)]

def block (stmts : List Json) (refs : List Json) : Json :=
  Json.mkObj [("nodeType", "InlineAssembly"),
    ("AST", Json.mkObj [("nodeType", "YulBlock"), ("statements", Json.arr stmts.toArray)]),
    ("externalReferences", Json.arr refs.toArray)]

def ref (decl : Int) (src : String) (slot : Bool := false) : Json :=
  Json.mkObj [("declaration", decl), ("src", src), ("isSlot", slot), ("isOffset", false),
    ("valueSize", (1 : Nat))]

/-- `sstore(0, x)` reads `x` and writes storage; `return(0, 32)` ends the
call successfully, so it is refused. -/
def controls : Bool :=
  (assembly (block [Json.mkObj [("nodeType", "YulExpressionStatement"),
    ("expression", callOf "sstore" [ident "x" "20:1:0"])]] [ref 7 "20:1:0"])).toOption ==
    some { storage := true } &&
  (assembly (block [Json.mkObj [("nodeType", "YulExpressionStatement"),
    ("expression", callOf "return" [])]] [])).toOption == none &&
  Plan.describe { storage := true } == "havoc=assembly of {storage}"

#guard controls

end Solidity.Frontend.HavocPlan.Checks
