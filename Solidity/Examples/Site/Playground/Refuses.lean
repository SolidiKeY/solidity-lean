import Solidity.Site.Playground.Refuses

/-! Checks for `Solidity.Site.Playground.RefusesProof.refuses_all`: a contract
the shared decoder does not read, and a contract with one entry outside the
admitted fragment.

The kernel cannot run `DirectRuntime.check` (its readers are `partial`), so the
second check is stated for whatever rows a successful run returns; both refusals
of the decoder are proved by unfolding its first test, before any reader runs. -/

namespace Solidity.Examples.Site.Playground.Refuses

open Lean Solidity.Frontend Solidity.Frontend.ExecutableAst.Shared
open Solidity.Site.Playground Solidity.Site.PlaygroundDraft
open Solidity.Site.Playground.RefusesProof

/-- info: 'Solidity.Site.Playground.RefusesProof.refuses_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refuses_all

/-! ## An undecodable contract -/

/-- An interface: the decoder reads contracts only. -/
def interface : Json := Json.mkObj [("nodeType", "ContractDefinition"),
  ("contractKind", "interface"), ("nodes", Json.arr #[])]

def interfaceRequest : Json := Json.mkObj [("contract", interface)]

theorem interface_undecodable :
    contract executableReader interface = .error "inheritance or interface" := rfl

/-- The whole request fails: the page shows no verdict. -/
theorem interface_refused :
    ∃ r, Solidity.Tools.DirectRuntime.check interfaceRequest = .error r :=
  (refuses_all interfaceRequest interface rfl).1 _ interface_undecodable

example : ∃ r, pageVerdicts (Solidity.Tools.DirectRuntime.check interfaceRequest) =
    pageVerdicts (.error r) :=
  let ⟨r, h⟩ := interface_refused
  ⟨r, congrArg pageVerdicts h⟩

/-! ## One entry outside the admitted fragment -/

/-- A public constructor: the function decoder reads `kind: function` only. -/
def ctor : Json := Json.mkObj [("nodeType", "FunctionDefinition"), ("kind", "constructor"),
  ("name", ""), ("visibility", "public"), ("id", (7 : Int))]

def withCtor : Json := Json.mkObj [("nodeType", "ContractDefinition"),
  ("contractKind", "contract"), ("nodes", Json.arr #[ctor])]

def ctorRequest : Json := Json.mkObj [("contract", withCtor)]

theorem ctor_entry : entries withCtor = [ctor] := rfl

theorem ctor_not_admitted : ¬ Admitted withCtor ctor := by
  rintro ⟨_, _, _, _, hf, _⟩
  have h : function executableReader ctor withCtor.compress = .error "constructor or modifiers" :=
    rfl
  cases h.symm.trans hf

/-- The request names no function, so the constructor is not dropped: every
successful report has a row with its identity, and each such row rejects. -/
theorem ctor_refused {rows : Json}
    (h : Solidity.Tools.DirectRuntime.check ctorRequest = .ok rows) :
    (∃ row ∈ rowsOf rows, row.getObjVal? "sourceId" = .ok (7 : Int)) ∧
    ∀ row ∈ rowsOf rows, row.getObjVal? "sourceId" = .ok (7 : Int) → Rejects row :=
  have hr := (refuses_all ctorRequest withCtor rfl).2 rows h ctor
    (ctor_entry ▸ List.mem_singleton.mpr rfl) ctor_not_admitted
  ⟨hr.1 rfl rfl, hr.2⟩

/-- Such a row is shown without a verdict. -/
example {rows row : Json} (h : Solidity.Tools.DirectRuntime.check ctorRequest = .ok rows)
    (hr : row ∈ rowsOf rows) (hi : row.getObjVal? "sourceId" = .ok (7 : Int)) :
    shownOf row = .unknown :=
  rejects_unknown ((ctor_refused h).2 row hr hi)

/-- info: 'Solidity.Examples.Site.Playground.Refuses.interface_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interface_refused

/-- info: 'Solidity.Examples.Site.Playground.Refuses.ctor_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ctor_refused

end Solidity.Examples.Site.Playground.Refuses
