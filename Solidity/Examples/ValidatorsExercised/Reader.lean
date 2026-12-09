import Solidity.Correctness.Frontend.ValidatorsExercised.Reader

/-! Controls for `readerChecks` on small solc ASTs: an accepted contract, a constructor
refusal with an initializer gap, a refused body and a missing contract; then a use. -/
namespace Solidity.Examples.ValidatorsExercised.Reader
open Lean Solidity.Frontend

def params : Json := Json.mkObj [("nodeType", "ParameterList"), ("parameters", Json.arr #[])]
def block : Json := Json.mkObj [("nodeType", "Block"), ("statements", Json.arr #[])]

def function (id : Int) (kind name : String) : Json := Json.mkObj
  [("nodeType", "FunctionDefinition"), ("id", id), ("kind", kind), ("name", name),
   ("visibility", "public"), ("stateMutability", "nonpayable"), ("parameters", params),
   ("returnParameters", params), ("modifiers", Json.arr #[]), ("body", block)]

def unit (members : Array Json) : Json := Json.mkObj
  [("nodeType", "SourceUnit"), ("id", (100 : Int)), ("nodes", Json.arr #[Json.mkObj
    [("nodeType", "ContractDefinition"), ("id", (1 : Int)), ("name", "C"),
     ("contractKind", "contract"), ("baseContracts", Json.arr #[]),
     ("linearizedBaseContracts", Json.arr #[(1 : Int)]), ("nodes", Json.arr members)]])]

def accepted : Json := unit #[function 2 "function" "f"]

def uintTy : Json := Json.mkObj [("nodeType", "ElementaryTypeName"), ("name", "uint256")]
def refusedVar : Json := Json.mkObj
  [("nodeType", "VariableDeclaration"), ("id", (3 : Int)), ("name", "x"), ("stateVariable", true),
   ("mutability", "mutable"), ("visibility", "internal"), ("typeName", uintTy),
   ("value", Json.mkObj [("nodeType", "Mystery"), ("id", (4 : Int))])]
def refused : Json := unit #[refusedVar, function 5 "constructor" ""]

/-- A function whose body holds a statement the reader does not know. -/
def refusedBody : Json := unit #[(function 6 "function" "g").setObjVal! "body" (Json.mkObj
  [("nodeType", "Block"), ("statements", Json.arr #[Json.mkObj [("nodeType", "Mystery")]])])]

/-- A Boolean approximation of the three `ReaderRetainsChecks` clauses (the declaration
clauses are checked by name only), decided on one record. -/
def retains (c : SolcContract) : Bool :=
  c.funs.all (fun f => f.body.toOption.isNone ||
    (f.sourceScope.diagnostic?.isNone && f.sourceDecl.isSome)) &&
  (c.funs ++ c.ctor.toList).all (fun f => f.sourceDecl.isNone ||
    (c.sourceDecls.map (·.1)).contains f.name) &&
  (c.initGap.isNone || (c.initMembers == c.members &&
    c.ctor.any fun ctor => ctor.body.toOption.isNone))

/-- `readContract` runs partial helpers, so the controls are evaluated, not kernel-checked. -/
def check (ast : Json) (p : SolcContract → Bool) : Bool :=
  match readContract ast "C" [] with
  | .ok c => c.name == "C" && retains c && p c
  | .error _ => false

-- accepted: the body reads, its scope has no diagnostic and its declaration is recorded
#guard check accepted fun c => c.funs.map (·.name) == ["f"] &&
  c.funs.all (fun f => f.body.toOption.isSome && f.sourceScope.diagnostic?.isNone) &&
  c.sourceDecls.map (·.1) == ["f"] && c.initGap.isNone && c.ctor.isNone
-- constructor refusal: the initializer gap keeps `members` and refuses the constructor body
#guard check refused fun c => c.initGap.isSome && c.initMembers == c.members &&
  c.members == ["uint «x»;"] && c.sourceDecls.map (·.1) == ["constructor"] &&
  c.ctor.any fun ctor => ctor.name == "constructor" && ctor.body.toOption.isNone
-- a refused body is retained as a refusal, with its declaration still recorded
#guard check refusedBody fun c => c.funs.map (·.name) == ["g"] &&
  c.funs.all (fun f => f.body.toOption.isNone && f.sourceDecl.isSome) && c.initGap.isNone
-- a missing contract is no result at all
#guard (readContract accepted "D" []).toOption.isNone

/-- A use: whatever the reader returns for the refusing unit carries the requested name,
and an initializer gap in it comes with a refused constructor body. -/
example (c : SolcContract) (h : readContract refused "C" [] = .ok c) :
    c.name = "C" ∧ ∀ gap, c.initGap = some gap →
      ∃ ctor, c.ctor = some ctor ∧ ∃ refusal, ctor.body = .error refusal :=
  have checks := ValidatorsExercised.readerChecks _ _ _ _ _ _ _ _ _ _ _ _ _ _ c h
  ⟨checks.1, fun gap hgap => (checks.2.2.2 gap hgap).2⟩

end Solidity.Examples.ValidatorsExercised.Reader
