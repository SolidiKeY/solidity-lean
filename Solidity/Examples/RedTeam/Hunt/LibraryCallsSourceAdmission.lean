import Solidity.Examples.RedTeam.Hunt.LibraryCalls

/-!
# Source admission controls for the library-call hunt

The memory cases exercise the checked parser and Source elaborator and pin
the boundary rule for the same signatures. The accepted calls control for
qualified calls, native members of the wrong arity, and contract-scoped self-calls.
`pushAssignmentTarget` checks the left side of the invalid push assignment
at Source lvalue inference. The typed calculus run exercises three valid push spellings.
-/

namespace Solidity.Examples.RedTeam.Hunt.LibraryCallsSourceAdmission

open Solidity.Source
open Solidity.HuntLibraryCalls

private def uint : STy := .int IntTy.u256

private def memoryArray : STy := .array .memory uint none

/-- Public library calls with a memory array argument or result are outside the Source boundary. -/
theorem memoryBoundary :
    libraryBoundary [memoryArray] [] = false ∧
    libraryBoundary [] [memoryArray] = false ∧
    libraryBoundary [uint] [uint] = true := by
  decide +kernel

private def memoryLibrary : String :=
  "library L {
     function set(uint[] memory a) public pure { a[0] = 7; }
     function get() public pure returns (uint[] memory) { return new uint[](1); }
     function value(uint x) public pure returns (uint) { return x + 1; }
   }"

private def qualifiedSignatures (name : String) (args : List STy) :
    List (Option (List STy × List STy)) :=
  match Solidity.Frontend.Checked.parse (memoryLibrary ++ "contract C {}").toUTF8.data.toList with
  | .error _ => []
  | .ok unit =>
    let ctx : Source.Ctx := { env := unit.env, scope := some "C", locals := [] }
    (ctx.libraryOverloads (.ident "L") name args).map (·.fnSig ctx.env)

/-- The memory argument and result controls each have a unique candidate with that signature. -/
theorem memoryCandidates :
    qualifiedSignatures "set" [memoryArray] = [some ([memoryArray], [])] ∧
    qualifiedSignatures "get" [] = [some ([], [memoryArray])] := by
  decide +kernel

private def tryIgnoringResult (params call : String) : String :=
  "contract C { function g(" ++ params ++ ") public returns (uint) { try " ++
    call ++ " { return 1; } catch Error(string memory) { return 0; } } }"

-- The checked Source elaborator refuses a memory argument and a memory result.
#guard Text.refused (memoryLibrary ++ tryIgnoringResult "uint[] memory a" "L.set(a)")
#guard Text.refused (memoryLibrary ++ tryIgnoringResult "" "L.get()")

-- The same library and try/catch shape admit a qualified value-only call.
#guard Text.returns (memoryLibrary ++ tryIgnoringResult "uint x" "L.value(x)")
    [⟨"g(uint256)", 0, [5]⟩] [1]

-- The same qualified call cannot use an internal function as its try target.
#guard Text.refused
    ((memoryLibrary.replace "function value(uint x) public" "function value(uint x) internal") ++
      tryIgnoringResult "uint x" "L.value(x)")

-- The qualified form also admits a storage argument and preserves a revert.
#guard
  let src := Text.storageRef.replace "try s.p(x)" "try L.p(s, x)"
  src != Text.storageRef &&
    Text.returns src [⟨"g(uint256)", 0, [3]⟩, ⟨"g(uint256)", 0, [9]⟩] [3, 103]

-- A zero-argument attached call can use L.f when I.f requires one argument.
#guard Text.returns (Text.onContract.replace "function f()" "function f(uint)")
    [⟨"g(address)", 0, [3]⟩] [41]

-- Storage array push has zero- and one-argument forms. The two-argument attached call uses L.
#guard Text.returns
    ("library L {
       function push(uint[] storage, uint a, uint b) public pure returns (uint) { return a + b; }
     }" ++ Text.attempt "using L for uint[]; uint[] a;" "" "a.push(40, 2)")
    [⟨"g()", 0, []⟩] [42]

-- A library can call another library through the qualified try form.
#guard Text.returns
    ("library M { function f(uint a) external pure returns (uint) { return a + 1; } }
     library L { function k(uint a) public returns (uint) {
       try M.f(a) returns (uint r) { return r; }
       catch Error(string memory) { return 0; }
     } }" ++ Text.attempt "" "" "L.k(1)")
    [⟨"g()", 0, []⟩] [2]

-- The calling contract retains its external self-call.
#guard Text.returns
    "contract C {
       function f(uint a) external pure returns (uint) { return a + 70; }
       function g() public returns (uint) { return this.f(1); }
     }"
    [⟨"g()", 0, []⟩] [71]

private def pushAssignmentTargetOK : Bool :=
  match Solidity.Frontend.Checked.parseExpr "i++ = xs.push()".toUTF8.data.toList with
  | .ok (.assign .assign lhs (.call (.member (.ident "xs") "push") (.positional .nil))) =>
    let ctx : Source.Ctx :=
      { env := ⟨[]⟩
        scope := none
        locals := [("i", uint), ("xs", .array .storage uint none)] }
    match lhs with
    | .unarySuffix .inc (.ident "i") =>
      decide ((Typed.infer ctx lhs).map Sigma.fst = some uint) && (LVal.infer ctx lhs).isNone &&
        decide ((LVal.infer ctx (.ident "i")).map Sigma.fst = some uint)
    | _ => false
  | _ => false

/-- The parser reads `i++ = xs.push()` as assignment. Its left side has a value type, but no
Source lvalue derivation is inferred. The plain `i` does have one. -/
theorem pushAssignmentTarget : pushAssignmentTargetOK = true := by
  decide +kernel

open scoped Solidity.Scoped

private def PushControls : Contract := contract!{ uint[] xs; }

-- The typed elaborator and interpreter preserve a bound slot, push as a target, and push with a value.
#guard runs (sol[PushControls]{
  uint i = 9;
  i = xs.push();
  xs.push() = i + 2;
  xs.push(i + 3);
  assert(i == 0 && xs[0] == 0 && xs[1] == 2 && xs[2] == 3);
})

open Lean Elab Command in
run_elab do
  for target in [``memoryBoundary, ``memoryCandidates, ``pushAssignmentTarget] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Hunt.LibraryCallsSourceAdmission
