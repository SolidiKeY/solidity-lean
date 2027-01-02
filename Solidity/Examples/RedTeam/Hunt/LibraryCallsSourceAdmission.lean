import Solidity.Examples.RedTeam.Hunt.LibraryCalls

/-!
# Source admission controls for the library-call hunt

The memory cases exercise the checked parser and Source elaborator and pin
the boundary rule for the same signatures. The accepted calls control for
qualified calls, native members of the wrong arity, and contract-scoped self-calls.
`pushAssignmentTarget` checks the left side of the invalid push assignment
at Source lvalue inference. The v2 checks exercise library admission and the push
expression guard. The typed calculus run exercises three valid push spellings.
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

private def sourceCtx (src scope : String) (locals : List (String × STy)) : Option Source.Ctx :=
  match Solidity.Frontend.Checked.parse src.toUTF8.data.toList with
  | .error _ => none
  | .ok unit => some { env := unit.env, scope := some scope, locals }

private def rejectsCollision (src receiver member : String) (ty : STy) (args : List STy) : Prop :=
  let ctx := (sourceCtx src "C" [(receiver, ty)]).getD { env := ⟨[]⟩, scope := none, locals := [] }
  (ctx.libraryOverloads (.ident receiver) member (ty :: args)).map (·.scope) = [some "L"] ∧
  ctx.libraryOverloadsV2 (.ident receiver) member (ty :: args) = []

/-- A fitting attached library candidate is refused when the native member also fits. -/
theorem attachedCollisions :
    rejectsCollision Text.onContract "x" "f" (.contract ⟨none, "I"⟩) [] ∧
    rejectsCollision Text.onAddress "x" "transfer" (.address true) [uint] ∧
    rejectsCollision Text.onArray "a" "push" (.array .storage uint none) [uint] ∧
    rejectsCollision Text.onStruct "s" "f" (.struct .storage ⟨some "L", "T"⟩) [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by decide +kernel, Source.Ctx.libraryOverloadsV2_refused (by decide +kernel)⟩

private def wrongArityOverload : Prop :=
  let ty := STy.contract ⟨none, "I"⟩
  let src := "interface I { function f(uint) external returns (uint); }
    library L { function f(I) public pure returns (uint) { return 41; } }
    contract C { using L for I; }"
  let ctx := (sourceCtx src "C" [("x", ty)]).getD { env := ⟨[]⟩, scope := none, locals := [] }
  (ctx.libraryOverloads (.ident "x") "f" [ty]).map (·.scope) = [some "L"] ∧
  ctx.libraryOverloadsV2 (.ident "x") "f" [ty] = ctx.libraryOverloads (.ident "x") "f" [ty]

/-- A same-name native function of the wrong arity does not displace the library candidate. -/
theorem wrongArityPreservesOverload : wrongArityOverload := by
  exact ⟨by decide +kernel, Source.Ctx.libraryOverloadsV2_eq_v1 (by decide +kernel)⟩

private def callLocals : List (String × STy) := [("a", uint)]

private def thisCall : Syn .expr :=
  .call (.member (.ident "this") "f") (.positional (.cons (.ident "a") .nil))

-- The same expression has a v1 witness in the library but is refused by v2.
#guard (sourceCtx Text.throughThis "L" callLocals).any fun ctx =>
  (Typed.infer ctx thisCall).isSome && (Typed.inferV2 ctx thisCall).isNone

private def contractThisCallPreserved : Prop :=
  let ctx := (sourceCtx Text.throughThis "C" callLocals).getD { env := ⟨[]⟩, scope := none, locals := [] }
  (Typed.infer ctx thisCall).isSome = true ∧ Typed.inferV2 ctx thisCall = Typed.infer ctx thisCall

/-- The contract's external self-call keeps its original typing witness. -/
theorem contractThisCallV2 : contractThisCallPreserved := by
  exact ⟨by decide +kernel, Typed.inferV2_eq_v1 (by decide +kernel)⟩

-- For the library self-call, the bridge exposes the expression guard independently of typing.
example (r : Inferred ((sourceCtx Text.throughThis "L" callLocals).getD
    { env := ⟨[]⟩, scope := none, locals := [] }) thisCall) :
    let ctx := (sourceCtx Text.throughThis "L" callLocals).getD
      { env := ⟨[]⟩, scope := none, locals := [] }
    Typed.inferV2 ctx thisCall = some r ↔
      thisCall.expressionAdmissionOKV2 ctx = true ∧ Typed.infer ctx thisCall = some r := by
  exact Typed.inferV2_some_iff

private def tryAdmission (src scope receiver member : String) (locals : List (String × STy))
    (args : Syn (.list .expr)) : Option (Bool × Bool) :=
  (sourceCtx src scope locals).map fun ctx =>
    let stmt : Syn (.stmt .body) :=
      .tryStmt (.call (.member (.ident receiver) member) (.positional args)) .nil (.block .nil)
        (.catchSig (some "Error") (.param (.elem .string) (some .memory) none) .nil (.block .nil)) .nil
    ((StmtD.infer ctx locals stmt).isSome, (StmtD.inferV2 ctx locals stmt).isSome)

-- The try bridge relates each v2 derivation to the same v1 witness and its admission guard.
example {C : Source.Ctx} {L : List (String × STy)} {s : Syn (.stmt .body)}
    {r : StmtInferred C L s} :
    StmtD.inferV2 C L s = some r ↔
      StmtD.infer C L s = some r ∧ r.2.admissionOKV2 = true := by
  exact StmtD.inferV2_some_iff

-- A unique qualified value target is admitted when its v2 target guard succeeds.
example {C : Source.Ctx} {d : Decl}
    (ok : C.libraryTargetOKV2 (.ident "L") "value" [uint] = true)
    (overload : C.libraryOverloads (.ident "L") "value" [uint] = [d])
    (signature : d.fnSig C.env = some ([uint], [uint])) :
    C.admitLibraryCallV2 (.ident "L") "value" [uint] = some d := by
  simpa [libraryBoundary, uint] using Ctx.admitLibraryCallV2_eq ok overload signature

-- The canonical try has a v1 witness in each case. V2 refuses the four native collisions.
#guard tryAdmission Text.onContract "C" "x" "f" [("x", .contract ⟨none, "I"⟩)] .nil ==
  some (true, false)
#guard tryAdmission Text.onAddress "C" "x" "transfer" [("x", .address true), ("a", uint)]
  (.cons (.ident "a") .nil) == some (true, false)
#guard tryAdmission Text.onArray "C" "a" "push" [("a", .array .storage uint none), ("x", uint)]
  (.cons (.ident "x") .nil) == some (true, false)
#guard tryAdmission Text.onStruct "C" "s" "f" [("s", .struct .storage ⟨some "L", "T"⟩)] .nil ==
  some (true, false)

-- The qualified try is refused in L and keeps an admission in C.
#guard tryAdmission Text.throughName "L" "L" "f" callLocals (.cons (.ident "a") .nil) == some (true, false)
#guard tryAdmission Text.throughName "C" "L" "f" callLocals (.cons (.ident "a") .nil) == some (true, true)

-- V2 retains the memory boundary and the qualified value and storage targets.
#guard (sourceCtx (memoryLibrary ++ "contract C {}") "C" []).any fun ctx =>
  (ctx.admitLibraryCallV2 (.ident "L") "set" [memoryArray]).isNone &&
  (ctx.admitLibraryCallV2 (.ident "L") "get" []).isNone &&
  (ctx.admitLibraryCallV2 (.ident "L") "value" [uint]).isSome
#guard (sourceCtx Text.storageRef "C" []).any fun ctx =>
  (ctx.admitLibraryCallV2 (.ident "L") "p" [.struct .storage ⟨some "L", "T"⟩, uint]).isSome

private def wildcardParameters (ctx : Source.Ctx) (f : String) (ty : STy) : List (List STy) :=
  (ctx.libraryOverloadsV2 (.ident "x") f [ty]).filterMap fun d => (d.fnSig ctx.env).map Prod.fst

#guard (sourceCtx (Text.overloads "uint8 x" "x.o()") "C" []).any fun ctx =>
  let signed := STy.int ⟨true, 256, by decide⟩
  let small := STy.int IntTy.u8
  decide (wildcardParameters ctx "o" uint = [[uint]]) &&
  decide (wildcardParameters ctx "o" signed = [[signed]]) &&
  decide (1 < (wildcardParameters ctx "o" small).length) &&
  (ctx.admitLibraryCallV2 (.ident "x") "o" [small]).isNone &&
  decide (wildcardParameters ctx "w" small = [[uint]])

#guard (sourceCtx (Text.one ++ Text.attempt "using L for uint;" "uint8 x" "x.f()") "C" []).any
    fun ctx =>
  (ctx.admitLibraryCallV2 (.ident "x") "f" [uint]).isSome &&
  (ctx.libraryOverloadsV2 (.ident "x") "f" [.int IntTy.u8]).isEmpty &&
  match ctx.libraryArgs (.ident "L") (.cons (.ident "a") .nil),
        ctx.libraryArgs (.ident "x") (.cons (.ident "a") .nil) with
  | .cons (.ident "a") .nil, .cons (.ident "x") (.cons (.ident "a") .nil) => true
  | _, _ => false

-- The library retains its context expressions and refuses the standalone qualified call.
#guard (sourceCtx Text.context "L" []).any fun ctx =>
  ["address(this)", "msg.sender"].all fun text =>
    (Solidity.Frontend.Checked.parseExpr text.toUTF8.toList).toOption.any fun expr =>
      (Typed.inferV2 ctx expr).isSome
#guard (sourceCtx Text.throughName "C" callLocals).any fun ctx =>
  (Typed.inferV2 ctx (.call (.member (.ident "L") "f") (.positional (.cons (.ident "a") .nil)))).isNone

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

private def pushExpressionAdmission (src : String) : Option Bool :=
  (Solidity.Frontend.Checked.parseExpr src.toUTF8.toList).toOption.map fun e =>
    e.expressionAdmissionOKV2 {
      env := ⟨[]⟩
      scope := some "C"
      locals := [("i", uint), ("xs", .array .storage uint none)] }

-- This checks the Source guard. Typed elaboration of a whole assignment is a separate path.
#guard ["i++ = xs.push()", "i = xs.push()", "xs.push() = i", "xs.push(i)"].map
  pushExpressionAdmission == [some false, some true, some true, some true]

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
  for target in [``memoryBoundary, ``memoryCandidates, ``pushAssignmentTarget,
      ``attachedCollisions, ``wrongArityPreservesOverload, ``contractThisCallV2] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Hunt.LibraryCallsSourceAdmission
