import Solidity.Frontend.Static.UnitsExamples

/-!
# Mutation kills: overload resolution

Each theorem states a property of `accepts` (`Frontend/Static/Overloads.lean`) that
fails under a one-change mutant of that definition, although every module that can see
the definition still checked under it (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).

`accepts_iff` is solc's documented candidate rule with the model's `STy.implicit` as the
conversion: a function whose signature elaborates is an overload candidate exactly when
there are as many arguments as parameters and each converts implicitly to its parameter.
`STy.implicit` is stricter than solc on function types (it asks for equal mutability).
The other theorems are one call each; solc 0.8.38 gives the same verdict on each program:

| Theorem | Call | solc |
|---|---|---|
| `derived_selects_base` | `f(b)`, `b` of a contract derived from `A`; `f(A)`, `f(uint256)` | accepted, `f(A)` |
| `extra_argument_refused` | `f(x, x)`, `x` a `uint16`; `f(uint8)`, `f(uint16)` | refused, 9322 |
| `mapping_struct_not_copied` | `f(k)`, `k` a storage struct holding a mapping; `f(K memory)` | refused, 4061 (the declaration) |
| the same | the same with `f(K storage)` | accepted |
| `unknown_type_refused` | `f(1)`; `f(Missing)` | refused, 7920 (the declaration) |
-/

namespace Solidity.Examples.MutationKills.FrontendStatic

open Solidity.Source Solidity.Frontend.Static Solidity.Frontend.Static.UnitsExamples

/-- **Overload candidates**: a function accepts the arguments exactly when its signature
elaborates, there are as many arguments as parameters, and each argument converts
implicitly to its parameter. -/
theorem accepts_iff {E : Env} {isBase : DeclName → DeclName → Bool} {mapFree : DeclName → Bool}
    {σs : List STy} {d : Decl} : accepts E isBase mapFree σs d = true ↔
      ∃ ps, paramsOf E d = some ps ∧ σs.length = ps.length ∧
        ∀ p ∈ σs.zip ps, p.1.implicit isBase mapFree p.2 = true := by
  unfold accepts
  cases paramsOf E d <;> simp [argsFit]

/-- The overload of `f` that a call in contract `C` with these argument types selects. -/
def selected (u : Syn .unit) (σs : List STy) : Option Decl :=
  selectOverload u.env u.env.isBase u.env.mapFree (u.env.inheritedFns "C" "f") σs

/-- `T loc v` as a parameter, `T` a name. -/
def namedParam (T : String) (loc : Option DataLoc) : Syn .param :=
  .param (.userType ⟨T, []⟩) loc (some "v")

/-- `contract A {} contract B is A {}
contract C { function f(A v) internal virtual {} function f(uint256 v) internal virtual {} }` -/
def derivedUnit : Syn .unit := mkUnit [emptyContract "A",
  .contract false "B" .none (.cons (.inherit ⟨"A", []⟩ .none) .nil) .nil,
  .contract false "C" .none .nil
    (.cons (fn "f" (namedParam "A" none)) (.cons (fn "f" (intParam 256 (by decide))) .nil))]

/-- A contract is an argument for a parameter of its base contract's type. -/
theorem derived_selects_base :
    ((selected derivedUnit [.contract ⟨none, "B"⟩]).bind (paramsOf derivedUnit.env)).map
      (STy.sameList [.contract ⟨none, "A"⟩]) = some true := by decide

/-- One argument too many: neither `f(uint8)` nor `f(uint16)` takes two `uint16`. -/
theorem extra_argument_refused : (selected overloadUnit [u16, u16]).isNone = true := by decide

/-- `struct K { uint256 a; mapping(uint256 => uint256) m; }
contract C { function f(K loc v) internal virtual {} }` -/
def keyedUnit (loc : DataLoc) : Syn .unit := mkUnit [
  .topPart (.struct "K" (.structMember (.elem (.int false 256 (by decide))) "a")
    (.cons (.structMember (.mapping (.elem (.int false 256 (by decide)) (by decide)) none
      (.elem (.int false 256 (by decide))) none) "m") .nil)),
  .contract false "C" .none .nil (.cons (fn "f" (namedParam "K" (some loc))) .nil)]

/-- A storage struct holding a mapping is passed by reference, never copied to memory. -/
theorem mapping_struct_not_copied :
    (selected (keyedUnit .storage) [.struct .storage ⟨none, "K"⟩]).isSome = true ∧
    (selected (keyedUnit .memory) [.struct .storage ⟨none, "K"⟩]).isNone = true := by decide

/-- `contract C { function f(Missing v) internal virtual {} }`, `Missing` undeclared. -/
def unknownUnit : Syn .unit := mkUnit [
  .contract false "C" .none .nil (.cons (fn "f" (namedParam "Missing" none)) .nil)]

/-- A function with an undeclared parameter type is found but does not take the call. -/
theorem unknown_type_refused :
    (unknownUnit.env.inheritedFns "C" "f").length = 1 ∧
    (selected unknownUnit [.rational (Q.ofInt 1)]).isNone = true := by decide

/-- info: 'Solidity.Examples.MutationKills.FrontendStatic.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepts_iff
/-- info: 'Solidity.Examples.MutationKills.FrontendStatic.derived_selects_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms derived_selects_base
/-- info: 'Solidity.Examples.MutationKills.FrontendStatic.extra_argument_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms extra_argument_refused
/-- info: 'Solidity.Examples.MutationKills.FrontendStatic.mapping_struct_not_copied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms mapping_struct_not_copied
/-- info: 'Solidity.Examples.MutationKills.FrontendStatic.unknown_type_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unknown_type_refused

end Solidity.Examples.MutationKills.FrontendStatic
