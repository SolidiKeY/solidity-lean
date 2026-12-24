import Solidity.Examples.RedTeam.Source.Run
import Solidity.Frontend.OverrideValidation.Validator
import Solidity.Frontend.Static.InheritanceExamples
import Solidity.Frontend.Static.Overloads
import Solidity.Lowering.P8.SourceMetadata
import Solidity.Lowering.P9.InferenceCuts

/-!
# Frontend hunt: inheritance, overloads and overrides

Three checks are attacked. `unitCheck` (`Solidity/Lowering/P8/SourceMetadata.lean`) is the wired one:
typing, static checks and `InheritanceOK`. `validateB` is the independent override validator, which
nothing wires in. `answer` elaborates and runs source text with the source semantics. The outside
source is solc 0.8.38 (`soljson-v0.8.38+commit.1835d247`), its errors by number, and its code (legacy
and via-IR) on `@ethereumjs/evm`. Sections are those of the Solidity documentation, "Contracts".
`super` and overloads of solc-imported ASTs are resolved by solc itself and are not attacked here.

| Point | solc's rule | Section | Verdict |
|---|---|---|---|
| 1 | `super.f` calls the next `f` in the linearization of the deployed contract, a sibling in a diamond | Inheritance; Multiple Inheritance and Linearization | same linearization (`diamond_chain`); `super` calls refused (`super_refused`) |
| 2 | a call that fits several overloads, inherited ones included, is an error | Function Overloading: Overload Resolution and Argument Matching | agrees in one contract (`overloads_agree`); **finding A** across contracts |
| 3 | a private function is called only from its own contract; solc still rejects its redeclaration in a derived one | Visibility and Getters: Function Visibility; Function Overriding | **finding B** |
| 4 | `override(…)` names exactly the contracts whose function is overridden directly (the first definition on each path of bases); it is required if there are several | Function Overriding | agrees (`lists_agree`) |
| 5 | a public state variable may override an external function; its getter then answers | Function Overriding; Getter Functions | **finding C**; a recorded gap (`getter_gap`) |
| 6 | only `external` may become `public`; nonpayable may become `view` or `pure`, `view` may become `pure` | Function Overriding | agrees (`mutability_agrees`; `visibility_agrees` for `public`, `external`, `internal`); **finding D** on data locations |

## A. An inherited overload is not seen (`hidden_accepted`, `hidden_ambiguous`)

**Culprit.** `Solidity/Source/Resolve.lean`, `Env.lookup`: it stops at the first contract that declares
the name, so `Γ.functions` holds `B.f(uint256)` and not `A.f(uint8)`. `f(7)` is accepted and runs `B.f`;
solc: 4487, "No unique declaration found after argument-dependent lookup". `Env.inheritedFns` is the
right set, and `UnitsExamples.crossBase_s01` shows the short lookup; new here is that the wired check
accepts a program solc rejects. **Suggested fix.** When the name
resolves to functions of a contract, take them from `Env.inheritedFns`; keep locals and file-level
functions as they are.

## B. A private call runs the derived contract's function (`private_resolves_to_derived`)

**Culprit.** `Solidity/Source/Eval.lean`, `Env.fnIn` and `Glob.dispatchFn`: the dispatch along the
linearization does not skip private functions. `Solidity/Source/Inheritance.lean`,
`Env.inheritedVersion`, does skip them, so `InheritanceOK` sees no override. solc rejects the hierarchy
(9456 and 4334; 6480 for two bases, `private_siblings_accepted`). The model accepts it, and the call
that names `A.f` (`private_named`) runs `B.f` and returns 2. The validator refuses it
(`private_validator_refuses`). **Suggested fix.** Compare private functions too in `InheritanceOK`, as
`OverrideFrontier` does, and never dispatch a call of a private function.

## C. The overridden function answers for the getter (`getter_resolves_to_base`)

**Culprit.** `Solidity/Source/Eval.lean`, `dispatch`: `pickFn` is tried before `pickGetter`, and
`Env.exposed` lists the function of a base also when a public state variable overrides it. The
hierarchy is valid, and accepted. solc's code returns 2 from `x()`; the model returns 1. With an
interface, whose function has no body, the run is right. **Suggested fix.** Search functions and
getters together, contract by contract.

## D. A changed data location is accepted (`location_accepted`)

**Culprit.** `Solidity/Source/Inheritance.lean`, `FnOverrideOK`: signatures are compared up to
locations, also when the base function is not `external`. solc: 7723. The validator has the rule in
`PairTypes`. Only a parameter is tested here. **Suggested fix.** Add the location condition of
`PairTypes` to `FnOverrideOK`.

The run results (`answer`) and the validator's verdicts that no theorem states are evaluated by
`#guard`; the theorems are checked by the kernel.
-/

namespace Solidity.HuntInheritanceOverrides

open Solidity.Source Solidity.Frontend.Static Solidity.Frontend.OverrideValidation
open Solidity.Source.SemanticsExamples (toyFixed word selOf)
open Solidity.Frontend.Static.InheritanceExamples (A B u256T u8T p rU con mkUnit res num arrP)
open Solidity.Lowering.P8.SourceMetadata (unitCheck)
open Solidity.Lowering.P9 (InferenceCuts.body_some)
open Solidity.Examples.RedTeam.Source (run ret Call)
open Solidity.Roadmap (Outcome)

/-- `f(args)` -/
def call (f : Syn .expr) (args : List Nat := []) : Syn .expr :=
  .call f (.positional (args.foldr (fun n acc => .cons (num n) acc) .nil))

def one (t : Syn .typeName) : Syn (.list .param) := .cons (p t) .nil

/-- `function n(ps) vis mu virtual? override? returns (uint256) { return e; }` -/
def fn (n : String) (ps : Syn (.list .param)) (vis : Visibility) (e : Syn .expr)
    (mu : Option Source.Mutability := some .pure) (virt : Bool := false)
    (ov : Option (List IdPath) := none) : Syn (.part false) :=
  .function (.ident n) ps (some vis) mu .nil virt ov rU
    (.some (.block (.cons (.stmtItem (.returnStmt (.some e))) .nil)))

/-- `contract A { b }  contract B is A { d }` -/
def pair (b d : List (Syn (.part false))) : Syn .unit := mkUnit [con false "A" [] b, con false "B" ["A"] d]

/-- `src` parses to `u`. -/
def reads (src : String) (u : Syn .unit) : Bool :=
  match Solidity.Frontend.Checked.parse src.toUTF8.toList with
  | .ok u' => decide (u' = u)
  | .error _ => false

/-- The answer to `sig` of a fresh `c`, from source text, when both pipelines agree. -/
def answer (src c sig : String) : Option Outcome :=
  match run .legacy src c [⟨sig, 0, []⟩], run .viaIR src c [⟨sig, 0, []⟩] with
  | some [_, o], some [_, o'] => if o = o' then some o else none
  | _, _ => none

/-- The run's globals of a unit: its elaborated program, no outside code. -/
def glob (u : Syn .unit) : Glob u.env :=
  ⟨progOf u.env, .legacy, toyFixed, fun _ => word 0, fun _ _ => false, fun _ => .answer (.success []), word 0⟩

theorem body_isSome {E : Env} {d : Decl} {f : Frame} (hf : d.frame? E = some f)
    (hi : (ItemsD.infer (f.ctx E d.scope) f.locals f.body).isSome = true) (hm : d.modInvs = .nil) :
    ((progOf E).body d).isSome = true := by
  have h := InferenceCuts.body_some E d f hf hi (by rw [hm, Syn.invList])
  simpa only [progOf, Option.isSome_map] using h

/-- A redeclaration of a direct base's callable that the validator's edge check refuses. -/
theorem incompatible_refused {E : Env} (c key owner f : Node E)
    (hc : (contractB c.decl && (family key.decl).isSome && ownB E c key && baseEdgeB E c owner &&
      overrideOwnB E key owner f && !compatibleB E f.decl key.decl) = true) : ¬ OverrideGraphOK E := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  intro h
  have hf : OverrideFrontier E c key f :=
    ⟨owner, owner, baseEdgeB_iff.mp h4, overrideOwnB_iff.mp h5, .done⟩
  have := compatibleB_iff.mpr ((h.overrides c h1 key h2 (ownB_iff.mp h3)).2.1 f hf)
  rw [h6] at this
  cases this

/-- A redeclaration of a direct base contract's callable without `override`. -/
theorem missing_refused {E : Env} (c key owner f : Node E)
    (hc : (contractB c.decl && (family key.decl).isSome && ownB E c key && baseEdgeB E c owner &&
      overrideOwnB E key owner f && E.scopeKind f.decl.scope != some .interface &&
      (overridePaths key.decl).isNone) = true) : ¬ OverrideGraphOK E := by
  simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  intro h
  have hf : OverrideFrontier E c key f :=
    ⟨owner, owner, baseEdgeB_iff.mp h4, overrideOwnB_iff.mp h5, .done⟩
  have hl := (h.overrides c h1 key h2 (ownB_iff.mp h3)).1
  unfold OverrideLists at hl
  rw [h7] at hl
  rcases hl with hl | ⟨g, _, _, hi, hu⟩
  · exact hl ⟨f, hf⟩
  · exact h6 (hu f hf ▸ hi)

/-! ## Point 1 -/

/-- `D is B, C` over `A`; `C.f` and `D.f` return `e`. -/
def diamond (e : Syn .expr) : Syn .unit := mkUnit [
  con false "A" [] [fn "f" .nil .pub (num 1) (some .pure) true],
  con false "B" ["A"] [fn "f" .nil .pub (num 2) (some .pure) true (some [])],
  con false "C" ["A"] [fn "f" .nil .pub e (some .pure) true (some [])],
  con false "D" ["B", "C"] [fn "f" .nil .pub e (some .pure) false (some [B, ⟨"C", []⟩])]]
def superF : Syn .expr := call (.member (.ident "super") "f")

/-- solc's `linearizedBaseContracts`: after `C` comes its sibling `B`, not its base `A`. -/
theorem diamond_chain : (diamond superF).env.linearize "D" = some ["D", "C", "B", "A"] := by decide +kernel

/-- The hierarchy passes; the unit is refused, and only for its `super` calls. -/
theorem super_refused : inheritanceB (res (diamond superF)) = true ∧
    unitCheck (res (diamond superF)) = false ∧ unitCheck (res (diamond (num 3))) = true := by decide +kernel

def superSrc : String := "
contract A { function f() public pure virtual returns (uint256) { return 1; } }
contract B is A { function f() public pure virtual override returns (uint256) { return 2; } }
contract C is A { function f() public pure virtual override returns (uint256) { return super.f(); } }
contract D is B, C { function f() public pure override(B, C) returns (uint256) { return super.f(); } }"
#guard reads superSrc (diamond superF)
#guard answer superSrc "D" "f()" == none

/-! ## Point 2 -/

/-- `f(uint8)` and `f(uint256)` in one contract, called with a literal. -/
def overloads (n : Nat) : Syn .unit := mkUnit [con false "C" [] [fn "f" (one u8T) .internal (num 1),
  fn "f" (one u256T) .internal (num 2), fn "g" .nil .pub (call (.ident "f") [n])]]

/-- `f(7)` fits both and is refused; `f(300)` fits one. -/
theorem overloads_agree : unitCheck (res (overloads 7)) = false ∧ unitCheck (res (overloads 300)) = true := by
  decide +kernel

/-- The same overloads, `f(uint8)` in the base contract. -/
def hiddenUnit (n : Nat) : Syn .unit := pair [fn "f" (one u8T) .internal (num 1)]
  [fn "f" (one u256T) .internal (num 2), fn "g" .nil .pub (call (.ident "f") [n])]
def hiddenSrc : String := "
contract A { function f(uint8) internal pure returns (uint256) { return 1; } }
contract B is A { function f(uint256) internal pure returns (uint256) { return 2; }
                  function g() public pure returns (uint256) { return f(7); } }"

/-- **Finding.** solc rejects `f(7)` in `B` (4487); the wired check accepts it. -/
theorem hidden_accepted : unitCheck (res (hiddenUnit 7)) = true := by decide +kernel

/-- Typing sees `B.f` alone; of the inherited set both overloads accept `7`, so none is selected. -/
theorem hidden_ambiguous :
    let E := (hiddenUnit 7).env
    let fits := accepts E E.isBase E.mapFree [.rational (Q.ofInt 7)]
    (E.lookup (some "B") "f").map Decl.scope = [some "B"] ∧
      ((E.inheritedFns "B" "f").filter fits).map Decl.scope = [some "B", some "A"] ∧
      (selectOverload E E.isBase E.mapFree (E.inheritedFns "B" "f") [.rational (Q.ofInt 7)]).isNone = true := by
  decide +kernel

/-- `f(300)` fits `B.f` only: accepted, as by solc. -/
theorem hidden_wide_ok : unitCheck (res (hiddenUnit 300)) = true := by decide +kernel

#guard reads hiddenSrc (hiddenUnit 7)
#guard answer hiddenSrc "B" "g()" == some (ret 2)

/-! ## Point 3 -/

def privateUnit : Syn .unit :=
  pair [fn "f" .nil .priv (num 1), fn "g" .nil .pub (call (.ident "f"))] [fn "f" .nil .priv (num 2)]
def privateSrc : String := "
contract A { function f() private pure returns (uint256) { return 1; }
             function g() public pure returns (uint256) { return f(); } }
contract B is A { function f() private pure returns (uint256) { return 2; } }"
def privateA : Decl := ⟨.function, "f", some "A", false, fn "f" .nil .priv (num 1)⟩
def privateB : Decl := ⟨.function, "f", some "B", false, fn "f" .nil .priv (num 2)⟩

/-- **Finding.** solc rejects `B.f` (9456, 4334); the wired check accepts it. -/
theorem private_accepted : unitCheck (res privateUnit) = true := by decide +kernel

/-- In `A`, `f` names `A`'s private function and nothing else. -/
theorem private_named : privateUnit.env.lookup (some "A") "f" = [privateA] := by decide +kernel

/-- **Wrong resolution.** In a deployed `B`, the call of `A`'s private `f` runs `B`'s private `f`. -/
theorem private_resolves_to_derived : (glob privateUnit).dispatchFn "B" privateA = privateB := by
  have h : ((progOf privateUnit.env).body privateB).isSome = true :=
    body_isSome (f := (privateB.frame? privateUnit.env).get (by rfl)) rfl (by decide +kernel) rfl
  have hs : privateA.fnSig privateUnit.env = some ([], [.int IntTy.u256]) := rfl
  have hl : privateUnit.env.linearize "B" = some ["B", "A"] := by decide +kernel
  have hb : privateUnit.env.fnIn "B" "f" [] = [privateB] := by decide +kernel
  have hn : privateA.name = "f" := rfl
  unfold Glob.dispatchFn
  simp only [hs, hl, hn, Option.getD_some, List.findSome?_cons, hb, List.find?_cons, glob, h]
  rfl

/-- The independent validator refuses the hierarchy. -/
theorem private_validator_refuses : ¬ OverrideGraphOK privateUnit.env :=
  incompatible_refused ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel)

/-- Two bases with a private `f` each: solc 6480, accepted here. -/
theorem private_siblings_accepted : unitCheck (res (mkUnit [con false "A" [] [fn "f" .nil .priv (num 1)],
    con false "B" [] [fn "f" .nil .priv (num 2)], con false "D" ["A", "B"] []])) = true := by decide +kernel

#guard reads privateSrc privateUnit
#guard answer privateSrc "B" "g()" == some (ret 2)

/-! ## Point 4 -/

/-- `D is A, B, C`, where `A` and `B` declare `f`, `C` is empty and `D.f` has the list `ps`. -/
def listed (ps : List String) : Syn .unit := mkUnit [
  con false "A" [] [fn "f" .nil .pub (num 1) (some .pure) true],
  con false "B" [] [fn "f" .nil .pub (num 2) (some .pure) true], con false "C" [] [],
  con false "D" ["A", "B", "C"] [fn "f" .nil .pub (num 3) (some .pure) false (some (ps.map (⟨·, []⟩)))]]
/-- `override(ps)` in `D is B`, `B is A`, where all three declare `f`. -/
def skipped (ps : List String) : Syn .unit := mkUnit [
  con false "A" [] [fn "f" .nil .pub (num 1) (some .pure) true],
  con false "B" ["A"] [fn "f" .nil .pub (num 2) (some .pure) true (some [])],
  con false "D" ["B"] [fn "f" .nil .pub (num 3) (some .pure) false (some (ps.map (⟨·, []⟩)))]]
def lists : List (Syn .unit) := [listed ["A", "B"], listed [], listed ["A"], listed ["A", "B", "C"],
  listed ["A", "B", "B"], skipped ["B"], skipped ["A", "B"]]

theorem lists_agree : lists.map (fun u => unitCheck (res u)) = [true, false, false, false, false, true, false] := by
  decide +kernel
#guard lists.map (fun u => validateB u.env) == [true, false, false, false, false, true, false]

/-! ## Point 5 -/

/-- `uint256 public override? x = 2;` in `B`, over a function `x()` of `A`. -/
def getter (vis : Visibility) (virt ov : Bool) : Syn .unit :=
  pair [fn "x" .nil vis (num 1) (some .view) virt]
    [.stateVar u256T (some .pub) none (if ov then some [] else none) false "x" (.some (num 2))]
def getterIface : Syn .unit := mkUnit [
  .interface "A" .nil (.cons (.function (.ident "x") .nil (some .external) (some .view) .nil false none rU .none) .nil),
  con false "B" ["A"] [.stateVar u256T (some .pub) none (some []) false "x" (.some (num 2))]]
def getterSrc : String := "
contract A { function x() external view virtual returns (uint256) { return 1; } }
contract B is A { uint256 public override x = 2; }"
def ifaceSrc : String := "
interface A { function x() external view returns (uint256); }
contract B is A { uint256 public override x = 2; }"
def getterA : Decl := ⟨.function, "x", some "A", false, fn "x" .nil .external (num 1) (some .view) true⟩

/-- solc accepts both. The wired check accepts the first and refuses the second, whose function it
takes for unimplemented (`implB`): the recorded getter gap on its safe side. -/
theorem getter_accepted : unitCheck (res (getter .external true true)) = true ∧
    unitCheck (res getterIface) = false ∧ implB (res getterIface).env = false := by decide +kernel

/-- **Wrong resolution.** In a deployed `B`, the selector of `x()` picks the overridden `A.x`. -/
theorem getter_resolves_to_base (F : Fr) (hF : F.contract = "B") :
    (glob (getter .external true true)).pickFn F (selOf "x()") = some getterA := by
  have h : ((progOf (getter .external true true).env).body getterA).isSome = true :=
    body_isSome (f := (getterA.frame? (getter .external true true).env).get (by rfl)) rfl (by decide +kernel) rfl
  have he : (getter .external true true).env.exposed "B" = [getterA] := by decide +kernel
  have hs : getterA.fnSig (getter .external true true).env = some ([], [.int IntTy.u256]) := rfl
  have hl : (getter .external true true).env.linearize "B" = some ["B", "A"] := by decide +kernel
  have hb : (getter .external true true).env.fnIn "B" getterA.name [] = [] := by decide +kernel
  have ha : (getter .external true true).env.fnIn "A" getterA.name [] = [getterA] := by decide +kernel
  have hd : (glob (getter .external true true)).dispatchFn "B" getterA = getterA := by
    unfold Glob.dispatchFn
    simp only [hs, hl, Option.getD_some, List.findSome?_cons, hb, ha, List.find?_nil, List.find?_cons, glob, h]
    rfl
  have hq : ((glob (getter .external true true)).selector
      (sigOf (getter .external true true).env.layout getterA.name []) == (selOf "x()").take 4) = true := by
    decide +kernel
  have hp : ((glob (getter .external true true)).prog.body getterA).isSome = true := h
  unfold Glob.pickFn
  simp only [hF, he, List.find?_cons, hd, hs, hq, hp, Bool.and_self]

#guard reads getterSrc (getter .external true true)
#guard answer getterSrc "B" "x()" == some (ret 1)
#guard validateB (getter .external true true).env && validateB getterIface.env
#guard reads ifaceSrc getterIface
#guard answer ifaceSrc "B" "x()" == some (ret 2)

/-- No `override` (9456), a base that is not `virtual` (4334), a `public` base (5225): the validator
refuses; the wired check does not look at getters, a recorded gap (`docs/coverage-plan.md`). -/
theorem getter_validator_refuses : ¬ OverrideGraphOK (getter .external true false).env ∧
    ¬ OverrideGraphOK (getter .external false true).env ∧ ¬ OverrideGraphOK (getter .pub true true).env :=
  ⟨missing_refused ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel),
   incompatible_refused ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel),
   incompatible_refused ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel)⟩
theorem getter_gap : unitCheck (res (getter .external true false)) = true ∧
    unitCheck (res (getter .external false true)) = true ∧
    unitCheck (res (getter .pub true true)) = true := by decide +kernel

/-! ## Point 6 -/

/-- `A.f` with one visibility and mutability, overridden by `B.f` with another. -/
def attrs (v : Visibility) (m : Option Source.Mutability) (v' : Visibility) (m' : Option Source.Mutability) : Syn .unit :=
  pair [fn "f" .nil v (num 1) m true] [fn "f" .nil v' (num 2) m' false (some [])]
def muts : List (Option Source.Mutability) := [none, some .payable, some .view, some .pure]
def viss : List Visibility := [.pub, .external, .internal]
def mutUnits : List (Syn .unit) := muts.flatMap fun m => muts.map (attrs .pub m .pub)
def visUnits : List (Syn .unit) := viss.flatMap fun v => viss.map (attrs v none · none)

/-- Rows: the base; columns: the override; both in the order of `muts`. -/
theorem mutability_agrees : mutUnits.map (fun u => unitCheck (res u)) =
    [true, false, true, true,  false, true, false, false,
     false, false, true, true,  false, false, false, true] := by decide +kernel
/-- Rows: the base; columns: the override; both in the order of `viss`. -/
theorem visibility_agrees : visUnits.map (fun u => unitCheck (res u)) =
    [true, false, false,  true, true, false,  false, false, true] := by decide +kernel
#guard (mutUnits ++ visUnits).all fun u => validateB u.env == unitCheck (res u)

/-- A `public` base with a `memory` array, overridden with `calldata`. -/
def location : Syn .unit := pair [fn "f" (arrP u256T .memory) .pub (num 1) (some .pure) true]
  [fn "f" (arrP u256T .calldata) .pub (num 2) (some .pure) false (some [])]

/-- **Finding.** solc rejects the change of data location (7723); the wired check accepts it, the
validator does not. -/
theorem location_accepted : unitCheck (res location) = true ∧ ¬ OverrideGraphOK location.env :=
  ⟨by decide +kernel,
   incompatible_refused ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide +kernel)⟩

end Solidity.HuntInheritanceOverrides

/-- info: 'Solidity.HuntInheritanceOverrides.body_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.body_isSome
/-- info: 'Solidity.HuntInheritanceOverrides.incompatible_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.incompatible_refused
/-- info: 'Solidity.HuntInheritanceOverrides.missing_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.missing_refused
/-- info: 'Solidity.HuntInheritanceOverrides.diamond_chain' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.diamond_chain
/-- info: 'Solidity.HuntInheritanceOverrides.super_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.super_refused
/-- info: 'Solidity.HuntInheritanceOverrides.overloads_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.overloads_agree
/-- info: 'Solidity.HuntInheritanceOverrides.hidden_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.hidden_accepted
/-- info: 'Solidity.HuntInheritanceOverrides.hidden_ambiguous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.hidden_ambiguous
/-- info: 'Solidity.HuntInheritanceOverrides.hidden_wide_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.hidden_wide_ok
/-- info: 'Solidity.HuntInheritanceOverrides.private_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.private_accepted
/-- info: 'Solidity.HuntInheritanceOverrides.private_named' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.private_named
/-- info: 'Solidity.HuntInheritanceOverrides.private_resolves_to_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.private_resolves_to_derived
/-- info: 'Solidity.HuntInheritanceOverrides.private_validator_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.private_validator_refuses
/-- info: 'Solidity.HuntInheritanceOverrides.private_siblings_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.private_siblings_accepted
/-- info: 'Solidity.HuntInheritanceOverrides.lists_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.lists_agree
/-- info: 'Solidity.HuntInheritanceOverrides.getter_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.getter_accepted
/-- info: 'Solidity.HuntInheritanceOverrides.getter_resolves_to_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.getter_resolves_to_base
/-- info: 'Solidity.HuntInheritanceOverrides.getter_validator_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.getter_validator_refuses
/-- info: 'Solidity.HuntInheritanceOverrides.getter_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.getter_gap
/-- info: 'Solidity.HuntInheritanceOverrides.mutability_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.mutability_agrees
/-- info: 'Solidity.HuntInheritanceOverrides.visibility_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.visibility_agrees
/-- info: 'Solidity.HuntInheritanceOverrides.location_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.HuntInheritanceOverrides.location_accepted
