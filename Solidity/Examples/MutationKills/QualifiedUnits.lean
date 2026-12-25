import Solidity.Frontend.QualifiedUnits.SignatureMembers
import Solidity.Frontend.QualifiedUnits.SignatureGap

/-!
# Mutation kills: qualified names across source units

Each theorem states a property of a definition of `Frontend/QualifiedUnits/` that fails
under a one-change mutant of that definition, although every module importing it still
checked under the mutant (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`). For `inherited_in_route_order` and the array
elements of `externalKey_calldata` they checked once one proof was adapted whose statement
stays true. A `decide` theorem checks one fixture; its docstring names the rule that the
fixture exercises, not a general theorem. Fixtures are intrinsic, not compiler evidence.
-/

namespace Solidity.Examples.MutationKills.QualifiedUnits
open Solidity.Source Solidity.Frontend.QualifiedUnits
open SignatureNormalization SignatureHiding SignatureMembers Controls SignatureGap

/-! ## Bases -/

/-- `inherit x` for an unqualified base. -/
def inheritOf (x : String) : Syn .inherit := .inherit ⟨x, []⟩ .none

/-- `I`, `J is I`, `D is J` and `E is L`, where `L` is a library. -/
def baseKinds : UnitSet := ⟨[("A", unitOf [
  .interface "I" .nil .nil,
  .interface "J" (.cons (inheritOf "I") .nil) .nil,
  .contract false "D" .none (.cons (inheritOf "J") .nil) .nil,
  .library "L" .nil,
  .contract false "E" .none (.cons (inheritOf "L") .nil) .nil])]⟩

/-- A contract reaches its interface base. -/
theorem interface_is_base : baseTargets baseKinds [] ⟨"A", 2⟩ = [⟨"A", 1⟩] := by decide +kernel

/-- A library is never a base. -/
theorem library_is_no_base : baseTargets baseKinds [] ⟨"A", 4⟩ = [] := by decide +kernel

/-- The written bases of an interface count, so its hierarchy is complete. -/
theorem interface_bases_linearized :
    order baseKinds [] ⟨"A", 2⟩ = some [⟨"A", 2⟩, ⟨"A", 1⟩, ⟨"A", 0⟩] := by decide +kernel

/-- `D is B, C`, where `B` and `C` declare `f`. -/
def routes : UnitSet := ⟨[("A", unitOf [
  .contract false "B" .none .nil (.cons (functionOf uintTy 1) .nil),
  .contract false "C" .none .nil (.cons (functionOf (.elem .bool) 2) .nil),
  .contract false "D" .none (.cons (inheritOf "B") (.cons (inheritOf "C") .nil)) .nil])]⟩

/-- Inherited declarations are listed in route order: the first written base first. -/
theorem inherited_in_route_order :
    inheritedMembers routes [] ⟨"A", 4⟩ "f" = [⟨"A", 1⟩, ⟨"A", 3⟩] := by decide +kernel

/-! ## Type paths -/

/-- `B` declares `S`, `T` and `f(S)`; `D is B`; the file declares another `T`, a free
function `f(T)` and an interface `I`. -/
def typeScopes : UnitSet := ⟨[("A", unitOf [
  .contract false "B" .none .nil
    (.cons (.struct "S" (.structMember (.elem .bool) "value") .nil)
      (.cons (.enum "T" "a" []) (.cons (functionOf (.userType ⟨"T", []⟩) 1) .nil))),
  .contract false "D" .none (.cons (inheritOf "B") .nil) .nil,
  .topPart (.enum "T" "b" []),
  .topPart (.function (.ident "f") (.cons (.param (.userType ⟨"T", []⟩) none none) .nil)
    none (some .pure) .nil false none .nil .none),
  .interface "I" .nil .nil])]⟩

/-- A qualified type path reaches a type its contract inherits. -/
theorem inherited_type_path :
    TypePaths.lookup typeScopes [] "A" none ⟨"D", ["S"]⟩ = some ⟨"A", 1⟩ := by decide +kernel

/-- An inherited type hides the file-level type of the same name. -/
theorem member_type_shadows_global :
    TypePaths.lookup typeScopes [] "A" (some ⟨"A", 4⟩) ⟨"T", []⟩ = some ⟨"A", 2⟩ := by decide +kernel

/-- Parameter types are read in the scope of the declaring contract. -/
theorem parameter_type_in_contract_scope :
    (normalize typeScopes [] ⟨"A", 3⟩).map (·.parameters.map TypeKey.nominalId?) =
      some [some ⟨"A", 2⟩] := by decide +kernel

/-- A file-level function has a signature, read in the file's scope. -/
theorem free_function_normalizes :
    (normalize typeScopes [] ⟨"A", 6⟩).map (·.parameters.map TypeKey.nominalId?) =
      some [some ⟨"A", 5⟩] := by decide +kernel

/-- An interface name is a type. -/
theorem interface_type_identity :
    (nominal typeScopes [] "A" none .memory ⟨"I", []⟩).bind TypeKey.nominalId? =
      some ⟨"A", 7⟩ := by decide +kernel

/-- A struct type keeps the data location it is written with. -/
theorem struct_location_kept :
    nominal typeScopes [] "A" none .storage ⟨"D", ["S"]⟩ ≠
      nominal typeScopes [] "A" none .memory ⟨"D", ["S"]⟩ := by decide +kernel

/-! ## Hiding keys -/

/-- External parameter passing reads calldata as memory for strings, structs, arrays and
array elements. -/
theorem externalKey_calldata {P : UnitSet} (ref : Nominal P .struct) (n : Option Nat) :
    externalKey (P := P) (.string .calldata) = .string .memory ∧
      externalKey (.record .calldata ref) = .record .memory ref ∧
      externalKey (P := P) (.array .calldata (.string .calldata) n) =
        .array .memory (.string .memory) n :=
  ⟨rfl, rfl, rfl⟩

/-- Storage bytes are not read as memory. -/
theorem externalKey_storage {P : UnitSet} :
    externalKey (P := P) (.bytes .storage) = .bytes .storage := rfl

/-- A missing declaration is not external. -/
theorem missing_not_external : isExternal typeScopes ⟨"A", 99⟩ = false := by decide +kernel

/-- `event x(ty)`. -/
def eventOf (x : String) (ty : Syn .typeName) : Syn (.part false) :=
  .event x (.cons (.eventParam ty false none) .nil) false

/-- `B` declares `f(uint)` returning a `uint` and `event e(uint)`;
`D is B` declares `event f(uint)`, `event e(bool)` and `f(uint)` returning nothing. -/
def kinds : UnitSet := ⟨[("A", unitOf [
  .contract false "B" .none .nil (.cons (functionOf uintTy 1) (.cons (eventOf "e" uintTy) .nil)),
  .contract false "D" .none (.cons (inheritOf "B") .nil)
    (.cons (eventOf "f" uintTy) (.cons (eventOf "e" (.elem .bool))
      (.cons (.function (.ident "f") (.cons (.param uintTy none none) .nil) (some .internal)
        (some .pure) .nil false none .nil .none) .nil)))])]⟩

/-- An event does not hide a function with the same name and parameters. -/
theorem event_does_not_hide_function : hides kinds [] ⟨"A", 4⟩ ⟨"A", 1⟩ = some false := by
  decide +kernel

/-- Returns take no part in hiding. -/
theorem returns_do_not_unhide : hides kinds [] ⟨"A", 6⟩ ⟨"A", 1⟩ = some true := by decide +kernel

/-- `B` declares an external `f(uint)`; `D is B` declares `f(bool)`. -/
def externals : UnitSet := ⟨[("A", unitOf [
  .contract false "B" .none .nil (.cons (.function (.ident "f") (.cons (.param uintTy none none) .nil)
    (some .external) (some .pure) .nil true none .nil .none) .nil),
  .contract false "D" .none (.cons (inheritOf "B") .nil) (.cons (functionOf (.elem .bool) 1) .nil)])]⟩

/-- An external function is hidden only by one with its parameter types. -/
theorem external_parameters_compared : hides externals [] ⟨"A", 3⟩ ⟨"A", 1⟩ = some false := by
  decide +kernel

/-- Inherited events with other parameters are overloads too. -/
theorem inherited_event_overloads :
    collect kinds [] ⟨"A", 3⟩ "e" = some [⟨"A", 5⟩, ⟨"A", 2⟩] := by decide +kernel

/-- A signature records its returns. -/
theorem returns_recorded :
    (normalize kinds [] ⟨"A", 1⟩).map (·.returns.length) = some 1 := by decide +kernel

/-! ## Owners -/

/-- Two units declare the same contract `C` with one function `f`. -/
def twins : UnitSet := ⟨[
  ("A", unitOf [.contract false "C" .none .nil (.cons (functionOf uintTy 1) .nil)]),
  ("B", unitOf [.contract false "C" .none .nil (.cons (functionOf uintTy 2) .nil)])]⟩

/-- A declaration belongs to the container of its own unit only. -/
theorem owner_in_same_unit :
    (twins.decl? ⟨"B", 1⟩).map (fun d => (owns twins ⟨"A", 0⟩ ⟨"B", 1⟩ d, owns twins ⟨"B", 0⟩ ⟨"B", 1⟩ d)) =
      some (false, true) := by decide +kernel

/-- So its signature is found although another unit repeats the contract. -/
theorem twin_signature_found : (normalize twins [] ⟨"B", 1⟩).isSome = true := by decide +kernel

/-- `owns` asks for the owner's name, not only its position. -/
theorem owner_named (d : Decl) (h : d.scope = some "Other") :
    owns twins ⟨"A", 0⟩ ⟨"A", 1⟩ d = false := by
  have e : (twins.decl? ⟨"A", 0⟩).map Decl.name = some "C" := by decide +kernel
  unfold owns
  split
  · rfl
  · rename_i c hc
    rw [hc] at e
    simp only [Option.map_some, Option.some.injEq] at e
    simp only [h, e, Bool.and_false, Bool.false_and,
      beq_eq_false_iff_ne.mpr (show some "Other" ≠ some "C" by decide)]

end Solidity.Examples.MutationKills.QualifiedUnits
