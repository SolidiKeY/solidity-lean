import Solidity.Frontend.OverrideValidation.Validator

/-!
# Mutation kills: the override validator

The judgment `OverrideGraphOK` and its checker `validateB` read the same projections of
a declaration (`family`, `overridePaths`, `writtenVirtual`, `visibility`, `mutability`,
`signature`, …), so the theorems that the checker decides the judgment still hold when
one of these is changed.  Each theorem below states what one of them reads and fails under
the change its docstring names (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.OverrideValidation

open Solidity.Source Solidity.Frontend.OverrideValidation

section Syntax

variable {x : String} {s : Option String} {t e pay v tr : Bool} {o : Option (List IdPath)}
  {f : FnName} {ps rs : Syn (.list .param)} {p : Syn .param} {ms : Syn (.list .modInv)}
  {mps : Syn (.opt (.list .param))} {b : Syn (.opt (.block .body))} {sig : Syn .fallbackSig}
  {vis : Option Visibility} {m : Option Mutability} {T : Syn .typeName} {sv : Option StateVis}
  {k : Option Constness} {i : Syn (.opt .expr)}

/-- A `receive` declaration is checked as a `receive` function.
Mutant: `family` gives it no family, so no override rule applies to it. -/
theorem receive_family :
    family ⟨.receive, x, s, t, .receive e pay ms v o b⟩ = some .receive := rfl

/-- A modifier is checked as a modifier.  Mutant: `family` reads it as a function. -/
theorem modifier_family :
    family ⟨.modifier, x, s, t, .modifier x mps v o b⟩ = some .modifier := rfl

/-- The `override` specifier the validator reads is the one written, on every kind of
declaration that can carry one.  Mutants: `overridePaths` ignores the specifier of a
function, a fallback, a `receive`, a modifier or a state variable. -/
theorem written_override_read :
    overridePaths ⟨.function, x, s, t, .function (t := t) f ps vis m ms v o rs b⟩ = o ∧
    overridePaths ⟨.fallback, x, s, t, .fallback sig e m ms v o b⟩ = o ∧
    overridePaths ⟨.receive, x, s, t, .receive e pay ms v o b⟩ = o ∧
    overridePaths ⟨.modifier, x, s, t, .modifier x mps v o b⟩ = o ∧
    overridePaths ⟨.stateVar, x, s, t, .stateVar T sv k o tr x i⟩ = o := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A declaration says `virtual` exactly when the word is written.  Mutants: `writtenVirtual`
takes a function, a fallback, a `receive` or a modifier for `virtual` without it. -/
theorem written_virtual_read :
    writtenVirtual ⟨.function, x, s, t, .function (t := t) f ps vis m ms v o rs b⟩ = v ∧
    writtenVirtual ⟨.fallback, x, s, t, .fallback sig e m ms v o b⟩ = v ∧
    writtenVirtual ⟨.receive, x, s, t, .receive e pay ms v o b⟩ = v ∧
    writtenVirtual ⟨.modifier, x, s, t, .modifier x mps v o b⟩ = v := ⟨rfl, rfl, rfl, rfl⟩

/-- A function is compared at its written visibility and mutability, a fallback at its written
mutability.  Mutants: every function is `public`; the mutability of a function, or of a
fallback, is dropped. -/
theorem function_visibility_mutability_read :
    visibility ⟨.function, x, s, t, .function (t := t) f ps vis m ms v o rs b⟩ = vis ∧
    mutability ⟨.function, x, s, t, .function (t := t) f ps vis m ms v o rs b⟩ = m ∧
    mutability ⟨.fallback, x, s, t, .fallback sig e m ms v o b⟩ = m := ⟨rfl, rfl, rfl⟩

/-- A modifier counts as internal.  Mutant: `visibility` gives it none. -/
theorem modifier_internal :
    visibility ⟨.modifier, x, s, t, .modifier x mps v o b⟩ = some .internal := rfl

/-- The getter of a public state variable is an external function.
Mutant: `visibility` makes it `public`. -/
theorem getter_external :
    visibility ⟨.stateVar, x, s, t, .stateVar T (some .pub) k o tr x i⟩ = some .external := rfl

/-- The getter of a `constant` is `pure`; every other getter, an `immutable` one included, is
`view`.  Mutants: `mutability` with either answer exchanged for the other. -/
theorem getter_pure_iff_constant :
    mutability ⟨.stateVar, x, s, t, .stateVar T sv k o tr x i⟩ =
      if k = some .constant then some .pure else some .view := by
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

/-- Every function, fallback and `receive` of an interface is virtual without the word.
Mutants: `functionLikeB` leaves out one of the three families. -/
theorem interface_callables_virtual {E : Env} (h : E.scopeKind s = some .interface) :
    Virtual E ⟨.function, x, s, t, .function (t := t) f ps vis m ms false o rs b⟩ ∧
    Virtual E ⟨.fallback, x, s, t, .fallback sig e m ms false o b⟩ ∧
    Virtual E ⟨.receive, x, s, t, .receive e pay ms false o b⟩ :=
  ⟨.inr ⟨rfl, h⟩, .inr ⟨rfl, h⟩, .inr ⟨rfl, h⟩⟩

/-- A modifier is virtual only if it is written so, in an interface too.
Mutant: `functionLikeB` accepts every family. -/
theorem modifier_virtual_iff_written {E : Env} :
    Virtual E ⟨.modifier, x, s, t, .modifier x mps v o b⟩ ↔ v = true :=
  ⟨fun h => h.elim id fun hi => (nomatch hi.1), .inl⟩

/-- A function has its written parameter and return types, a fallback with parameters too, and
a modifier its parameter types.  Mutants: `signature` forgets the parameters of one of the
three, or the returns of a function. -/
theorem signature_reads_types {E : Env} {as bs cs : List STy}
    (hp : ps.tys E s .memory = some as) (hr : rs.tys E s .memory = some bs)
    (h1 : (Syn.cons p ps).tys E s .memory = some cs) :
    signature E ⟨.function, x, s, t, .function (t := t) f ps vis m ms v o rs b⟩ = some (as, bs) ∧
    signature E ⟨.fallback, x, s, t, .fallback (.fbParams p ps rs) e m ms v o b⟩ = some (cs, bs) ∧
    signature E ⟨.modifier, x, s, t, .modifier x (.some ps) v o b⟩ = some (as, []) := by
  simp only [signature, hp, hr, h1, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    and_self]

/-- The signature of a public state variable is that of the getter of its declared type.
Mutant: `signature` returns the whole variable, without indexing. -/
theorem getter_signature_of_type {E : Env} {U : STy} (h : T.ty E s .storage = some U) :
    signature E ⟨.stateVar, x, s, t, .stateVar T (some .pub) k o tr x i⟩ = getterSignature E U := by
  simp only [signature, Decl.varTy, h, Option.bind_eq_bind, Option.bind_some]

/-- The base paths of a contract or an interface are the paths `inheritPaths` reads from its
`is` list, none dropped and in the same order.  Mutants: `basePaths` skips the first base of a contract, reverses the list,
or gives an interface no bases. -/
theorem direct_bases_written {abs : Bool} {lay : Syn (.opt .expr)} {bs : Syn (.list .inherit)}
    {ms : Syn (.list (.part false))} :
    basePaths ⟨.contract, x, s, t, .contract abs x lay bs ms⟩ = inheritPaths bs ∧
    basePaths ⟨.interface, x, s, t, .interface x bs ms⟩ = inheritPaths bs := ⟨rfl, rfl⟩

end Syntax

/-- The getter of a mapping takes the key first, that of an array a `uint256` index first.
Mutants: `getterSignature` drops the key, or the index. -/
theorem getter_indexes {E : Env} {K V : STy} {l : DataLoc} {n : Option Nat} {ps rs : List STy}
    (h : getterSignature E V = some (ps, rs)) :
    getterSignature E (.mapping K V) = some (K :: ps, rs) ∧
    getterSignature E (.array l V n) = some (.int .u256 :: ps, rs) := by
  simp only [getterSignature, h, Option.map_some, and_self]

/-- The inheritance graph has exactly the file-level contracts and interfaces as owners.
Mutants: `contractB` leaves out interfaces, accepts libraries, or drops the file-level flag
or the scope check. -/
theorem contractB_iff {d : Decl} : contractB d = true ↔
    d.top = true ∧ d.scope = none ∧ (d.kind = .contract ∨ d.kind = .interface) := by
  simp only [contractB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    and_assoc]

/-- A public state variable and a function share a slot exactly when the names and the
parameter types agree.  Mutant: `ordinaryB` leaves out getters. -/
theorem getter_shares_function_slot {E : Env} {g f : Decl} (hg : family g = some .getter)
    (hf : family f = some .function) : SameSlot E g f ↔ g.name = f.name ∧ Params E g f := by
  simp [SameSlot, ordinaryB, hg, hf]

/-- A modifier shares a slot only with a modifier of its name.
Mutant: `ordinaryB` accepts modifiers. -/
theorem modifier_slot_iff {E : Env} {m d : Decl} (hm : family m = some .modifier) :
    SameSlot E m d ↔ family d = some .modifier ∧ m.name = d.name := by
  simp [SameSlot, ordinaryB, hm]

/-- A getter never returns a mapping or an array: it indexes through them, and leaves such
fields of a struct out.  Mutants: `getterField` keeps the array or the mapping fields;
`getterSignature` does not filter the fields. -/
theorem getter_returns_no_container {E : Env} : ∀ {T : STy} {ps rs : List STy},
    getterSignature E T = some (ps, rs) → ∀ r ∈ rs,
      (∀ l U n, r ≠ .array l U n) ∧ ∀ K V, r ≠ .mapping K V := by
  intro T
  fun_induction getterSignature E T with
  | case1 key value ih | case2 loc value len ih =>
    intro ps rs h
    obtain ⟨⟨qs, ss⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact ih hq
  | case3 loc name =>
    intro ps rs h r hr
    obtain ⟨fs, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hf := (List.mem_filter.mp hr).2
    constructor <;> intros <;> rintro rfl <;> cases hf
  | case4 t hm ha hs =>
    intro ps rs h r hr
    cases h
    cases List.mem_singleton.mp hr
    exact ⟨fun l U n he => ha l U n he, fun K V he => hm K V he⟩

end Solidity.Examples.MutationKills.OverrideValidation

/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.receive_family' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.receive_family
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.modifier_family' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.modifier_family
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.written_override_read' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.written_override_read
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.written_virtual_read' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.written_virtual_read
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.function_visibility_mutability_read' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.function_visibility_mutability_read
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.modifier_internal' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.modifier_internal
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.getter_external' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.getter_external
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.getter_pure_iff_constant' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.getter_pure_iff_constant
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.interface_callables_virtual' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.interface_callables_virtual
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.modifier_virtual_iff_written' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.modifier_virtual_iff_written
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.signature_reads_types' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.signature_reads_types
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.getter_signature_of_type' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.getter_signature_of_type
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.direct_bases_written' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.direct_bases_written
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.getter_indexes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.getter_indexes
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.contractB_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.contractB_iff
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.getter_shares_function_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.getter_shares_function_slot
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.modifier_slot_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.modifier_slot_iff
/-- info: 'Solidity.Examples.MutationKills.OverrideValidation.getter_returns_no_container' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.OverrideValidation.getter_returns_no_container
