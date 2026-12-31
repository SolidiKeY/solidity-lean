import Solidity.Calculus.Sum.Formula
import Solidity.Calculus.Sum.Syntax

/-!
# Mutation kills: exact mapping sums

Each theorem states a property of a definition of `Calculus/Sum/{Spec,Syntax,Formula}.lean`
that fails under a one-change mutant of that definition (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).  The modules using the definition accepted the
mutants of `sat_base` and `dollar_call`.  They rejected those of `readWord_missing` and
`extend_outside` only because a proof script stopped working: no statement gave the value.
-/

namespace Solidity.Examples.MutationKills.MappingSums

open MappingSum
variable {C : Contract} {Γ Δ : Ctx}

/-- `readWord`, the reading the sum laws use, is 0 at a location that does not exist (a program
that reads an array past its end panics instead).  Mutant: `readWord` is 1 there. -/
theorem readWord_missing {s : Storage C} {p : SRef C (.prim .uint)} (h : s.find p = none) :
    readWord s p = 0 := by
  unfold readWord; rw [h]

/-- Such locations exist: every element of a `uint[]` state variable is one at deployment. -/
theorem readWord_empty_array {name : Name}
    (h : C.rootType name = some (.ref (.array (.prim .uint)))) (i : Word) :
    (Storage.init C).find ((SRef.ofRoot name h).index (.arr .dyn) i) = none ∧
      readWord (Storage.init C) ((SRef.ofRoot name h).index (.arr .dyn) i) = 0 := by
  have none : (Storage.init C).find ((SRef.ofRoot name h).index (.arr .dyn) i) = none := by
    unfold Storage.find Storage.init SRef.index SRef.append SRef.ofRoot
    have hd : SVal.dflt (.ref (.array (.prim .uint))) = .array .nil .nil SVal.zero_lt_bound := rfl
    dsimp only
    rw [SFields.dflt_get h, hd, Path.index_dyn, Path.append_nil, SVal.find_at,
      SVec.toList_nil, SList.toList_nil]; rfl
  exact ⟨none, readWord_missing none⟩

/-- The entries of a mapping are extended by 0 to the indices that are no 256-bit key.
`MapSlot.sum` stops below them.  Mutants: `extend` is 1, or the entry of key 0, there. -/
theorem extend_outside (f : Word → Int) {i : Nat} (h : 2 ^ 256 ≤ i) : extend f i = 0 := by
  unfold extend; exact dif_neg (Nat.not_lt.mpr h)

/-- An embedded specification means what it means on its own.
Mutant: `Formula.sat` accepts every embedded specification. -/
theorem sat_base (s : State C Γ) (φ : Spec C Γ) : Formula.sat s (.base φ) ↔ φ.sat s := by
  rw [Formula.sat]

/-- So embedding `[ P ] true` does require that `P` does not panic from `s`. -/
theorem base_box_no_panic {s : State C Γ} {P : Prog C Γ Δ}
    (h : Formula.sat s (.base (.box P .tt))) : Prog.run s P ≠ .error .panic := by
  intro e
  have h := (sat_base s _).mp h
  rw [Spec.sat, e] at h
  exact h rfl

/-- A token whose function name has a `$`, as Solidity allows. -/
def Dollar : Contract := contract!{
  uint total;
  function «$mint»(uint a) public { total += a; }
}

/-- `sumCall` finds a function by its Solidity name, `$` included: `$mint(5)` on a new
contract leaves `total == 5`.  Mutant: `sumCall` looks up the Lean spelling `«$mint»`, which
`Dollar` does not declare. -/
theorem dollar_call :
    (match Prog.run ((State.init Dollar).push (t := .val .uint) (⟨5, by decide⟩ : Word))
        sumCall[Dollar]{ «$mint» } with
      | .ok o => some (readWord o.st.storage (.ofRoot "total" rfl))
      | .error _ => none) = some 5 := by
  decide +kernel

end Solidity.Examples.MutationKills.MappingSums

/-- info: 'Solidity.Examples.MutationKills.MappingSums.readWord_missing' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.MappingSums.readWord_missing
/-- info: 'Solidity.Examples.MutationKills.MappingSums.readWord_empty_array' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.MappingSums.readWord_empty_array
/-- info: 'Solidity.Examples.MutationKills.MappingSums.extend_outside' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.MappingSums.extend_outside
/-- info: 'Solidity.Examples.MutationKills.MappingSums.sat_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.MappingSums.sat_base
/-- info: 'Solidity.Examples.MutationKills.MappingSums.base_box_no_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.MappingSums.base_box_no_panic
/-- info: 'Solidity.Examples.MutationKills.MappingSums.dollar_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.MappingSums.dollar_call
