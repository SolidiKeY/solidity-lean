import Solidity.Calculus.DecisionBoundedInstanceSearch
import Solidity.Examples.DecisionBoundedInstance
import Solidity.Calculus.DecisionSourceBoundary
import Solidity.Examples.DecisionSourceDiscovery

/-! # Formula-derived literal search controls
Actual source hits retain universal certificates. Zero/oversized bounds and
mismatched consequents remain refusal controls, distinct from invalidity.
-/
namespace Solidity.Examples.DecisionBoundedInstanceSearch
open Solidity.Decide
open Solidity.Examples.DecisionArrayGaps
open Solidity.Examples.DecisionBoundedInstance
set_option Elab.async false

def keyHit : BoundedUIntSourceHit belowKey := (boundedUIntSource? belowKey).get (by decide +kernel)
def fieldHit : BoundedUIntSourceHit belowField := (boundedUIntSource? belowField).get (by decide +kernel)

/-- Actual bound3 candidates find the nonfirst literal1 for these source bodies. -/
theorem selected_literal_controls : keyHit.hit.value = uintOfNat 1 ∧
    fieldHit.hit.value = uintOfNat 1 := by decide +kernel

theorem actual_source_certificates : Fml.Valid belowKey ∧ Fml.Valid belowField :=
  ⟨keyHit.valid, fieldHit.valid⟩

theorem actual_hash_certificates : Fml.ValidH belowKey ∧ Fml.ValidH belowField :=
  ⟨keyHit.validH (by decide +kernel), fieldHit.validH (by decide +kernel)⟩

/-- Generic schema completeness, with the original source-derived estimate. -/
theorem nonfirst_schema_complete : (boundedUIntLiteralSearch? keyPrefix.body).isSome = true :=
  boundedUIntLiteralSearch_complete keyWitness (by decide +kernel)

theorem fixed_source_refusal : (boundedUIntSource? fixedBelowKey).isNone = true := by decide +kernel

theorem optional_search_controls :
    (boundedUIntLiteralSearch? optionalGood).map (·.value) = some (uintOfNat 0) ∧
    (boundedUIntLiteralSearch? optionalBad).isNone = true := by decide +kernel

def zeroBound : LFml Probe := .imp
  (.all 0 .uint (.imp (uintBelow 0 (uintOfNat 0)) .tt)) .tt

def hugeBound : PrimTy.uint.Denote := uintOfNat (2 ^ 256 - 1)
def oversized : LFml Probe := .imp
  (.all 0 .uint (.imp (uintBelow 0 hugeBound) .tt)) .tt

/-- The maximum source bound is rejected before sample-list allocation. -/
theorem boundary_refusals : (boundedUIntLiteralSearch? zeroBound).isNone = true ∧
    (boundedUIntLiteralSearch? oversized).isNone = true := by decide +kernel

/-- Budget refusal is not invalidity: these exact formulas are valid. -/
theorem refused_valid_controls : zeroBound.Valid ∧ oversized.Valid := by
  constructor <;> intro g ν hall <;> trivial

end Solidity.Examples.DecisionBoundedInstanceSearch

/-! # Allocation-boundary witnesses
The original five assigned source fixtures obtain coverage without a supplied
allocation flag. Their inhabited antecedent and false fixed-array countermodel
remain unchanged. A fresh-allocation formula is outside this source class;
this is not an assertion about its global coverage or verdict.
-/
namespace Solidity.Examples.DecisionSourceBoundary
open Solidity.Decide Solidity.Examples.DecisionArrayGaps
open Solidity.Examples.DecisionSourceDiscovery (discovered_fixtures)

/-- The allocation boundary is derived for all five original sources. -/
theorem fixtures_noAlloc :
    arrayStruct.hasAllocAll = false ∧ arrayArray.hasAllocAll = false ∧
    belowKey.hasAllocAll = false ∧ fixedBelowKey.hasAllocAll = false ∧
    belowField.hasAllocAll = false :=
  ⟨sourceUIntLiteralDiscovery_noAlloc discovered_fixtures.1,
    sourceUIntLiteralDiscovery_noAlloc discovered_fixtures.2.1,
    sourceUIntLiteralDiscovery_noAlloc discovered_fixtures.2.2.1,
    sourceUIntLiteralDiscovery_noAlloc discovered_fixtures.2.2.2.1,
    sourceUIntLiteralDiscovery_noAlloc discovered_fixtures.2.2.2.2⟩

theorem fixtures_covered : arrayStruct.Covered = true ∧ arrayArray.Covered = true ∧
    belowKey.Covered = true ∧ fixedBelowKey.Covered = true ∧ belowField.Covered = true :=
  ⟨sourceUIntLiteralDiscovery_covered discovered_fixtures.1,
    sourceUIntLiteralDiscovery_covered discovered_fixtures.2.1,
    sourceUIntLiteralDiscovery_covered discovered_fixtures.2.2.1,
    sourceUIntLiteralDiscovery_covered discovered_fixtures.2.2.2.1,
    sourceUIntLiteralDiscovery_covered discovered_fixtures.2.2.2.2⟩

/-- The existing hash-free premise is still discharged separately at each source. -/
theorem fixtures_proved : decideGoal arrayStruct = .proved ∧ decideGoal arrayArray = .proved ∧
    decideGoal belowKey = .proved ∧ decideGoal fixedBelowKey = .proved ∧
    decideGoal belowField = .proved :=
  ⟨sourceUIntLiteralDiscovery_proved discovered_fixtures.1 (by decide +kernel),
    sourceUIntLiteralDiscovery_proved discovered_fixtures.2.1 (by decide +kernel),
    sourceUIntLiteralDiscovery_proved discovered_fixtures.2.2.1 (by decide +kernel),
    sourceUIntLiteralDiscovery_proved discovered_fixtures.2.2.2.1 (by decide +kernel),
    sourceUIntLiteralDiscovery_proved discovered_fixtures.2.2.2.2 (by decide +kernel)⟩

def freshOnly : Fml Probe [] :=
  .allocAll (.user "fresh") (.array (.prim .uint)) .tt

theorem freshOnly_hasAllocation : freshOnly.hasAllocAll = true := rfl

theorem freshOnly_no_discovery : sourceUIntLiteralDiscovery? freshOnly = none := rfl

/-- The genuine syntax witness, not merely the search result, is excluded. -/
theorem freshOnly_not_candidate : ¬ Nonempty (SourceUIntLiteralCandidate freshOnly) := by
  intro h
  obtain ⟨candidate⟩ := h
  have hno : freshOnly.hasAllocAll = false := candidate.witness.noAlloc
  change true = false at hno
  cases hno

end Solidity.Examples.DecisionSourceBoundary
