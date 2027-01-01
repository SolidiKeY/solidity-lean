import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryPowerStructural
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTryPaid
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryWritesCharge

/-!
# Structural payment for power, self calls and custom errors

`entryValue_eq_max` combines the two landed statement values at a shared scheme.
`structural` transports their bounds to blocks, branches, lowered loop bodies,
checked blocks and successful unchecked rewrites.
-/
namespace Solidity.ElabKnotLaws.RankClosed.FinalRankStructuralPayment

open ElabV2 (Call)
open DispatchReserve (Scheme Part scheme)
open EntryStatementValue (entryValue valueAt withErrors errorRoots)
open EntryWritesCharge (powerRoots paidRoots)
open LoopCodings (most most_le)
open StatementStructuralReserve (Kept Structural)

/-- Reuse the deep append lemma with the same private-name lookup as `EntryTryPaid`. -/
local elab "open_power_append" : command => do
  let lemmaName := Lean.mkPrivateNameCore
    `Solidity.Correctness.Elab.KnotStable.RankClosed.EntryPowerStructural
    `Solidity.ElabKnotLaws.RankClosed.EntryPowerStructural.mem_deep_append
  Lean.Elab.Command.modifyScope fun scope =>
    { scope with openDecls := Lean.OpenDecl.explicit `mem_deep_append lemmaName :: scope.openDecls }

open_power_append

/-- The entry roots with the extra power charge. -/
def combinedRoots (s : RawStmt) : List RawExpr := SelfCallHeads.rootsV2 s ++ powerRoots s

/-- The maximum charges each root and shares the expression peak and loop cost. -/
theorem entryValue_eq_max (S : ElabScope → Scheme) (s : RawStmt) (sc : ElabScope) :
    entryValue combinedRoots S (.stmt s) sc =
      max (entryValue SelfCallHeads.rootsV2 S (.stmt s) sc) (valueAt paidRoots S (.stmt s) sc) := by
  have mem (e : RawExpr) :
      e ∈ s.flatMapDeep (withErrors combinedRoots) ↔
        e ∈ s.flatMapDeep (withErrors SelfCallHeads.rootsV2) ∨ e ∈ s.flatMapDeep paidRoots := by
    change e ∈ s.flatMapDeep
        (fun t => ((DispatchReserve.roots t ++ SelfCallHeads.selfRoots t) ++ powerRoots t) ++ errorRoots t) ↔
      e ∈ s.flatMapDeep (fun t => (DispatchReserve.roots t ++ SelfCallHeads.selfRoots t) ++ errorRoots t) ∨
      e ∈ s.flatMapDeep (fun t => DispatchReserve.roots t ++ powerRoots t)
    simp only [mem_deep_append]
    grind
  have split (n : Nat) :
      most (S sc).root (s.flatMapDeep (withErrors combinedRoots)) ≤ n ↔
        most (S sc).root (s.flatMapDeep (withErrors SelfCallHeads.rootsV2)) ≤ n ∧
        most (S sc).root (s.flatMapDeep paidRoots) ≤ n := by
    simp only [most_le, mem]
    exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
      fun h e he => he.elim (h.1 e) (h.2 e)⟩
  have rootMax :
      most (S sc).root (s.flatMapDeep (withErrors combinedRoots)) =
        max (most (S sc).root (s.flatMapDeep (withErrors SelfCallHeads.rootsV2)))
          (most (S sc).root (s.flatMapDeep paidRoots)) :=
    Nat.le_antisymm ((split _).mpr ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩)
      (Nat.max_le.mpr ((split _).mp (Nat.le_refl _)))
  simp only [entryValue, valueAt, rootMax]
  omega

/-- The combined payment satisfies the original five structural reader bounds. -/
theorem structural {c k : ElabScope → String → Nat} {p : Part}
    (kept : Kept fun sc => scheme (c sc) (k sc) p) :
    Structural (entryValue combinedRoots fun sc => scheme (c sc) (k sc) p) := by
  have entry := EntryTryPaid.structuralV2 kept
  have power : Structural (valueAt paidRoots fun sc => scheme (c sc) (k sc) p) :=
    EntryPowerStructural.structural (rs := powerRoots) (fun s => by cases s <;> rfl) kept
  have max_le_max {a b x y : Nat} (ha : a ≤ x) (hb : b ≤ y) : max a b ≤ max x y :=
    Nat.max_le.mpr ⟨Nat.le_trans ha (Nat.le_max_left _ _), Nat.le_trans hb (Nat.le_max_right _ _)⟩
  exact {
    block := fun ss sc t ht => by
      simp only [entryValue_eq_max]
      exact max_le_max (entry.block ss sc t ht) (power.block ss sc t ht)
    branch := fun c yes no sc t ht => by
      simp only [entryValue_eq_max]
      exact max_le_max (entry.branch c yes no sc t ht) (power.branch c yes no sc t ht)
    body := fun a c ss sc t ht => by
      simp only [entryValue_eq_max]
      exact max_le_max (entry.body a c ss sc t ht) (power.body a c ss sc t ht)
    checked := fun o ss sc guard t ht => by
      simp only [entryValue_eq_max]
      exact max_le_max (entry.checked o ss sc guard t ht) (power.checked o ss sc guard t ht)
    unchecked := fun ss body sc run t ht => by
      simp only [entryValue_eq_max]
      exact max_le_max (entry.unchecked ss body sc run t ht) (power.unchecked ss body sc run t ht) }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.FinalRankStructuralPayment.entryValue_eq_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entryValue_eq_max
/-- info: 'Solidity.ElabKnotLaws.RankClosed.FinalRankStructuralPayment.structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms structural

end Solidity.ElabKnotLaws.RankClosed.FinalRankStructuralPayment
