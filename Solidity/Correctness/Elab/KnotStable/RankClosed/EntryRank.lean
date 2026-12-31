import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryAssembly
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementStructuralReserve

/-!
# The entry schemes of the common rank, at the second leading charge

`leading` is the entry form of `RaisedEntry` with reserve 1 at the charge `DecodeDeclaredSlice.leadV2`,
where `RaisedEntry.leading` has `LeadingCount.lead`. (`DecodeDeclaredSlice.landed_fails` refutes the
decoder bounds over the latter at the form that reserves at `#callValue` only.) The payment is
`RaisedEntry.payment`. The names raised are those of `RaisedEntry.Raised` in both.

* `rank q` is the nested rank of the two before a last component `q`, and `frontRank d q` the same with
  a component `d`, in any well-founded relation, before the leading count. `front_iff` reads the order
  with `d` off the one without it, and `front_drops` keeps each strict drop where `d` drops or is
  equal. `d` and `q` are parameters: none is chosen here.
* In every scope, for both schemes: `light`, `head_call`, `written_free`, `bounded`, `callValue_reserve`,
  `raised_pays`. `callValue_pays` is what `OutsideClosed.callValue_outside` takes, and an example applies
  it at `rank (refined C)`. `declared_noRise` is the step from `#callValue(g, …)` to `g(…)`.
* `kept`: the readers of `StatementStructuralReserve`. `conditions`: those of the `try` and push files
  for the leading scheme; `entry_conditions`: `ScopedEntryAssembly.Conditions`, the first
  hypothesis of `member_scoped` and `early_scoped` there.

`RaisedEntry.hoist_enters`, `.statement_enters`, `.call_hoists` and `.captured` hold at any charge, so at
`leading` without an instance here; `RaisedEntry.final_conditions` has the loop, pass and slice
conditions of the payment.

**Not here**: the decoder bounds at `leading`, its slice conditions, the relation of outputs, the
comparison with `RaisedEntry.leading`, and `CallCodings.Uncounted`, which fails at `leadV2` in some scopes
(`DecodeDeclaredSlice.uncounted_iff`). **`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryRank
open Semantics ElabV2 ElabV3 ElabAgree
open DecodeDeclaredSlice (leadV2 leadV2_le_one leadV2_other)
open DispatchReserve (Light Pays Scheme charge charge_le scheme_call scheme_light value)
open RaisedEntry (Raised entry payment)
open StatementLexLift (Stays rel_iff)
open TryPushCodings (Written)

variable {C : Contract} {sc sc' : ElabScope} {f : String} {i j : Call}
  {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {q : Call → ElabScope → Nat}

/-! ## The schemes and the rank -/

/-- **The leading scheme**: the second leading charge, with a reserve of one at the raised names. -/
noncomputable abbrev leading : ElabScope → Scheme := entry 1 leadV2 .leading

/-- **The nested rank**: the leading count, the payment, then `q`. -/
noncomputable abbrev rank (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value leading) (value payment)) q

/-- **The nested rank behind a front component `d`**. -/
noncomputable abbrev frontRank (d : Call → ElabScope → α) (q : Call → ElabScope → Nat) :
    Call → ElabScope → ((α × Nat) × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (StatementLexLift.pair d (value leading))
    (value payment)) q

/-- **The order with `d`**: `d` drops, or it is equal and the rank without it drops. -/
theorem front_iff : WellFoundedRelation.rel (frontRank d q i sc) (frontRank d q j sc') ↔
    WellFoundedRelation.rel (d i sc) (d j sc') ∨
      d i sc = d j sc' ∧ WellFoundedRelation.rel (rank q i sc) (rank q j sc') := by
  simp only [rel_iff, StatementLexLift.Falls, Prod.mk.injEq]
  constructor
  · rintro (((h | ⟨h, l⟩) | ⟨⟨h, l⟩, p⟩) | ⟨⟨⟨h, l⟩, p⟩, t⟩)
    · exact .inl h
    · exact .inr ⟨h, .inl (.inl l)⟩
    · exact .inr ⟨h, .inl (.inr ⟨l, p⟩)⟩
    · exact .inr ⟨h, .inr ⟨⟨l, p⟩, t⟩⟩
  · rintro (h | ⟨h, (l | ⟨l, p⟩) | ⟨⟨l, p⟩, t⟩⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr ⟨h, l⟩))
    · exact .inl (.inr ⟨⟨h, l⟩, p⟩)
    · exact .inr ⟨⟨⟨h, l⟩, p⟩, t⟩

/-- **A strict drop of the rank is one behind `d`**, wherever `d` drops or is equal. For `d` in `Nat` that is
`≤` (`StatementLexLift.stays_nat_iff`). -/
theorem front_drops (stays : Stays d i sc (d j sc'))
    (low : WellFoundedRelation.rel (rank q i sc) (rank q j sc')) :
    WellFoundedRelation.rel (frontRank d q i sc) (frontRank d q j sc') :=
  front_iff.mpr (stays.imp_right (⟨·, low⟩))

/-! ## The conditions, in every scope -/

/-- Atoms and the operators that a dispatch writes are free. -/
theorem light (sc : ElabScope) : Light (leading sc) ∧ Light (payment sc) :=
  ⟨scheme_light .., scheme_light ..⟩

/-- **A call costs what its head does**, at every name. -/
theorem head_call (sc : ElabScope) (f : String) :
    (leading sc).head f = (leading sc).w.call f ∧ (payment sc).head f = (payment sc).w.call f :=
  ⟨RaisedEntry.enter f, RaisedEntry.enter f⟩

/-- **A call of a name that the passes write is free**, and by `head_call` its head. -/
theorem written_free (sc : ElabScope) (h : Written f) :
    (leading sc).w.call f = 0 ∧ (payment sc).w.call f = 0 := by
  constructor
  · have uncoded := PassCodings.coding_unwritten h
    simp only [entry, scheme_call, charge, if_neg (RaisedEntry.raised_written h)]
    exact (leadV2_other fun hf => uncoded <| (by decide : ∀ g ∈ ["abi.decode", abiDecodeName,
      "#sliceDecode"], g ∈ CallCodings.coders) f hf).trans (LeadingCount.lead_other uncoded)
  · have landed := RaisedEntry.final_conditions sc
    by_cases e : f = bytesLitName
    · exact e ▸ landed.2.2.1.literal
    · exact landed.1.free f h e

/-- **The reserve bounds every call**, and by `head_call` every head. -/
theorem bounded (sc : ElabScope) (f : String) :
    (leading sc).w.call f ≤ 1 ∧ (payment sc).w.call f ≤ 3 := by
  simp only [entry, scheme_call]
  exact ⟨Nat.le_trans (charge_le _ f).2 (Nat.max_le.mpr ⟨leadV2_le_one sc f, Nat.le_refl _⟩),
    Nat.le_trans (charge_le _ f).2
      (Nat.max_le.mpr ⟨(DispatchReserve.charges_low (sc := sc) f).2, Nat.le_refl _⟩)⟩

/-- **A raised name costs exactly the reserve.** -/
theorem raised_reserve (h : Raised sc f) :
    (leading sc).w.call f = 1 ∧ (payment sc).w.call f = 3 := by
  refine ⟨Nat.le_antisymm (bounded sc f).1 ?_, Nat.le_antisymm (bounded sc f).2 ?_⟩ <;>
    simp only [entry, scheme_call, charge, if_pos h] <;> exact Nat.le_max_right _ _

/-- **`#callValue` costs the reserve**, declared or not. -/
theorem callValue_reserve (sc : ElabScope) :
    (leading sc).w.call callValueName = 1 ∧ (payment sc).w.call callValueName = 3 :=
  raised_reserve (.inl rfl)

/-- The hoist of `#callValue(g, …)` does not rise to that of `g(…)`. -/
theorem declared_noRise (sc : ElabScope) (g : String) (as : List RawExpr) :
    value leading (.hoist (.call g as)) sc ≤
        value leading (.hoist (.call callValueName (.name g :: as))) sc ∧
      value payment (.hoist (.call g as)) sc ≤
        value payment (.hoist (.call callValueName (.name g :: as))) sc :=
  ⟨RaisedEntry.entry_declared (leadV2_le_one sc) g,
    RaisedEntry.entry_declared (fun g => (DispatchReserve.charges_low (sc := sc) g).2) g⟩

/-- **The readers of the structural fields keep both schemes.** -/
theorem kept : StatementStructuralReserve.Kept leading ∧ StatementStructuralReserve.Kept payment :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩

/-- **The conditions of the `try` and push files on the leading count.** -/
theorem conditions (sc : ElabScope) : TryPushCodings.Conditions (exprPotential (leading sc).w) :=
  TryPushCodings.count_conditions fun f h => by
    simpa only [entry, scheme_call] using (written_free (f := f) sc h).1

/-- **The conditions of `ScopedEntryAssembly`** on the count that `leading` reads at a hoist. Its two
built-in requests cost no more where the scope does not declare `ecrecover`, or `erc7201`. -/
theorem entry_conditions : ScopedEntryAssembly.Conditions fun sc => exprPotential (leading sc).w := by
  have one {sc f} (hf : f ∈ CallCodings.coders) (free : sc.funs.all (·.1 != f) = true)
      (single : f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"])
      (alone : LeadingCount.shares f = []) : (leading sc).w.call f = 1 := by
    refine Nat.le_antisymm (bounded sc f).1 ?_
    have low := (charge_le (K := Raised sc) (r := 1) (leadV2 sc) f).1
    rw [leadV2_other single, LeadingCount.lead_one hf free (by rw [alone]; rfl)] at low
    simpa only [entry, scheme_call] using low
  refine
    { part := fun sc _ _ => (conditions sc).mem
      quiet := fun sc e st zero => ?_
      bytes := fun sc bs => Nat.le_zero.mp <| (conditions sc).written_le (.fixed (by decide))
        (by simp only [List.forall_mem_map]; exact fun _ _ => Nat.le_refl 0)
      cast := fun sc n a _ ha => Nat.le_zero.mp <| (conditions sc).written_le (.type .uint _)
        (List.forall_mem_singleton.mpr (Nat.le_of_eq ha))
      named := fun sc f gs ns args _ => ?_
      recover := fun sc args free => ?_
      slot := fun sc a free => ?_ }
  · exact Nat.le_zero.mp <| (conditions sc).node_le (by cases e <;> first | rfl | cases st)
      fun a ha => Nat.le_of_eq (zero a ha)
  · have := named_selection_potential (leading sc).w gs ns args
    rw [(light sc).1.atom, Nat.zero_max] at this
    simp only [exprPotential, BuiltinCodings.ordered]; omega
  · have paid := one (f := "ecrecover") (by decide) free (by decide) rfl
    have := (bounded sc "abi.encode").1
    simp only [exprPotential]; omega
  · have paid := one (f := "erc7201") (by decide) free (by decide) rfl
    have := (bounded sc "abi.encode").1
    have word := (written_free sc (.fixed (by decide)) (f := "keccak256")).1
    have cast : (leading sc).w.call "uint256" = 0 :=
      (written_free sc (.primitive (.inr (.inl (by unfold castTy?; split <;> rfl))))).1
    simp only [erc7201Synth, exprPotential, exprPotentials, (light sc).1.atom,
      (light sc).1.binary _ (nofun : BinOp.band ≠ .pow),
      (light sc).1.binary _ (nofun : BinOp.subW ≠ .pow)]
    omega

section Fresh
variable [FreshNames]

/-- **Every raised name pays at both schemes.** -/
theorem raised_pays (h : Raised sc f) : Pays (leading sc) sc f ∧ Pays (payment sc) sc f :=
  ⟨RaisedEntry.entry_pays (leadV2_le_one sc) h, (RaisedEntry.final_pays h).2⟩

/-- **`#callValue` pays at both, in every scope**, as the files on dispatches outside the scope take it. -/
theorem callValue_pays : (∀ sc, Pays (leading sc) sc callValueName) ∧
    ∀ sc, Pays (payment sc) sc callValueName :=
  ⟨fun _ => (raised_pays (.inl rfl)).1, fun _ => (raised_pays (.inl rfl)).2⟩

/-- So the undeclared `#callValue` agrees at the rank before `refined C`. -/
example (C : Contract) :
    NestedCallValueOutside.AgreesUndeclared C (rank (FreshCallValue.refined C)) :=
  OutsideClosed.callValue_outside callValue_pays.1 callValue_pays.2

end Fresh

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.front_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms front_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.written_free' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms written_free
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.callValue_reserve' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_reserve
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.entry_conditions' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_conditions
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.raised_pays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.front_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms front_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.declared_noRise' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declared_noRise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRank.kept' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept

end Solidity.ElabKnotLaws.RankClosed.EntryRank
