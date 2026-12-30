import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinSlicesClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceNested

/-!
# Slice requests and generated statements at scope-dependent charges

`rank c h u k q` is the nested rank whose first two components are `DispatchReserve.value` at the
charges `c sc` and `u sc` of calls and `h sc` and `k sc` of heads, before a last component `q`. All
four may read the scope. No comparison here has a condition on the heads: a request is a hoist, and
the held index and the copy body make no statement call (`SliceGeneratedReserve.held_roots`,
`copy_roots`). So the results hold where a head costs what the call does.

* `request`: the field `request` of `BuiltinBoundsV2` for `SliceRequest R`, if both charges meet
  `SliceCodings.Charges`.
* `held`, `copy`: the rank drops at the held index declaration, for any charges, and at every
  statement of `sliceCopyBody`, for both constructors of `ElementCopy`, if the payment charges a
  copy at least two. `statement_or_raw`: so it drops at every `SliceGenerated R` statement, except
  possibly one that opens a `#sliceRaw`.
* `tieTransfers`: `SliceNested.TieTransfers` behind any two components; the fields `held` and
  `localPrelude` lift the landed drop that each assumes, at the original opening and membership.
* `charges_reserve`: a reserve at the names in `K` keeps `Charges` under `Reserves K`, if the name of
  a view is free.
  `reserved_request`, `reserved_statement`: the instances at the leading charge
  `DecodeDeclaredSlice.leadV2` with reserve one, and at the payment with reserve three, for a set `K`
  that may read the scope.
* `entry_bounds`: the instance at `entryRank`, the schemes `RaisedEntry.entry` with `leadV2` as the
  leading charge. `raised_reserves` shows that `RaisedEntry.Raised` meets the conditions on `K`.
  `SliceReservedRequests.request_at` is the request field for a reserve at `#callValue` only.

**Hypotheses.** `Keeps c u R`: an output raises neither charge. `Within C e a` for each output `a`
of `e`. `SliceCodings.Transfers C R q`: `q` drops where the landed potential does on a slice edge;
`transfers_of_refined` gives it for `refined C` and for every `q` that keeps the drops of
`refined C`. `outputs` shows that the measured knots meet the first two at the reserved charges, if
`K` holds no `Silent` name.

**Not treated**: the first two components at a statement that opens a `#sliceRaw`, whether or not it
is a `SliceCodings.LocalStmt`, and `SliceNested.RawBounds`. `Solidity.Goals.elabKernelTotal` is not
proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntrySlices
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open DecodeDeclaredSlice (leadV2)
open DispatchReserve (charge charge_le scheme value)
open FreshCallValue (refined)
open LoopPayment (hoistWeights)
open OutputCodings (Silent count)
open RankPotential (Within)
open SliceCodings (Charges Transfers)
open SlicePayment (cost sliced)
open StatementLexLift (rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {c h u k : ElabScope → String → Nat}
  {q : Call → ElabScope → Nat} {sc : ElabScope}

/-! ## The rank and its hypotheses -/

/-- The leading component, at the charges `c` of calls and `h` of heads. -/
abbrev leading (c h : ElabScope → String → Nat) : Call → ElabScope → Nat :=
  value fun sc => scheme (c sc) (h sc) .leading

/-- The payment component, at the charges `u` of calls and `k` of heads. -/
abbrev payment (u k : ElabScope → String → Nat) : Call → ElabScope → Nat :=
  value fun sc => scheme (u sc) (k sc) .payment

/-- **The rank**: the two components, before a last component `q`. -/
abbrev rank (c h u k : ElabScope → String → Nat) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (leading c h) (payment u k)) q

/-- **The output relation raises neither charge**, in any scope. -/
structure Keeps (c u : ElabScope → String → Nat) (R : RawExpr → RawExpr → Prop) : Prop where
  count : ∀ sc e a, R e a → count (c sc) a ≤ count (c sc) e
  cost : ∀ sc e a, R e a → cost (u sc) a ≤ cost (u sc) e

/-- A component that keeps the strict drops of `refined C` below a hoist keeps those of the landed
potential on the slice edges. `refined C` itself is the instance `fun _ _ _ low => low`. -/
theorem transfers_of_refined (keep : ∀ sc i e, refined C i sc < refined C (.hoist e) sc →
    q i sc < q (.hoist e) sc) : Transfers C R q :=
  ⟨fun sc _ _ _ low => keep sc _ _ (RefinedPotential.transfer_hoist low),
    fun sc _ _ _ low => keep sc _ _ (RefinedPotential.transfer_hoist low)⟩

/-- The rank drops where the first two components do not rise and the last one drops. -/
private theorem drops {i j : Call} (first : leading c h i sc ≤ leading c h j sc)
    (second : payment u k i sc ≤ payment u k j sc) (last : q i sc < q j sc) :
    WellFoundedRelation.rel (rank c h u k q i sc) (rank c h u k q j sc) :=
  rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr (.inr ⟨first, second⟩)) last)

/-! ## The sites -/

/-- **The field `request` of `BuiltinBoundsV2`** for `SliceRequest R`. -/
theorem request (lead : ∀ sc, Charges (c sc)) (pay : ∀ sc, Charges (u sc)) (keep : Keeps c u R)
    (within : ∀ e a, R e a → Within C e a) (tr : Transfers C R q) : ∀ sc e a, SliceRequest R e a →
      WellFoundedRelation.rel (rank c h u k q (.hoist a) sc) (rank c h u k q (.hoist e) sc) :=
  fun sc e a edge => drops (SliceCodings.request_count (lead sc) (keep.count sc) edge)
    (SlicePayment.request_cost (pay sc) (keep.cost sc) edge)
    (tr.request sc e a edge (SliceCodings.request_strict within edge))

/-- **The held index declaration**, at any charges. -/
theorem held (keep : Keeps c u R) (within : ∀ e a, R e a → Within C e a) (tr : Transfers C R q)
    {ix ix' : RawExpr} (off len past : RawExpr) (x : String) (out : R ix ix') :
    WellFoundedRelation.rel (rank c h u k q (.stmt (.decl (.named "uint") x (some ix'))) sc)
      (rank c h u k q (.hoist (.call "#sliceIndex" [off, len, ix, past])) sc) :=
  have low := SliceGeneratedReserve.held_le (c := c) (u := u) (h := h) (k := k) (off := off)
    (len := len) (past := past) x (keep.count sc _ _ out) (keep.cost sc _ _ out)
  drops low.1 low.2 (tr.statement sc _ _ (.held off len past x out)
    (SliceDecodeCosts.sliceIndex_held x (within _ _ out)))

section Copy
variable {t L j r : String} {view : RawExpr} {v : SliceView} {pre body : List RawStmt} {s : RawStmt}

/-- The last component drops at the copy body, for both constructors of `ElementCopy`: the landed
`BuiltinSlicesClosed.copy_trailing` at `refined C`, read back to the potential. -/
theorem copy_last (tr : Transfers C R q) (T : RawTy) (run : inlineSliceOpen t view = .ok (v, pre))
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) body) (mem : s ∈ sliceCopyBody v T L j r body) :
    q (.stmt s) sc < q (.hoist (.call "#sliceCopy" [view])) sc := by
  refine tr.statement sc _ _ (.copy T L j r run hc mem) ?_
  have low := BuiltinSlicesClosed.copy_trailing (C := C) (sc := sc) T L j r run hc s mem
  have plain : RefinedPotential.slack (.stmt s) sc = 0 := by
    simp only [sliceCopyBody, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rfl
  have := RefinedPotential.refined_eq (C := C) (.stmt s) sc
  have := RefinedPotential.refined_eq (C := C) (.hoist (.call "#sliceCopy" [view])) sc
  simp only [RankPotential.potential] at *
  omega

/-- **Every statement of the copy body**, if the payment charges a copy at least two. -/
theorem copy (copies : 2 ≤ u sc "#sliceCopy") (tr : Transfers C R q) (T : RawTy)
    (run : inlineSliceOpen t view = .ok (v, pre))
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) body) (mem : s ∈ sliceCopyBody v T L j r body) :
    WellFoundedRelation.rel (rank c h u k q (.stmt s) sc)
      (rank c h u k q (.hoist (.call "#sliceCopy" [view])) sc) :=
  have low := SliceGeneratedReserve.copy_le (c := c) (h := h) (k := k) copies run T L j r hc mem
  drops low.1 low.2 (copy_last tr T run hc mem)

end Copy

/-- **Every statement of `SliceGenerated R` is below its call, or opens a `#sliceRaw`.** -/
theorem statement_or_raw (copies : ∀ sc, 2 ≤ u sc "#sliceCopy") (keep : Keeps c u R)
    (within : ∀ e a, R e a → Within C e a) (tr : Transfers C R q) (sc : ElabScope) {e : RawExpr}
    {s : RawStmt} (edge : SliceGenerated R e s) :
    WellFoundedRelation.rel (rank c h u k q (.stmt s) sc) (rank c h u k q (.hoist e) sc) ∨
      ∃ f t b i j v pre rest, e = .call f (.call "#sliceRaw" [b, i, j] :: rest) ∧
        opensView f = true ∧ inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) ∧
        s ∈ pre := by
  cases edge with
  | held off len past x out => exact .inl (held keep within tr off len past x out)
  | copy T L j r run hc mem => exact .inl (copy (copies sc) tr T run hc mem)
  | prelude rest opens run mem =>
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
    · cases mem
    · exact .inr ⟨_, _, _, _, _, _, _, _, rfl, opens, run, mem⟩

/-- **`TieTransfers` behind any two components `d` and `p`.** The ties are not used. -/
theorem tieTransfers (tr : Transfers C R q) (d p : Call → ElabScope → Nat) :
    SliceNested.TieTransfers C R d p q where
  request sc e a edge low _ _ := tr.request sc e a edge low
  held sc off len _ past x _ out low _ _ := tr.statement sc _ _ (.held off len past x out) low
  copy _ _ _ _ _ _ T _ _ _ _ run hc mem _ _ := copy_last tr T run hc mem
  localPrelude sc _ rest _ _ _ _ _ _ _ opens run mem _ low _ _ :=
    tr.statement sc _ _ (.prelude rest opens run mem) low

/-! ## The charges with a reserve -/

/-- What a set `K` of reserved names has to meet: a request of a raised name comes from a call that
is raised too, and the name of a view is not raised. -/
structure Reserves (K : String → Prop) : Prop where
  index : K "#sliceIndex" → K "#sliceAt"
  decode : K "abi.decode" → K "#sliceDecode"
  view : ¬ K sliceViewName

/-- **The slice charges under a reserve**, for any `r`, where the name of a view is free. -/
theorem charges_reserve {K : String → Prop} (names : Reserves K) (r : Nat) {w : String → Nat}
    (base : Charges w) (free : w sliceViewName = 0) : Charges (charge K r w) := by
  have mono {f g : String} (raised : K f → K g) (low : w f ≤ w g) :
      charge K r w f ≤ charge K r w g := by
    by_cases hf : K f
    · simp only [charge, hf, raised hf, if_true]; omega
    · exact Nat.le_trans (Nat.le_of_eq (if_neg hf)) (Nat.le_trans low (charge_le w g).1)
  have decode := base.decode
  refine ⟨mono names.index base.element, ?_⟩
  rw [show charge K r w sliceViewName = w sliceViewName from if_neg names.view, free, Nat.add_zero]
  exact mono names.decode (by omega)

variable {K : ElabScope → String → Prop}

/-- The leading charge `leadV2`, with a reserve of one at `K sc`. -/
noncomputable abbrev lead (K : ElabScope → String → Prop) (sc : ElabScope) : String → Nat :=
  charge (K sc) 1 (leadV2 sc)

/-- The payment charge, with a reserve of three at `K sc`. -/
noncomputable abbrev paid (K : ElabScope → String → Prop) (sc : ElabScope) : String → Nat :=
  charge (K sc) 3 (sliced hoistWeights.call)

/-- Both meet `Charges` in every scope, also in one that declares `#sliceDecode`. -/
theorem reserved_charges (names : ∀ sc, Reserves (K sc)) (sc : ElabScope) :
    Charges (lead K sc) ∧ Charges (paid K sc) := by
  have view : leadV2 sc sliceViewName = 0 :=
    (DecodeDeclaredSlice.leadV2_other (by decide)).trans (LeadingCount.lead_other (by decide))
  have index : leadV2 sc "#sliceIndex" = 0 :=
    (DecodeDeclaredSlice.leadV2_other (by decide)).trans (LeadingCount.lead_other (by decide))
  exact ⟨charges_reserve (names sc) 1 (SliceCodings.settled_charges
      (Nat.le_trans (Nat.le_of_eq index) (Nat.zero_le _)) view) view,
    charges_reserve (names sc) 3 ⟨by decide, by decide⟩ (by decide)⟩

/-- **`request` at the reserved charges**, in every scope and for any heads `h` and `k`. -/
theorem reserved_request (names : ∀ sc, Reserves (K sc)) (keep : Keeps (lead K) (paid K) R)
    (within : ∀ e a, R e a → Within C e a) (tr : Transfers C R q) : ∀ sc e a, SliceRequest R e a →
      WellFoundedRelation.rel (rank (lead K) h (paid K) k q (.hoist a) sc)
        (rank (lead K) h (paid K) k q (.hoist e) sc) :=
  request (fun sc => (reserved_charges names sc).1) (fun sc => (reserved_charges names sc).2)
    keep within tr

/-- **`statement_or_raw` at the reserved charges**: it needs no condition on `K`. -/
theorem reserved_statement (keep : Keeps (lead K) (paid K) R)
    (within : ∀ e a, R e a → Within C e a) (tr : Transfers C R q) (sc : ElabScope) {e : RawExpr}
    {s : RawStmt} (edge : SliceGenerated R e s) :
    WellFoundedRelation.rel (rank (lead K) h (paid K) k q (.stmt s) sc)
        (rank (lead K) h (paid K) k q (.hoist e) sc) ∨
      ∃ f t b i j v pre rest, e = .call f (.call "#sliceRaw" [b, i, j] :: rest) ∧
        opensView f = true ∧ inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) ∧
        s ∈ pre :=
  statement_or_raw (fun _ => Nat.le_trans (by decide) (charge_le _ "#sliceCopy").1) keep within tr
    sc edge

/-- **The outputs of every measured knot meet the hypotheses**, if `K` holds no `Silent` name. -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (loud : ∀ sc f, Silent f → ¬ K sc f) : ∃ R, OutputsWithin R (knotWith μ C) ∧
      Keeps (lead K) (paid K) R ∧ ∀ e a, R e a → Within C e a :=
  ⟨_, OutputRelation.outputsWithin_scoped μ C (lead K) (paid K)
      (fun sc f silent => (if_neg (loud sc f silent)).trans <| Nat.le_zero.mp <|
        Nat.le_trans (charge_le _ f).1
          (Nat.le_of_eq (DecodeDeclaredSlice.reservedV2_silent sc f silent)))
      (fun sc f silent => (if_neg (loud sc f silent)).trans <|
        (OutputsPaymentCharges.sliced_silent f silent).trans (Nat.le_zero.mp <|
          OutputsPaymentCharges.sliced_silent f silent ▸
            OutputsPaymentCharges.sliced_landed f).symm)
      (fun _ f => Nat.le_trans (OutputsPaymentCharges.sliced_landed f) (charge_le _ f).1),
    ⟨fun sc _ _ out => (out.2 sc).1, fun sc _ _ out => (out.2 sc).2⟩, fun _ _ out => out.1⟩

/-! ## The entry rank -/

/-- The names that `RaisedEntry` raises in `sc` meet the two conditions on `K`. -/
theorem raised_reserves (sc : ElabScope) : Reserves (RaisedEntry.Raised sc) ∧
    ∀ f, Silent f → ¬ RaisedEntry.Raised sc f := by
  have at_ := RaisedEntry.unwritten (f := "#sliceAt") rfl (by decide)
  have decode := RaisedEntry.unwritten (f := "#sliceDecode") rfl (by decide)
  refine ⟨⟨fun h => .inr ⟨⟨_, .tail _ (.head _), ?_⟩, at_, by decide⟩,
    fun h => .inr ⟨?_, decode, by decide⟩, fun h => h.elim (by decide) (·.2.2 rfl)⟩,
    fun f silent => RaisedEntry.raised_written ?_⟩
  · simpa [RaisedEntry.partners] using (h.resolve_left (by decide)).1
  · simpa [RaisedEntry.partners, or_comm] using (h.resolve_left (by decide)).1
  · rcases silent with cast | rfl | bytes
    · exact .primitive (.inr (.inl cast))
    · exact .fixed (by decide)
    · exact .primitive (.inl bytes)

/-- **The entry rank**: `RaisedEntry.entry`, where a head costs what the call does, at `leadV2` with
reserve one, then `RaisedEntry.payment` and `refined C`. -/
noncomputable abbrev entryRank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (RaisedEntry.entry 1 leadV2 .leading))
    (value RaisedEntry.payment)) (refined C)

/-- **The slice comparisons at the entry rank**, in every scope: each request drops, and each
generated statement drops or opens a `#sliceRaw`. -/
theorem entry_bounds (keep : Keeps (lead RaisedEntry.Raised) (paid RaisedEntry.Raised) R)
    (within : ∀ e a, R e a → Within C e a) :
    (∀ sc e a, SliceRequest R e a →
      WellFoundedRelation.rel (entryRank C (.hoist a) sc) (entryRank C (.hoist e) sc)) ∧
    ∀ sc e s, SliceGenerated R e s →
      WellFoundedRelation.rel (entryRank C (.stmt s) sc) (entryRank C (.hoist e) sc) ∨
      ∃ f t b i j v pre rest, e = .call f (.call "#sliceRaw" [b, i, j] :: rest) ∧
        opensView f = true ∧ inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) ∧
        s ∈ pre :=
  have tr := transfers_of_refined (C := C) (R := R) fun _ _ _ low => low
  ⟨reserved_request (h := lead RaisedEntry.Raised) (k := paid RaisedEntry.Raised)
      (fun sc => (raised_reserves sc).1) keep within tr,
    fun sc _ _ edge => reserved_statement (h := lead RaisedEntry.Raised)
      (k := paid RaisedEntry.Raised) keep within tr sc edge⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.request' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.held' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms held
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.copy' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.statement_or_raw' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_or_raw
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.tieTransfers' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tieTransfers
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.reserved_request' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.reserved_statement' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.outputs' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.raised_reserves' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_reserves
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlices.entry_bounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_bounds

end Solidity.ElabKnotLaws.RankClosed.EntrySlices
