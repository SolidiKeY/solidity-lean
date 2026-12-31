import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySchemeLaws
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCalls
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementOwn

/-!
# The payment and the fields of the two error statements at the entry rank

`EntryStatementValue` adds the calls of `errorRoots` to the value of `require(c, f(as));` and `revert f(as);` and
gives the premises of their two families in the leading part. `RaisedStatementErrors` lists the requests of both and
bounds them for any value that meets `Reads`, but asks that the statement pays for the call of an undeclared `f`
(`CallPaid`). This file puts the two together at `EntryStatementCalls.even`, where a head costs what its call costs.

* **The rise.** Without the added calls the premises `Bounds` of `require(true, f());` are refuted for a charged `f`
  that is no custom error and that the byte pass keeps (`rises`), as `string.concat` is at the leading charge
  (`concat_charged`, the first run). `RaisedStatementErrors.call_unpaid` has the costs only, at the raised form.
  A name outside `C.funs` passes as a reason only as in `accepted`.
* **Both parts.** With them no request of `require(c, f(as));` costs more than the statement, in the payment too
  (`requireErr_stays`). A request of `revert f(as);` costs more only by its source loops, less the charges of `f` and
  `#callValue` (`revertErr_stays`); the latter is three in the payment. The second run has a loop that costs more.
* **The fields** `requireErr` and `revertErr` of `StatementCasesV2.StatementFamilies`, for any payment and last
  component (`fields`): no request ties in the leading part. `suits` has the conditions at the schemes of `EntryRank`.

A source loop with an error statement in it stays open, as in `EntryStatementValue`, and so does
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors
open Semantics ElabV2 ElabV3 ElabAgree DispatchReserve
open ElabAgree.HoistBuiltinDecreases (OutputsWithin Encoded)
open AnyHoistV2 (WithinV2)
open LoopCodings (most peak most_le)
open ElabLoopMeasure (stmtCount)
open OutputCodings (count)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open TryPushCodings (Written)
open StatementRequireErrorGeneralOrder (Lowered Prepared Bounds)
open EntryStatementCalls (even Suits)
open EntryStatementValue
open RaisedStatementErrors (Reads RequireSite RevertSite Headless loops lowered_parts)
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {c : ElabScope → String → Nat} {p : Part}
  {r : RawStmt → List RawExpr} {sc sc' : ElabScope} {f : String} {as : List RawExpr} {i : Call} {st : ECtx × Nat}

/-! ## The two landed readings together -/
/-- The conditions of `EntryStatementCalls` give those of `RaisedStatementErrors`. -/
theorem charges [FreshNames] (H : Suits R c p sc) : RaisedStatementErrors.Charges C R (even c p sc) where
  order funs := (H.passes C [] false).1 funs
  convert _ _ _ _ _ := LoopPreparationPeak.toBytesAt_keep ⟨fun _ _ => by cases p <;> exact Nat.zero_le _, fun m n e _ => by
    have := H.free _ (.type .uint (8 * n))
    cases p <;> simp [widenBytes, scheme, exprPotential, exprPotentials, this, OutputCodings.callWeights,
      SlicePayment.withCalls, hoistWeights]⟩ _ _ _ _
  fn Γ := (H.passes C Γ false).2.1
  bytes Γ := (H.passes C Γ false).2.2.1
  narrow unc Γ := (H.passes C Γ unc).2.2.2
  light := scheme_light ..
  free := by cases p <;> exact ⟨rfl, rfl, H.free _ (.fixed (by decide))⟩
  output := H.output
  request e i q := by
    have low := H.request q
    cases i with
    | callRet => exact .inl rfl
    | hoist => exact .inr low
    | stmt s => exact .inr (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) _) low)
/-- The value at `r`, with the added calls at `require(c, f(as));` only: it is read as the lemmas on the requests ask. -/
private def mixed (r : RawStmt → List RawExpr) (S : ElabScope → Scheme) : Call → ElabScope → Nat
  | .stmt (.requireErr c f as), sc => entryValue r S (.stmt (.requireErr c f as)) sc
  | i, sc => valueAt r S i sc
private theorem plain_reads (base : Base r) (S : ElabScope → Scheme) : Reads (valueAt r S) S where
  hoist _ _ := rfl
  exprs s sc e he := Nat.le_trans (Nat.le_trans ((LoopCodings.peak_le.mp (Nat.le_refl (peak _ s))).1 e he)
    (Nat.le_max_left _ _)) (Nat.le_add_right _ _)
  fits fits := Nat.add_le_add_right (Nat.max_le.mpr (by
    induction fits with
    | @mk s own low _ ih =>
      refine ⟨LoopCodings.peak_le.mpr ⟨low, fun b hb => LoopCodings.peaks_le.mpr fun t ht => (ih b hb t ht).1⟩, ?_⟩
      rw [RawStmt.flatMapDeep_eq, base s (by cases s <;> first | rfl | cases own)]
      simp only [List.nil_append, most_le, List.mem_flatMap] at ih ⊢
      rintro x ⟨b, hb, t, ht, hx⟩; exact (ih b hb t ht).2 x hx)) _
private theorem mixed_ge (S : ElabScope → Scheme) (i : Call) (sc : ElabScope) : valueAt r S i sc ≤ mixed r S i sc := by
  unfold mixed; split
  · exact valueAt_le _ _
  · exact Nat.le_refl _
private theorem mixed_reads (base : Base r) (S : ElabScope → Scheme) : Reads (mixed r S) S where
  hoist _ _ := rfl
  exprs s sc e he := Nat.le_trans ((plain_reads base S).exprs s sc e he) (mixed_ge S _ sc)
  fits {s sc n} fits := by
    have own : Headless s := by cases fits; assumption
    have low := (plain_reads base S).fits fits
    cases s <;> first | exact low | cases own
/-- What a site compares with one of the two statements has no error statement in it, but for a branch. -/
private theorem emitted_none {s : RawStmt} (h : RaisedStatementOwn.Emitted R s) : s.flatMapDeep errorRoots = [] :=
  RaisedStatementOwn.emitted_none (fun s plain => by cases s <;> first | rfl | cases plain) h
private theorem requests_none {e : RawExpr} (q : HoistCallTailDecreases.Requests C R e i) :
    ∀ s, i = .stmt s → s.flatMapDeep errorRoots = [] := by
  rintro s rfl; rcases RaisedStatementOwn.requests_shape q with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩, h⟩; exact emitted_none h
private theorem most_eq {w : ExprWeights} : most (exprPotential w) as = exprPotentials w as := by
  induction as <;> simp_all [exprPotentials, most]
/-- What the two statements cost at `r`, and what they pay for `f`. -/
private theorem costs (base : Base r) (S : ElabScope → Scheme) (e : RawExpr) :
    valueAt r S (.stmt (.requireErr e f as)) sc = exprPotentials (S sc).w (e :: as) ∧
      valueAt r S (.stmt (.revertErr f as)) sc = exprPotentials (S sc).w as := by
  constructor <;> simp [valueAt, RawStmt.flatMapDeep_eq, base (.requireErr e f as) rfl, base (.revertErr f as) rfl,
    RawStmt.blocks, peak, RawStmt.exprs, stmtCount, most, most_eq, exprPotentials]
private theorem pays (e : RawExpr) :
    c sc f + (c sc callValueName + (c sc callValueName + exprPotentials (even c p sc).w (e :: as))) ≤
      entryValue r (even c p) (.stmt (.requireErr e f as)) sc ∧
    c sc f + (c sc callValueName + exprPotentials (even c p sc).w as) ≤ entryValue r (even c p) (.stmt (.revertErr f as)) sc := by
  constructor <;> refine Nat.le_trans ?_ ((entryValue_le_iff.mp (Nat.le_refl _)).2 _ rfl _
    (by rw [RawStmt.flatMapDeep_eq]; exact .head _)) <;>
    simp [Scheme.root, exprPotentials, exprPotential, scheme_call]

/-! ## The requests, in either part -/
/-- **No request of `require(c, f(as));` costs more than the statement**, declared error or not. -/
theorem requireErr_stays [FreshNames] {e : RawExpr} (base : Base r) (H : Suits R c p sc) (top : c {sc with top := false} = c sc)
    (site : RequireSite C R e f as sc st i sc') :
    entryValue r (even c p) i sc' ≤ entryValue r (even c p) (.stmt (.requireErr e f as)) sc := by
  have same : even c p {sc with top := false} = even c p sc := by simp only [even, top]
  have pay := (pays (r := r) (c := c) (p := p) (sc := sc) (f := f) (as := as) e).1
  have low := RaisedStatementErrors.requireErr_stays (mixed_reads base (even c p)) (charges H) same (fun _ => by
    refine Nat.le_trans ?_ pay
    show exprPotential _ (.call f as) ≤ _
    simp only [exprPotential, exprPotentials, scheme_call]; omega) site
  refine entryValue_le_iff.mpr ⟨Nat.le_trans (mixed_ge _ i sc') low, ?_⟩
  cases site with
  | hoist _ _ q => exact paid_of_none (requests_none q)
  | literal | read => exact paid_of_none fun _ h => by cases h; exact emitted_none (R := R) (.reason _)
  | holder => exact paid_of_none fun _ h => by cases h; exact emitted_none (R := R) (.holder ..)
  | @branch c' yes no t pass ht =>
    obtain ⟨s₀, route, _, _, fn, bytes, narrow⟩ := pass
    obtain ⟨_, bs, args, shape⟩ := lowered_parts (plain_reads base (even c p)) (charges H) route
    rw [(costs base _ e).1] at args
    have blocks : (RawStmt.ite c' yes no).blocks = s₀.blocks := (RawStmt.mapExprsM_blocks _ _ _ narrow).trans
      ((RawStmt.bytesStmt_blocks C _ _ _ bytes).trans (RawStmt.mapExprsM_blocks _ _ _ fn))
    have own : ∀ b ∈ s₀.blocks, ∀ t ∈ b, t = .eval bs ∨ t = .revertErr f bs ∨ t = .revert := by
      rcases shape with ⟨_, rfl, _⟩ | ⟨_, rfl | rfl | ⟨yes, shape, rfl⟩⟩
      · nofun
      · nofun
      · unfold RawStmt.requireWith; split <;> simp [RawStmt.blocks]
      · rcases shape with rfl | rfl <;> simp [RawStmt.blocks]
    rw [← blocks] at own
    replace own := ht.elim (own yes (.head _) t) (own no (.tail _ (.head _)) t)
    rcases own with rfl | rfl | rfl
    · exact paid_of_none fun _ h => by cases h; simp [RawStmt.flatMapDeep_eq, errorRoots, RawStmt.blocks]
    · rintro _ ⟨⟩ x hx
      have := potentials_le (even c p sc).w bs _ fun b hb => args b (.tail _ hb)
      simp only [RawStmt.flatMapDeep_eq, errorRoots, RawStmt.blocks, List.flatMap_nil, List.append_nil, List.mem_singleton] at hx
      subst hx; simp only [same, Scheme.root, exprPotentials, exprPotential, scheme_call, stmtCount] at *; omega
    · exact paid_of_none fun _ h => by cases h; simp [RawStmt.flatMapDeep_eq, errorRoots, RawStmt.blocks]
/-- **A request of `revert f(as);` costs more than the statement only by its source loops**, less the charges of `f` and of
`#callValue`. -/
theorem revertErr_stays [FreshNames] {k : DecodeKnot C} (base : Base r) (H : Suits R c p sc) (within : OutputsWithin R k)
    (site : RevertSite C R k f as sc i sc') : sc' = sc ∧ entryValue r (even c p) i sc + (c sc f + c sc callValueName) ≤
      entryValue r (even c p) (.stmt (.revertErr f as)) sc + (even c p sc).unit * loops i := by
  obtain ⟨same, low⟩ := RaisedStatementErrors.revertErr_stays (plain_reads base (even c p)) (charges H) within site
  have pay := (pays (r := r) (c := c) (p := p) (sc := sc) (f := f) (as := as) (.num 0)).2
  have none : ∀ s, i = .stmt s → s.flatMapDeep errorRoots = [] := by
    have quiet {s} (h : Encoded (fun _ => True) s) : s.flatMapDeep errorRoots = [] :=
      encoded_quiet h _ fun t ht => by cases t <;> first | rfl | cases ht
    cases site with
    | argument _ _ q => exact requests_none q
    | encode _ _ reached => rintro _ ⟨⟩; exact quiet ((HoistBuiltinDecreases.EncoderStatements.standard_covered false _ _ _
        (fun _ _ => trivial) (fun _ _ => trivial) _ sc _ _).1 _ _ _ _ _ reached).2
    | memory _ _ _ _ reached => rintro _ ⟨⟩; exact quiet ((HoistBuiltinDecreases.EncoderStatements.bytes_shape trivial
        _ sc _ _).1 _ _ _ _ _ reached).2
  rw [entryValue_eq none]; rw [(costs base _ (.num 0)).2] at low; exact ⟨same, by omega⟩

/-! ## The two fields -/
/-- **The fields `revertErr` and `requireErr` of `StatementCasesV2.StatementFamilies`**, whatever the payment `P` and the last
component `l` are: no request ties in the leading part. Of the charges only `Charged` and the reader of a branch are used. -/
theorem fields [FreshNames] {P l : Call → ElabScope → Nat} (base : Base r) (H : ∀ sc, Charged (c sc) (c sc))
    (top : ∀ sc, c {sc with top := false} = c sc) :
    let rank := StatementLexLift.pair (StatementLexLift.pair (entryValue r (even c .leading)) P) l
    (∀ f as, StatementCasesV2.Always C rank (.revertErr f as)) ∧ ∀ e f as, StatementCasesV2.Always C rank (.requireErr e f as) := by
  intro rank
  have within : WithinV2 C (fun a b => ∀ sc, count (c sc) b ≤ count (c sc) a) rank := fun e sc v run =>
    (SliceCodings.outputsWithin_count _ C (fun sc _ h => (H sc).free _ (EntrySchemeLaws.silent_written h)) e sc v run).1
  have meets sc : Meets (fun a b => ∀ sc, count (c sc) b ≤ count (c sc) a) r (even c .leading) sc (c sc) (c sc) :=
    { H sc with base, shape := rfl, top := by simp only [even, top], output := fun _ _ h => h sc }
  have first i j sc sc' (low : entryValue r (even c .leading) i sc' < entryValue r (even c .leading) j sc) :
      WellFoundedRelation.rel (rank i sc') (rank j sc) := Prod.Lex.left _ _ (Prod.Lex.left _ _ low)
  exact ⟨StatementRevertErrorGeneralOrder.revertErr (revertErr_bounds within (fun sc => ⟨_, _, meets sc⟩) first) within,
    StatementRequireErrorGeneralOrder.requireErr within fun _ _ _ sc _ => requireErr_bounds (meets sc) fun i sc' => first i _ sc sc'⟩
/-- **The two schemes of `EntryRank`**, by definition: the leading one at `leadV2` with reserve 1, the payment with reserve 3. -/
noncomputable abbrev lead (sc : ElabScope) : String → Nat := charge (RaisedEntry.Raised sc) 1 (DecodeDeclaredSlice.leadV2 sc)
noncomputable abbrev paid (sc : ElabScope) : String → Nat := charge (RaisedEntry.Raised sc) 3 (sliced hoistWeights.call)
example : EntryRank.leading = even lead .leading ∧ RaisedEntry.payment = even paid .payment := ⟨rfl, rfl⟩
/-- **They meet the conditions** in every scope, for a relation that holds of what every measured knot returns. -/
theorem suits [FreshNames] {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (C : Contract) : ∃ R, OutputsWithin R (knotWith μ C) ∧
      ∀ sc, Suits R lead .leading sc ∧ Suits R paid .payment sc ∧ Charged (lead sc) (lead sc) := by
  have raised := fun sc f => @RaisedEntry.raised_written sc f
  have own {r} {u : ElabScope → String → Nat} (low : ∀ sc f, u sc f ≤ r) := EntrySchemeLaws.Reserved.of_charge low raised fun _ => .inl rfl
  refine ⟨_, EntrySchemeLaws.outputsWithin μ C (own DecodeDeclaredSlice.leadV2_le_one)
    (own fun sc f => (charges_low (sc := sc) f).2), fun sc => ?_⟩
  have free f (h : Written f) := EntryRank.written_free sc h
  have low := EntryRank.bounded sc
  have cv := EntryRank.callValue_reserve sc
  exact ⟨⟨fun f h => (free f h).1, fun f => Nat.le_trans (low f).1 (Nat.le_of_eq cv.1.symm), fun _ _ h => (h.2 sc).1⟩,
    ⟨fun f h => (free f h).2, fun f => Nat.le_trans (low f).2 (Nat.le_of_eq cv.2.symm), fun _ _ h => (h.2 sc).2⟩,
    ⟨fun f h => (free f h).1, fun _ => Nat.le_refl _, Nat.lt_of_lt_of_eq Nat.one_pos cv.1.symm⟩⟩
example [FreshNames] (P l : Call → ElabScope → Nat) := fields (C := C) (P := P) (l := l) base_roots.2.1
  (fun sc => ((suits (C := C) fun _ _ => (0 : Nat)).elim fun _ h => (h.2 sc).2.2)) fun _ => rfl

/-! ## The undeclared error without the added calls -/
/-- **Without the added calls `Bounds` is refuted at an undeclared error**; both parts rise: where `f` is charged
and no error, and the byte pass keeps `f()`, `require(true, f());` meets the premises of the field
`hoist` at the call `f()`, which costs the charge of `f`, while the statement costs nothing. So
`Bounds` fails whatever the output relation, the payment and the last component are. -/
theorem rises [FreshNames] (base : Base r) (pos : 0 < c sc f) (st : ECtx × Nat)
    (kept : bytesPure C st.1 (.call f []) = .ok (.call f [])) (noError : lookupBy f C.errors = none) :
    let s := RawStmt.requireReason (.bool true) (.call f [])
    (Lowered C sc st (.bool true) f [] s ∧ Prepared C sc st.1 s s) ∧
    (∀ p, valueAt r (even c p) (.stmt (.requireErr (.bool true) f [])) sc = 0 ∧
      valueAt r (even c p) (.hoist (.call f [])) sc = c sc f) ∧
    ∀ P l, ¬ Bounds C R (StatementLexLift.pair (StatementLexLift.pair
      (valueAt r (even c .leading)) P) l) (.bool true) f [] sc st := by
  intro s
  have route : Lowered C sc st (.bool true) f [] s ∧ Prepared C sc st.1 s s := by
    refine ⟨⟨.bool true, [], [], {}, {}, ?_, ?_, .inl ⟨noError, rfl⟩⟩, ⟨s, s, ?_, ?_, ?_⟩⟩
    · rfl
    · simp only [entryErrorArgs, noError]; rfl
    · simp only [s, RawStmt.mapExprsM, fnPure_call_nil, (fnPure_other C st.1).2.2.1]; rfl
    · simp only [s, bytesStmt, RawStmt.mapExprsM, kept, (bytesPure_other C st.1).2.2.1]; rfl
    · simp only [s, RawStmt.mapExprsM, narrowPure_call, (narrowPure_other C sc.unchecked st.1).2.2.1]; rfl
  have costs p : valueAt r (even c p) (.stmt (.requireErr (.bool true) f [])) sc = 0 ∧
      valueAt r (even c p) (.hoist (.call f [])) sc = c sc f := by
    cases p <;> simp [valueAt, value, RawStmt.flatMapDeep_eq, RawStmt.blocks, base (.requireErr _ _ _) rfl,
      peak, most, RawStmt.exprs, stmtCount, scheme, exprPotential, exprPotentials, OutputCodings.callWeights,
      SlicePayment.withCalls, hoistWeights]
  refine ⟨route, costs, fun P l b => ?_⟩
  have low := NestedOrdinaryOutside.stays_pair_iff.mp
    (StatementLexLift.rel_iff.mp (b.hoist route.1 route.2 (.tail _ (.head _)) (.call _ []))).stays
  have := costs .leading; unfold NestedOrdinaryOutside.NestedLow at low; omega
/-- **`string.concat()` is charged and kept** at `leadV2` with reserve 1 at any names, in every scope and
contract that does not declare it as a function. Nothing is stated about the payment. -/
theorem concat_charged [FreshNames] {K : ElabScope → String → Prop} {Γ : ECtx}
    (scope : sc.funs.all (·.1 != "string.concat") = true) (undeclared : lookupBy "string.concat" C.funs = none) :
    0 < charge (K sc) 1 (DecodeDeclaredSlice.leadV2 sc) "string.concat" ∧
      bytesPure C Γ (.call "string.concat" []) = .ok (.call "string.concat" []) := by
  refine ⟨?_, ?_⟩
  · refine Nat.lt_of_lt_of_le ?_ (charge_le _ _).1
    rw [DecodeDeclaredSlice.leadV2_other (by decide), LeadingCount.lead_encoder (by decide) scope]; exact Nat.one_pos
  · have start (p : String) (h : 0 < p.endPos.byteIdx) (ne : "string.concat".get 0 ≠ p.get 0) :=
      HoistConditional.prefix_first_ne_export "string.concat" p h ne
    rw [bytesPure_call C Γ _ _ (by decide)]
    simp only [undeclared, bytesTy?, start "bytes" (by decide) (by decide), start "#bytesPrefix" (by decide) (by decide)]; rfl
/-- **A call of a name outside `C.funs` passes the check of a reason only at one of eight names.** -/
theorem accepted [FreshNames] {C : Contract} {Γ : ECtx} {f : String} {as : List RawExpr}
    (undeclared : lookupBy f C.funs = none) (text : stringReason? C Γ (.call f as) = true) :
    f ∈ ["string", "string.concat", "abi.decode", "#abiDecode", "#sliceCopy", "#sliceRaw", "#sliceDesc", bytesLitName] := by
  refine Classical.byContradiction fun out => ?_
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈⟩ := by simpa using out
  have rows : dynBytesRows.contains ("#string", 1) = false := by decide
  have lit : (RawExpr.call f as).bytesLit? = none := by unfold RawExpr.bytesLit?; split <;> simp_all
  have shape : (exprShape C Γ (.call f as)).contains ("#string", 1) = false := by
    rw [exprShape.eq_def]; split <;> try (simp_all; done)
    rename_i eq; cases eq; simp only [undeclared]
    by_cases b : f = "bytes" <;> simp [b, n₁, n₂, n₃, n₄, n₈] <;> (repeat' split) <;>
      first | exact rows | simp | decide | simp_all
  rw [stringReason?.eq_def] at text; split at text <;> simp_all

/-! ## Two runs of production -/
/-- `uint[][][]`, the parameter of the only error `E` of the contract `one`. -/
private def cube : RefTy := .array (.ref (.array (.ref (.array (.prim .uint)))))
private def one : Contract := { vars := [], funs := [], errors := [("E", { params := [("x", .ref cube)], body := [] })] }
/-- Production at `s`, up to a request at which `stop` gives a text. -/
private def meter (stop : Call → ElabScope → Option String) : Nat → Knot Call (Call.Res one)
  | 0, _, _ => throw "deeper"
  | n + 1, i, sc => if let some e := stop i sc then throw e else knotF one (meter stop n) i sc
private def run (stop : Call → ElabScope → Option String) (s : RawStmt) (Γ : ECtx) : String :=
  match knotF one (meter stop 12) (.stmt s) { funs := [], retainFailureData := true } (Γ, 0) {} with
  | .ok _ => "done" | .error e => e
/-- The payment with the added charge and reserve 3 at `#callValue`. -/
private def price : Call → ElabScope → Nat :=
  entryValue roots (even (fun _ f => if f = callValueName then 3 else sliced hoistWeights.call f) .payment)
-- **The first run**: production asks for `string.concat()`.
#guard run (fun | .hoist (.call f []), _ => some f | _, _ => none) (.requireErr (.bool true) "string.concat" [])
  [] == "string.concat"
-- **The second run**: `revert E(x);` costs 3, and a `while` loop of the encoder costs 4.
private def cubeError : RawStmt := .revertErr "E" [.name "x"]
#guard price (.stmt cubeError) { funs := [] } == 3
#guard run (fun i sc => if i matches .stmt (.whileLoop ..) && price i sc > 3 then some s!"costs {price i sc}" else none)
  cubeError [("x", .mem cube)] == "costs 4"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.requireErr_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requireErr_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.revertErr_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revertErr_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.suits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms suits
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.concat_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms concat_charged
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms accepted
end Solidity.ElabKnotLaws.RankClosed.EntryStatementErrors
