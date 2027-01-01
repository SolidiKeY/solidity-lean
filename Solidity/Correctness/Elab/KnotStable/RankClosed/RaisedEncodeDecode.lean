import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderGeneratedLeading
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential

/-!
# Encoder and decoder comparisons at the raised rank

`rank C K u h h'` is `pair (pair leading payment) (FreshCallValue.refined C)`, with
`DispatchReserve.raised` in both components: the count at charges `u` with a reserve of one at the
names in `K`, and the payment with a reserve of three there. The heads `h` and `h'` are arbitrary,
since every parent here is a hoist. `Spares K` lists the names that `K` must leave out; `Callable`
does (`callable_spares`). `final C` is the rank at `Callable` and `LeadingCount.lead`.

| comparison | general | at `final C` |
|---|---|---|
| inputs of the seven encoders, `f` undeclared | `encoder_input` | `callable_input` |
| statements that an encoder generates, `f` undeclared | `encoder_statements` | `callable_encoder` |
| request of `abi.decode` | `decode_request` | `callable_request` |
| copy and bytes statements; a block statement that calls no enum in `K`, enums free at `u` | `decode_statements` | `callable_statements` |
| all of `DecodeGenerated`, no enum in `K`, enums free at `u` | `decode_statement` | `callable_statement` |

The decoder instances are for scopes that do not declare `#sliceDecode`, beside the guards of
`DecodeLexLift.DecodeBounds`. The output relation enters by `CountKeeps` only, where a hoisted output
is written: `encoder_statements`, the copy and `decode_statement`. The payment needs no such hypothesis:
the statements already drop in the count. `raised_outputs` gives a relation that meets it at
every measured knot, for `Callable` with or without the enums (`callable_silent`).

**The block comparison fails at `Callable` for an ordinary enum.** The decoder writes `E x = E(w);`,
an enum's name may be `Callable`, and the reserve then makes the count tie and the payment rise
(`enum_rises`). So `DecodeBounds` is false at `final C` for a contract with an enum `Color`
(`callable_fails`), in a scope that declares nothing. What stays without a comparison
are block statements that call an enum in `K`; that they make no such call is sufficient, not shown to be
necessary, as the call may come from an operand of the byte string. All drop if the enums are left out
of `K` (`enumless_statement`). An enum that `u` charges, at `LeadingCount.lead` one named like an
encoder or decoder, is excluded by the block comparisons and **left open** here;
`DecodeCodings.coder_enum_stays` has its tie in the unraised count.

`DecoderReservedComparisons` has the decoder with a reserve at the heads only, no call charge raised.
Its `bytes_loop_counterexample` is a failure there in a scope that declares `#sliceDecode`.

Not treated: such scopes at the raised rank, and the structural bounds of the two routes.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open Encodings (EncodeInput isEncoder)
open Decode CallEntry OutputCodings
open Correctness.Lowering.Total
open DispatchReserve (value scheme charge charge_le raised roots charged Callable)
open DecodeLexLift (Undeclared)
open SliceDecodeCosts (Converts)
open SlicePayment (sliced)
open LoopPayment (hoistWeights)
open LoopCodings (calls callsList)
open EncoderCodings (stmtCount)

/-! ## The rank -/

/-- The raised count at the charges `u`, with any heads `h`. -/
noncomputable abbrev leading (K : String → Prop) (u h : ElabScope → String → Nat) :
    Call → ElabScope → Nat := value fun sc => scheme (charge K 1 (u sc)) (h sc) .leading

/-- The raised payment, with any heads `h`. -/
noncomputable abbrev payment (K : String → Prop) (h : ElabScope → String → Nat) :
    Call → ElabScope → Nat :=
  value fun sc => scheme (charge K 3 (sliced hoistWeights.call)) (h sc) .payment

/-- **The raised common rank**, with any heads `h` of the count and `h'` of the payment. -/
noncomputable abbrev rank (C : Contract) (K : String → Prop) (u h h' : ElabScope → String → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (leading K u h) (payment K h')) (FreshCallValue.refined C)

/-- The rank at the heads of `DispatchReserve.raised`. -/
example (C : Contract) (K : String → Prop) :
    StatementLexLift.pair (StatementLexLift.pair (value (raised K 1 LeadingCount.lead .leading))
        (value (raised K 3 (fun _ => sliced hoistWeights.call) .payment))) (FreshCallValue.refined C) =
      rank C K LeadingCount.lead (fun sc f => max (LeadingCount.lead sc f) 1)
        (fun _ f => max (sliced hoistWeights.call f) 3) := rfl

/-- `K` holds none of the names used here: the casts and the hash that the encoders and the
decoder write, and the internal decoder. -/
structure Spares (K : String → Prop) : Prop where
  hash : ¬ K "keccak256"
  decoder : ¬ K abiDecodeName
  cast : ∀ f, (castTy? f).isSome = true ∨ (bytesTy? f).isSome = true → ¬ K f

/-- **The count consequence of the output relation**, a hypothesis: `R` does not raise the raised
count in `sc`. No comparison here needs one on the payment. -/
def CountKeeps (K : String → Prop) (u : ElabScope → String → Nat) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) : Prop :=
  ∀ e a, R e a → count (charge K 1 (u sc)) a ≤ count (charge K 1 (u sc)) e

variable {C : Contract} {K : String → Prop} {u h h' : ElabScope → String → Nat} {sc : ElabScope}
  {R : RawExpr → RawExpr → Prop} {f : String} {args : List RawExpr}

/-- Outside `K` a charge is the one before the reserve. -/
theorem charge_out {r : Nat} {c : String → Nat} (out : ¬ K f) : charge K r c f = c f := if_neg out

/-- A drop of the count is a drop of the rank. -/
private theorem of_count {i j : Call} (low : leading K u h i sc < leading K u h j sc) :
    WellFoundedRelation.rel (rank C K u h h' i sc) (rank C K u h h' j sc) :=
  .left _ _ (.left _ _ low)

/-! ## The encoders -/

private theorem byte_type : narrowTy? "uint8" = some (.uint, 8) := by
  unfold narrowTy?
  rw [show "uint8".startsWith "uint" = _ from
      FunctionTypeParserLaws.Str.startsWith_mk "uint8".data "uint".data,
    show "uint8".drop 4 = ⟨['8']⟩ from FunctionTypeParserLaws.Str.drop_mk "uint8".data 4]
  change (match (⟨['8']⟩ : String).toNat? with | some n => _ | none => none) = _
  rw [FunctionTypeRoundTrip.toNat?_mk]; rfl

/-- The raised charges are `Paid` where the charges `u` are. -/
theorem paid_raised (spares : Spares K) (paid : EncodingRoute.Paid u) :
    EncodingRoute.Paid fun sc => charge K 1 (u sc) := fun sc f hf free =>
  have c := paid sc f hf free
  ⟨(charge_out (spares.cast _ (.inl (by unfold castTy?; rw [byte_type]; rfl)))).trans c.byte,
    (charge_out spares.hash).trans c.hash,
    Nat.lt_of_lt_of_le c.call (charge_le _ _).1⟩

/-- **The inputs**: the hypothesis `input` of `EncodingRoute.encoding_at_scope`, at each of the
seven encoders. -/
theorem encoder_input (spares : Spares K) (paid : EncodingRoute.Paid u)
    (builtin : sc.funs.all (·.1 != f) = true) (selected : isEncoder f = true) :
    ∀ a, EncodeInput (.call f args) a → WellFoundedRelation.rel
      (rank C K u h h' (.hoist a) sc) (rank C K u h h' (.hoist (.call f args)) sc) := fun _ ha =>
  of_count (EncodingRoute.input_count (paid_raised spares paid sc f selected builtin) ha)

/-- **The statements that an encoder generates**: the hypothesis `low` of
`EncodingRoute.encoding_at_scope`, at a knot whose outputs lie in `R`. -/
theorem encoder_statements [FreshNames] {k : DecodeKnot C} (spares : Spares K)
    (paid : EncodingRoute.Paid u) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) (out : OutputsWithin R k) (keep : CountKeeps K u R sc) :
    EncoderCodings.StatementsBelow (weightedRank C (rank C K u h h'))
      (weightedRank C (rank C K u h h') (.hoist (.call f args)) sc) k f args sc :=
  EncoderGeneratedLeading.statements_below (paid_raised spares paid) builtin selected
    fun e _ v run => keep e _ (out e _ v run)

/-! ## The decoder -/

/-- What the decoder asks of the charges `u` in `sc`, beside the names of enums. -/
structure Decodes (u : ElabScope → String → Nat) (sc : ElabScope) : Prop where
  charged : 0 < u sc abiDecodeName
  cast : ∀ f, (castTy? f).isSome = true ∨ (bytesTy? f).isSome = true → u sc f = 0

/-- **The request of `abi.decode`** drops where `u` charges the internal decoder no more: the count and
the payment do not rise, and `refined C` drops. -/
theorem decode_request (spares : Spares K) (first : u sc abiDecodeName ≤ u sc "abi.decode")
    {e a : RawExpr} (r : DecodeRequest C e a) : WellFoundedRelation.rel
      (rank C K u h h' (.hoist a) sc) (rank C K u h h' (.hoist e) sc) := by
  obtain ⟨m, ha, he⟩ := DecodeCodings.request_charge r (callWeights (charge K 1 (u sc))) rfl
  have low : leading K u h (.hoist a) sc ≤ leading K u h (.hoist e) sc := by
    change exprPotential (callWeights (charge K 1 (u sc))) a ≤
      exprPotential (callWeights (charge K 1 (u sc))) e
    rw [ha, he]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (charge_out spares.decoder))
      (Nat.le_trans first (charge_le _ _).1)) m
  have pay : payment K h' (.hoist a) sc ≤ payment K h' (.hoist e) sc :=
    (DecodeCodings.request_payment r sc).mpr (Nat.le_trans (Nat.le_of_eq (charge_out spares.decoder))
      (Nat.le_trans (by decide) (charge_le _ _).1))
  exact StatementLexLift.rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr
    (.inr ⟨low, pay⟩)) (RefinedPotential.transfer_hoist (DecodeCodings.request_potential r sc)))

private theorem no_roots {V : RawExpr → Prop} {s : RawStmt} (h : Decoded V s) :
    s.flatMapDeep roots = [] := by
  induction h with
  | loop _ _ ih =>
    rw [RawStmt.flatMapDeep_eq]
    simpa only [roots, RawStmt.blocks, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using List.flatMap_eq_nil_iff.mpr ih
  | _ => rw [RawStmt.flatMapDeep_eq] <;> rfl

variable [FreshNames] {e : RawExpr} {s : RawStmt}

/-- A generated statement makes no call statement, so its leading value is at most its count, at any
charges and heads. -/
private theorem value_le {c k : String → Nat} (g : DecodeGenerated C R e s) :
    value (fun _ => scheme c k .leading) (.stmt s) sc ≤ stmtCount c s := by
  have none : s.flatMapDeep roots = [] := by
    obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases g <;> exact ⟨_, rfl⟩
    obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | d⟩ := DecodeCodings.generated_named g
    · rw [RawStmt.flatMapDeep_eq] <;> rfl
    · exact no_roots d
  simpa only [value, scheme, DispatchReserve.Scheme.weight, none, LoopCodings.most, Nat.max_zero,
    Nat.zero_mul, Nat.add_zero] using LeadingCount.peak_le_stmtCount c s

omit [FreshNames] in
private theorem converts_free (spares : Spares K) (dec : Decodes u sc)
    (enums : ∀ E, (lookupBy E C.enums).isSome = true → ¬ K E ∧ u sc E = 0) (f : String)
    (hf : Converts C f) : charge K 1 (u sc) f < charge K 1 (u sc) abiDecodeName := by
  rw [charge_out spares.decoder]
  have cast (hc : (castTy? f).isSome = true ∨ (bytesTy? f).isSome = true) :
      charge K 1 (u sc) f < u sc abiDecodeName := by
    rw [charge_out (spares.cast f hc), dec.cast f hc]; exact dec.charged
  rcases hf with rfl | h | h | h
  · exact cast (.inl (by unfold castTy?; split <;> rfl))
  · obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
    exact cast (.inl (by unfold castTy?; rw [h]; rfl))
  · exact cast (.inr h)
  · rw [charge_out (enums f h).1, (enums f h).2]; exact dec.charged

/-- **Every generated statement**, copy, block and bytes, where the enums of `C` are outside `K` and
free at `u`. -/
theorem decode_statement (spares : Spares K) (dec : Decodes u sc) (keep : CountKeeps K u R sc)
    (enums : ∀ E, (lookupBy E C.enums).isSome = true → ¬ K E ∧ u sc E = 0)
    (g : DecodeGenerated C R e s) : WellFoundedRelation.rel
      (rank C K u h h' (.stmt s) sc) (rank C K u h h' (.hoist e) sc) :=
  of_count (Nat.lt_of_le_of_lt (value_le (sc := sc) g)
    (DecodeCodings.generated_lt (converts_free spares dec enums) keep g))

/-- `C` without its enums: the copy and the bytes block read nothing else of `C`. -/
private abbrev bare (C : Contract) : Contract := { C with enums := [] }

omit [FreshNames] in
private theorem bare_enums (E : String) (h : (lookupBy E (bare C).enums).isSome = true) :
    ¬ K E ∧ u sc E = 0 := nomatch (h : false = true)

omit [FreshNames] in
private theorem calls_none (e : RawExpr) : calls (fun _ => false) e = 0 := by
  apply RawExpr.rec (motive_1 := fun e => calls (fun _ => false) e = 0)
    (motive_2 := fun es => callsList (fun _ => false) es = 0) <;> intros <;> simp_all [calls, callsList]

/-- `K` without the enums of `C`. -/
def Enumless (C : Contract) (K : String → Prop) (f : String) : Prop :=
  K f ∧ ¬ (lookupBy f C.enums).isSome = true

omit [FreshNames] in
theorem Spares.enumless (spares : Spares K) : Spares (Enumless C K) :=
  ⟨(spares.hash ·.1), (spares.decoder ·.1), fun f hf => (spares.cast f hf ·.1)⟩

open Classical in
/-- **The copy, block and bytes statements of `DecodeGenerated` in `sc`, one by one**: the first and
the last for any enums of `C`; a statement of a block where it calls no enum in `K`, if `u`
charges no enum. -/
structure Statements (C : Contract) (K : String → Prop) (u : ElabScope → String → Nat)
    (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → (Nat × Nat) × Nat) (sc : ElabScope) :
    Prop where
  copy : CountKeeps K u R sc → ∀ {b b' : RawExpr} (T i n x), AbiDecodeOrdinary b → R b b' →
    WellFoundedRelation.rel (p (.stmt (.declMemory (.named "bytes") x (some b'))) sc)
      (p (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc)
  block : DecodeCodings.EnumsFree C (u sc) → ∀ {b T i n d sc' ss s}, DecodeInput b d →
    (∀ ty, T = .name ty → dynBytesTy ty = false) →
    AbiDecodeStmts C sc' T d i (headCheck d n) ss → s ∈ ss →
    (∀ a ∈ charged (.stmt s),
      calls (fun E => decide (K E ∧ (lookupBy E C.enums).isSome = true)) a = 0) →
    WellFoundedRelation.rel (p (.stmt s) sc)
      (p (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc)
  bytes : ∀ {b ty i n d s} (o L x j), DecodeInput b d → dynBytesTy ty = true →
    s ∈ bytesBlock ty d (32 * i) n o L x j → WellFoundedRelation.rel (p (.stmt s) sc)
      (p (.hoist (.call abiDecodeName [b, .name ty, .num i, .num n])) sc)

/-- **The three comparisons at the raised rank.** -/
theorem decode_statements (spares : Spares K) (dec : Decodes u sc) :
    Statements C K u R (rank C K u h h') sc where
  copy keep _ _ T i n x ordinary r :=
    have g : DecodeGenerated (bare C) R _ _ := .copy T i n x ordinary r
    of_count (Nat.lt_of_le_of_lt (value_le (sc := sc) g)
      (DecodeCodings.generated_lt (converts_free spares dec bare_enums) keep g))
  bytes o L x j input dyn hs :=
    have g : DecodeGenerated (bare C) (fun _ _ => False) _ _ := .bytes o L x j input dyn hs
    of_count (Nat.lt_of_le_of_lt (value_le (sc := sc) g)
      (DecodeCodings.generated_lt (converts_free spares dec bare_enums) nofun g))
  block enums {b T i n d sc' ss s} input other written hs free := by
    have g : DecodeGenerated C (fun _ _ => False) _ _ := .block input other written hs
    have low := DecodeCodings.generated_lt (u := charge (Enumless C K) 1 (u sc))
      (converts_free spares.enumless dec fun E hE => ⟨(·.2 hE), enums E hE⟩) nofun g
    refine of_count (Nat.lt_of_le_of_lt (Nat.le_trans ?_ (value_le (sc := sc) (k := h sc) g))
      (Nat.lt_of_lt_of_le low ?_))
    · refine DispatchReserve.value_mono (fun f hf => ⟨?_, Nat.le_refl _⟩) (.stmt s) sc free
      simp only [decide_eq_false_iff_not, not_and] at hf
      by_cases hK : K f <;> simp [charge, Enumless, hK, hf]
    · refine DispatchReserve.value_mono (q := fun _ => false) (p := .leading) (k := h sc)
        (k' := h sc) (fun f _ => ⟨?_, Nat.le_refl _⟩)
        (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc fun a _ => calls_none a
      by_cases hK : K f
      · simp only [charge, if_pos hK]; (split <;> omega)
      · simp [charge, Enumless, hK]

/-! ## The residual: an enum in `K` -/

/-- **The declaration of an enum `E` in `K`, not named `bytes` or `string`, does not drop**, in any
scope that charges the internal decoder at most one: the count is no lower, and at a tie the payment rises from zero to three. So the
block comparison of `DecodeLexLift.DecodeBounds` fails there, whatever `R` and the last component are. -/
theorem enum_rises {E : String} (R : RawExpr → RawExpr → Prop) (decoder : ¬ K abiDecodeName)
    (one : u sc abiDecodeName ≤ 1) (enum : (lookupBy E C.enums).isSome = true)
    (plain : dynBytesTy E = false) (mem : K E) (q : Call → ElabScope → Nat) :
    ∃ e s, DecodeGenerated C R e s ∧ ¬ WellFoundedRelation.rel
      (StatementLexLift.pair (StatementLexLift.pair (leading K u h) (payment K h')) q (.stmt s) sc)
      (StatementLexLift.pair (StatementLexLift.pair (leading K u h) (payment K h')) q (.hoist e) sc) := by
  obtain ⟨ms, he⟩ := Option.isSome_iff_exists.mp enum
  obtain ⟨w, hw⟩ : ∃ w, AbiDecodeFresh { funs := [] } "se" w := ⟨_, _, ⟨([], 0), {}, _, _, rfl⟩, rfl⟩
  obtain ⟨⟨reads, v⟩, hr⟩ : ∃ o, abiDecodeAt "uint8" ("b" : ByteSrc) w (.num (32 * 0)) = some o := by
    unfold abiDecodeAt; simp only [byte_type]; exact ⟨_, rfl⟩
  refine ⟨.call abiDecodeName [.name "b", .name E, .num 0, .num 1],
    .decl (.named E) w (some (.call E [.name w])),
    .block (.memory "b" nofun) (fun ty h => by cases h; exact plain)
      (.enum E w w ms reads v rfl he hr hw hw) (by simp), fun low => ?_⟩
  have count : 1 ≤ leading K u h (.stmt (.decl (.named E) w (some (.call E [.name w])))) sc := by
    refine Nat.le_trans ?_ (DispatchReserve.statement_call (.head _))
    simp only [DispatchReserve.scheme_call, charge, if_pos mem]; omega
  have pay : 3 ≤ payment K h' (.stmt (.decl (.named E) w (some (.call E [.name w])))) sc := by
    refine Nat.le_trans ?_ (DispatchReserve.statement_call (.head _))
    simp only [DispatchReserve.scheme_call, charge, if_pos mem]; omega
  have parent : leading K u h (.hoist (.call abiDecodeName [.name "b", .name E, .num 0, .num 1])) sc
      = u sc abiDecodeName := charge_out decoder
  have parentPay : payment K h' (.hoist (.call abiDecodeName
      [.name "b", .name E, .num 0, .num 1])) sc = 0 := (charge_out decoder).trans (by decide)
  have above := Nat.le_trans (Nat.le_of_eq parent) (Nat.le_trans one count)
  have rises := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_eq parentPay) (by decide)) pay
  rcases StatementLexLift.rel_iff.mp low with low | ⟨tie, _⟩
  · rcases StatementLexLift.rel_iff.mp low with low | ⟨_, low⟩
    · exact Nat.not_lt.mpr above low
    · exact Nat.lt_asymm rises low
  · exact Nat.ne_of_gt rises (congrArg Prod.snd tie)

/-! ## At `DispatchReserve.Callable` and the leading count -/

omit [FreshNames] in
/-- `Callable` holds none of the names used here. -/
theorem callable_spares : Spares Callable where
  hash := DispatchReserve.callable_written _ (.fixed (by decide))
  decoder := by
    rintro (h | ⟨h, _⟩)
    · exact absurd h (by decide)
    · exact h (by decide)
  cast _ hf := DispatchReserve.callable_written _ (.primitive (hf.elim (.inr ∘ .inl) .inl))

omit [FreshNames] in
/-- The charges of `LeadingCount` are `Paid`. -/
theorem lead_paid : EncodingRoute.Paid LeadingCount.lead := fun _ f hf free =>
  LeadingCount.encoder_charges (by
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at hf
    rcases hf with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide) free

omit [FreshNames] in
/-- Each of the two decoders costs one where neither it nor `#sliceDecode` is declared. -/
theorem lead_decoder (hf : f = "abi.decode" ∨ f = abiDecodeName) (free : Undeclared sc f)
    (slice : Undeclared sc "#sliceDecode") : LeadingCount.lead sc f = 1 := by
  have ⟨mem, partner⟩ : f ∈ CallCodings.coders ∧ LeadingCount.shares f = ["#sliceDecode"] := by
    rcases hf with rfl | rfl <;> decide
  refine LeadingCount.lead_one mem free ?_
  rw [partner, List.all_cons, List.all_nil, Bool.and_true, CallCodings.coding, slice]; decide

omit [FreshNames] in
/-- The charges of `LeadingCount` meet `Decodes` where neither the internal decoder nor
`#sliceDecode` is declared. -/
theorem lead_decodes (free : Undeclared sc abiDecodeName) (slice : Undeclared sc "#sliceDecode") :
    Decodes LeadingCount.lead sc :=
  ⟨lead_decoder (.inr rfl) free slice ▸ Nat.one_pos,
    fun f hf => LeadingCount.lead_silent sc f (hf.elim .inl (.inr ∘ .inr))⟩

/-- The rank at `Callable` and the leading count, with the heads of `DispatchReserve.raised`. -/
noncomputable abbrev final (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value (raised Callable 1 LeadingCount.lead .leading))
    (value (raised Callable 3 (fun _ => sliced hoistWeights.call) .payment))) (FreshCallValue.refined C)

omit [FreshNames] in
/-- **The inputs at `Callable`**, for each of the seven encoders. -/
theorem callable_input (builtin : sc.funs.all (·.1 != f) = true) (selected : isEncoder f = true) :
    ∀ a, EncodeInput (.call f args) a →
      WellFoundedRelation.rel (final C (.hoist a) sc) (final C (.hoist (.call f args)) sc) :=
  encoder_input callable_spares lead_paid builtin selected

/-- **The encoder's statements at `Callable`**. -/
theorem callable_encoder {k : DecodeKnot C} (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) (out : OutputsWithin R k)
    (keep : CountKeeps Callable LeadingCount.lead R sc) :
    EncoderCodings.StatementsBelow (weightedRank C (final C))
      (weightedRank C (final C) (.hoist (.call f args)) sc) k f args sc :=
  encoder_statements callable_spares lead_paid builtin selected out keep

-- The seven routes.
example : ∀ f ∈ ["abi.encode", "abi.encodePacked", "string.concat", "bytes.concat",
    "abi.encodeWithSelector", "abi.encodeWithSignature", "abi.encodeCall"], isEncoder f = true := by
  decide

omit [FreshNames] in
/-- **The request at `Callable`**: the field `DecodeBounds.request` in a scope that does not declare
`#sliceDecode`. -/
theorem callable_request (slice : Undeclared sc "#sliceDecode") : ∀ e a,
    Undeclared sc "abi.decode" → DecodeRequest C e a →
      WellFoundedRelation.rel (final C (.hoist a) sc) (final C (.hoist e) sc) :=
  fun _ _ free => decode_request callable_spares
    (lead_decoder (.inl rfl) free slice ▸ (DispatchReserve.charges_low _).1)

/-- **The statements at `Callable`**, one by one. -/
theorem callable_statements (free : Undeclared sc abiDecodeName)
    (slice : Undeclared sc "#sliceDecode") :
    Statements C Callable LeadingCount.lead R (final C) sc :=
  decode_statements callable_spares (lead_decodes free slice)

/-- **All generated statements at `Callable`**: the field `DecodeBounds.statement` in such a scope,
for a contract none of whose enums is `Callable` or counted. -/
theorem callable_statement (slice : Undeclared sc "#sliceDecode")
    (keep : CountKeeps Callable LeadingCount.lead R sc)
    (enums : ∀ E, (lookupBy E C.enums).isSome = true →
      ¬ Callable E ∧ LeadingCount.lead sc E = 0) : ∀ e s,
    Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      WellFoundedRelation.rel (final C (.stmt s) sc) (final C (.hoist e) sc) :=
  fun _ _ free => decode_statement callable_spares (lead_decodes free slice) keep enums

/-- **The same for any enums that are not counted, with their names left out of `Callable`.** -/
theorem enumless_statement (slice : Undeclared sc "#sliceDecode")
    (keep : CountKeeps (Enumless C Callable) LeadingCount.lead R sc)
    (enums : DecodeCodings.EnumsFree C (LeadingCount.lead sc)) : ∀ e s,
    Undeclared sc abiDecodeName → DecodeGenerated C R e s → WellFoundedRelation.rel
      (rank C (Enumless C Callable) LeadingCount.lead h h' (.stmt s) sc)
      (rank C (Enumless C Callable) LeadingCount.lead h h' (.hoist e) sc) :=
  fun _ _ free => decode_statement callable_spares.enumless (lead_decodes free slice) keep
    fun E hE => ⟨(·.2 hE), enums E hE⟩

/-- **Outputs at every measured knot** do not raise the count, in any scope, if `K` holds no silent
name. -/
theorem raised_outputs {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (silent : ∀ f, Silent f → ¬ K f) :
    OutputsWithin (fun e a => (∀ sc, count (charge K 1 (LeadingCount.lead sc)) a ≤
      count (charge K 1 (LeadingCount.lead sc)) e) ∧ RankPotential.Within C e a) (knotWith μ C) :=
  SliceCodings.outputsWithin_count μ C (w := fun sc => charge K 1 (LeadingCount.lead sc))
    fun sc f hf => (charge_out (silent f hf)).trans (LeadingCount.lead_silent sc f hf)

omit [FreshNames] in
/-- `Callable` holds no silent name, so neither does `Enumless C Callable`. -/
theorem callable_silent (f : String) (hf : Silent f) : ¬ Callable f :=
  DispatchReserve.callable_written f (hf.elim (.primitive ∘ .inr ∘ .inl)
    (·.elim (· ▸ .fixed (by decide)) (.primitive ∘ .inl)))

-- `callable_encoder` at a measured knot, with no hypothesis left on its outputs.
example {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) :
    EncoderCodings.StatementsBelow (weightedRank C (final C))
      (weightedRank C (final C) (.hoist (.call f args)) sc) (knotWith μ C) f args sc :=
  callable_encoder builtin selected (raised_outputs μ C callable_silent) fun _ _ h => h.1 sc

omit [FreshNames] in
/-- An ordinary name is `Callable`. -/
theorem color_callable : Callable "Color" := by
  refine .inr ⟨by decide, by decide, fun written => ?_⟩
  have first (p : String) (hp : 0 < p.endPos.byteIdx) (hne : 'C' ≠ p.get 0) :=
    HoistConditional.prefix_first_ne_export "Color" p hp hne
  have narrow : narrowTy? "Color" = none := by
    unfold narrowTy?; rw [first "uint" (by decide) (by decide), first "int" (by decide) (by decide)]; rfl
  generalize eq : "Color" = f at written
  cases written with
  | type p n =>
    have := congrArg (·.data.head?) eq
    unfold tyName at this; split at this <;> cases p <;> simp [PrimTy.toStr, toString] at this
  | fixed h => subst eq; exact absurd h (by decide)
  | bytePrefix n => have := congrArg (·.data.head?) eq; simp at this
  | mark n => have := congrArg (·.data.head?) eq; simp [abiBytesMark, toString] at this
  | primitive h =>
    subst eq
    have cast : castTy? "Color" = none := by unfold castTy?; rw [narrow]; rfl
    have bytes : bytesTy? "Color" = none := by
      unfold bytesTy?; rw [first "bytes" (by decide) (by decide)]; rfl
    simp [cast, bytes] at h

/-- **The counterexample at `Callable`**: a contract with one enum `Color`, in a scope that declares
nothing. So no `DecodeBounds` holds there at the final rank. -/
theorem callable_fails (R : RawExpr → RawExpr → Prop) :
    ¬ DecodeLexLift.DecodeBounds { vars := [], enums := [("Color", ["Red"])] } R
      (final { vars := [], enums := [("Color", ["Red"])] }) := fun bounds => by
  obtain ⟨e, s, g, rises⟩ := enum_rises (K := Callable) (u := LeadingCount.lead)
    (sc := { funs := [] }) (C := { vars := [], enums := [("Color", ["Red"])] }) (E := "Color") R
    callable_spares.decoder (DispatchReserve.charges_low _).1 rfl rfl color_callable
    (FreshCallValue.refined _)
  exact rises (bounds.statement { funs := [] } e s rfl g)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.callable_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_input
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.callable_encoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_encoder
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.callable_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.callable_statements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_statements
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.callable_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.enumless_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms enumless_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.raised_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode.callable_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callable_fails

end Solidity.ElabKnotLaws.RankClosed.RaisedEncodeDecode
