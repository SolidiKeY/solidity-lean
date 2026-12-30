import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderGeneratedLeading

/-!
# Encoder and decoder comparisons where a call costs what its head does

The entry scheme of `et3r-rank-closed-raised-entry` charges `#callValue` and the undeclared names, except
those of `TryPushCodings.Written` and `#sliceV`, at least a reserve, as a call and as a head. Unlike
`DispatchReserve.Callable`, this includes `abi.decode` and `#abiDecode` where they are undeclared.
It is not on this branch's base, so it enters by its conditions: `K sc` are the names raised in `sc`, any that
meet `Names`, and `u` is a leading charge that meets `Counts`, as `leadV2` and `LeadingCount.lead` do (`leadV2_counts`, `lead_counts`).
`Raised` is the entry's set, at any list of partners, and meets `Names` (`raised_names`). Heads are
arbitrary here: each parent is a hoist, and no statement generated here makes a call statement.

`entryRank C K u h h'` is the count with a reserve of one, the payment with a reserve of three, then
`FreshCallValue.refined C`.

| comparison | general form, under its conditions on the charges | at `entryRank` |
|---|---|---|
| inputs of the seven encoders, `f` undeclared | `input_drops` | `entry_input` |
| statements an encoder generates, `f` undeclared | `EncoderGeneratedLeading.statements_below` | `entry_statements` |
| request of `abi.decode`, undeclared | `request_drops` | `entry_request` |
| `DecodeLexLift.DecodeBounds`, all raw scopes | `decode_bounds` | `entry_bounds`, if enums are free |
| copy and bytes statements, any enums | | `entry_copy`, `entry_bytes` |
| a block or bytes statement that calls no charged enum, if none is named `#abiDecode` | `uncharged_drops` | `entry_statement` |

The scopes include those that declare `#sliceDecode`. The output relation enters only by `keep`, that it
does not raise the count; `entry_outputs` gives a relation that meets it at every measured knot.

**The enum premise is not free at the entry scheme.** `enums_iff`: the enums of `C` are free exactly if
none is in `K sc` and `u` charges none. `DecodeDeclaredSlice.enums_free` gives the second from the names;
the first is up to the scheme, and `Raised` holds every undeclared enum name outside `Written`, but
`#sliceV`. **There `DecodeBounds` is false** for an enum not named `bytes` or `string`: the decoder writes
`E x = E(w);`, whose count and payment are at least those of its call `#abiDecode(b, E, 0, 1)`, and
`refined C` does not drop either (`enum_fails`, `entry_fails`; `color_fails` has the enum `Color` in a scope
that declares nothing). A run below asks for that statement.

**A way round**: leave the enums of `C` out of `K` (`Enumless`). All comparisons above then hold at `leadV2`
if no enum is named `#callValue` or in `CallCodings.coders`: an encoder, a decoder, `ecrecover` or
`erc7201` (`enumless_bounds`, and `Names.enumless` for the others). Whether the other routes of the entry scheme allow this is not examined here.

**Left open**: at `Raised`, which block statements that call a charged enum drop, beyond that one, which does
not. The structural bounds of the two routes are not treated, and
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open Encodings (EncodeInput isEncoder)
open Decode CallEntry
open DecodeCodings (EnumsFree request_charge)
open DecodeDeclaredSlice (leadV2 generated_drops)
open DecodeLexLift (DecodeBounds Undeclared)
open DispatchReserve (Scheme value scheme charge charge_le charged)
open EncodingRoute (Paid)
open FreshCallValue (refined)
open LoopCodings (calls callsList)
open LoopPayment (hoistWeights)
open OutputCodings (Silent count callWeights)
open SliceDecodeCosts (Converts)
open SlicePayment (sliced)
open StatementLexLift (rel_iff)
open TryPushCodings (Written)

/-! ## At arbitrary schemes -/

/-- The leading count at the charges `c` of calls and `h` of heads, then `m`, then `q`. -/
abbrev rank (c h : ElabScope → String → Nat) (m q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value fun sc => scheme (c sc) (h sc) .leading) m) q

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {c h h' u : ElabScope → String → Nat} {m q : Call → ElabScope → Nat} {B : ElabScope → Scheme}
  {f E : String} {args : List RawExpr}

private theorem of_count {i j : Call} (low : value (fun sc => scheme (c sc) (h sc) .leading) i sc <
      value (fun sc => scheme (c sc) (h sc) .leading) j sc) :
    WellFoundedRelation.rel (rank c h m q i sc) (rank c h m q j sc) :=
  .left _ _ (.left _ _ low)

/-- **The inputs of an undeclared encoder**: the hypothesis `input` of
`EncodingRoute.encoding_at_scope`, at any charges that are `Paid`. -/
theorem input_drops (paid : Paid c) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) : ∀ a, EncodeInput (.call f args) a →
      WellFoundedRelation.rel (rank c h m q (.hoist a) sc) (rank c h m q (.hoist (.call f args)) sc) :=
  fun _ ha => of_count (EncodingRoute.input_count (paid sc f selected builtin) ha)

/-- **The request of `abi.decode`** drops with the last component, where neither of the first two charges
the internal decoder more. -/
theorem request_drops (atom : (B sc).w.atom = 0) (first : c sc abiDecodeName ≤ c sc "abi.decode")
    (pay : (B sc).w.call abiDecodeName ≤ (B sc).w.call "abi.decode") {e a : RawExpr}
    (last : q (.hoist a) sc < q (.hoist e) sc) (r : DecodeRequest C e a) :
    WellFoundedRelation.rel (rank c h (value B) q (.hoist a) sc)
      (rank c h (value B) q (.hoist e) sc) := by
  have low {w : ExprWeights} (free : w.atom = 0) (le : w.call abiDecodeName ≤ w.call "abi.decode") :
      exprPotential w a ≤ exprPotential w e := by
    obtain ⟨n, ha, he⟩ := request_charge r w free
    rw [ha, he]; exact Nat.add_le_add_right le n
  exact rel_iff.mpr <| .of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr <| .inr
    ⟨low (w := callWeights (c sc)) rfl first, low atom pay⟩) last

/-- **The decoder bounds**, from the charges of the two decoders and of the conversion names, each where
the call on the larger side is undeclared. `DecodeDeclaredSlice.decodeBounds` is the case of a reserve at
`#callValue` alone. -/
theorem decode_bounds [FreshNames] (atom : ∀ sc, (B sc).w.atom = 0)
    (first : ∀ sc, Undeclared sc "abi.decode" → c sc abiDecodeName ≤ c sc "abi.decode")
    (pay : ∀ sc, Undeclared sc "abi.decode" →
      (B sc).w.call abiDecodeName ≤ (B sc).w.call "abi.decode")
    (names : ∀ sc, Undeclared sc abiDecodeName → ∀ f, Converts C f → c sc f < c sc abiDecodeName)
    (keep : ∀ e a, R e a → ∀ sc, count (c sc) a ≤ count (c sc) e)
    (last : ∀ sc e a, DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    DecodeBounds C R (rank c h (value B) q) where
  request sc e a free r := request_drops (atom sc) (first sc free) (pay sc free) (last sc e a r) r
  statement sc _ _ free g := of_count (generated_drops rfl (names sc free) (fun e a r => keep e a r sc) g)

/-- A call costs its charge if its arguments are atoms. -/
private theorem atoms_cost {w : ExprWeights} (atom : w.atom = 0) (b T : String) (i n : Nat) :
    exprPotential w (.call f [.name b, .name T, .num i, .num n]) = w.call f := by
  simp [exprPotential, exprPotentials, atom]

/-- **An enum that costs at least what `#abiDecode` does, in both components, refutes the bounds** at
`refined C`, if `sc` does not declare `#abiDecode`: the statement `E x = E(w);` does not drop. -/
theorem enum_fails [FreshNames] {A : ElabScope → Scheme} (atom : (A sc).w.atom = 0 ∧ (B sc).w.atom = 0)
    (first : (A sc).w.call abiDecodeName ≤ (A sc).w.call E)
    (pay : (B sc).w.call abiDecodeName ≤ (B sc).w.call E)
    (free : Undeclared sc abiDecodeName) (enum : (lookupBy E C.enums).isSome = true)
    (plain : dynBytesTy E = false) (address : E ≠ "address") (literal : E ≠ bytesLitName) :
    ¬ DecodeBounds C R (StatementLexLift.pair (StatementLexLift.pair (value A) (value B)) (refined C)) :=
  fun bounds => by
  obtain ⟨_, g, _⟩ := DecodeCodings.enum_written (fun _ _ => False) (fun _ => 0) enum plain "b" 0 1
  obtain ⟨w, x, g⟩ : ∃ w x, DecodeGenerated C R (.call abiDecodeName
      [.name "b", .name E, .num 0, .num 1]) (.decl (.named E) x (some (.call E [.name w]))) := by
    cases g with
    | copy _ _ _ _ _ h => exact h.elim
    | bytes _ _ _ _ _ dyn => rw [plain] at dyn; cases dyn
    | block input other blocks _ =>
      have none (h : lookupBy E C.enums = none) : False := by rw [h] at enum; cases enum
      cases blocks with
      | enum ty w x ms reads v ht he hr fw fx =>
        cases ht
        exact ⟨w, x, .block input other (.enum _ w x ms reads v rfl he hr fw fx) (by simp)⟩
      | value _ _ _ _ _ ht he => cases ht; exact (none he).elim
      | nested _ _ _ _ hg | nestedDyn _ _ _ _ _ _ _ hg | struct _ _ _ _ hg | fixed _ _ _ _ _ _ hg
      | array _ _ _ _ _ _ _ hg => exact (none (hg E rfl).1).elim
  have below {S : ElabScope → Scheme} (atom : (S sc).w.atom = 0)
      (le : (S sc).w.call abiDecodeName ≤ (S sc).w.call E) :
      value S (.hoist (.call abiDecodeName [.name "b", .name E, .num 0, .num 1])) sc ≤
        value S (.stmt (.decl (.named E) x (some (.call E [.name w])))) sc :=
    Nat.le_trans (Nat.le_of_eq (atoms_cost atom ..)) <| Nat.le_trans le <|
      Nat.le_trans (Nat.le_add_right _ _) (DispatchReserve.statement_call (.head _))
  have one := below atom.1 first
  have two := below atom.2 pay
  have three := SliceDecodeCosts.conversion_fails (C := C) (sc := sc) "b" E E w x 0 1 address literal _
    (Nat.le_refl _)
  rcases rel_iff.mp (bounds.statement sc _ _ free g) with low | ⟨_, low⟩
  · rcases rel_iff.mp low with low | ⟨_, low⟩
    · exact Nat.not_lt.mpr one low
    · exact Nat.not_lt.mpr two low
  · simp only [refined, FreshCallValue.selfCall?, show abiDecodeName ≠ callValueName by decide,
      false_and, if_false] at low
    exact three (Nat.lt_of_mul_lt_mul_left low)

/-! ## A block statement beside a raised enum -/

private theorem calls_none (e : RawExpr) : calls (fun _ => false) e = 0 := by
  apply RawExpr.rec (motive_1 := fun e => calls (fun _ => false) e = 0)
    (motive_2 := fun es => callsList (fun _ => false) es = 0) <;> intros <;> simp_all [calls, callsList]

/-- **A block or bytes statement that calls no charged enum drops**, if no enum is
named `#abiDecode`. -/
theorem uncharged_drops [FreshNames] (pos : 0 < c sc abiDecodeName)
    (names : ∀ f, Converts C f → c sc f < c sc abiDecodeName ∨ (lookupBy f C.enums).isSome = true)
    (own : lookupBy abiDecodeName C.enums = none) {e : RawExpr} {s : RawStmt}
    (g : DecodeGenerated C (fun _ _ => False) e s) (free : ∀ a ∈ charged (.stmt s),
      calls (fun E => (lookupBy E C.enums).isSome && c sc E != 0) a = 0) :
    WellFoundedRelation.rel (rank c h m q (.stmt s) sc) (rank c h m q (.hoist e) sc) := by
  let bad := fun E => (lookupBy E C.enums).isSome && c sc E != 0
  let c' := fun f => if bad f then 0 else c sc f
  have at_ : c' abiDecodeName = c sc abiDecodeName := by simp [c', bad, own]
  have low := generated_drops (S := fun _ => scheme c' (h sc) .leading) (sc := sc) rfl (fun f hf => by
    rw [at_]
    by_cases hb : bad f = true
    · simpa [c', hb] using pos
    · simp only [c', if_neg hb]
      refine (names f hf).elim id fun enum => ?_
      have : c sc f = 0 := by simpa [bad, enum] using hb
      omega) (fun _ _ h => h.elim) g
  refine of_count (Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le low ?_))
  · exact DispatchReserve.value_mono (q := bad) (p := .leading) (k := h sc) (k' := h sc)
      (fun f hf => ⟨by simp [c', hf], Nat.le_refl _⟩) (.stmt s) sc free
  · exact DispatchReserve.value_mono (q := fun _ => false) (p := .leading) (k := h sc) (k' := h sc)
      (fun f _ => ⟨by simp only [c']; split <;> omega, Nat.le_refl _⟩) (.hoist e) sc
      fun a _ => calls_none a

/-! ## At the entry charges -/

/-- What the comparisons ask of the names `K sc` that are raised in `sc`. -/
structure Names (K : ElabScope → String → Prop) : Prop where
  written : ∀ sc f, Written f → ¬ K sc f
  decode : ∀ sc, Undeclared sc "abi.decode" → K sc "abi.decode"
  internal : ∀ sc, Undeclared sc abiDecodeName → K sc abiDecodeName

/-- What they ask of the leading charge `u`. -/
structure Counts (u : ElabScope → String → Nat) : Prop where
  paid : Paid u
  silent : ∀ sc f, Silent f → u sc f = 0
  low : ∀ sc, u sc abiDecodeName ≤ 1

/-- **The landed leading charge meets them.** The reserve covers `#abiDecode` where a declared `#sliceDecode`
frees it. -/
theorem lead_counts : Counts LeadingCount.lead where
  paid sc f hf free := by
    refine LeadingCount.encoder_charges ?_ free
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at hf
    rcases hf with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  silent := LeadingCount.lead_silent
  low sc := (DispatchReserve.charges_low _).1

/-- **So does the second leading charge.** -/
theorem leadV2_counts : Counts leadV2 where
  paid sc f hf free := by
    have c := lead_counts.paid sc f hf free
    have other : f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"] := fun hm =>
      absurd hf ((by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"],
        ¬ isEncoder g = true) f hm)
    exact ⟨(DecodeDeclaredSlice.leadV2_other (by decide)).trans c.byte,
      (DecodeDeclaredSlice.leadV2_other (by decide)).trans c.hash,
      Nat.lt_of_lt_of_eq c.call (DecodeDeclaredSlice.leadV2_other other).symm⟩
  silent sc f hf := Nat.le_zero.mp <| Nat.le_trans (charge_le _ _).1
    (Nat.le_of_eq (DecodeDeclaredSlice.reservedV2_silent sc f hf))
  low sc := DecodeDeclaredSlice.leadV2_le_one sc _

/-- The leading charge of calls. -/
noncomputable abbrev lead (K : ElabScope → String → Prop) (u : ElabScope → String → Nat)
    (sc : ElabScope) : String → Nat := charge (K sc) 1 (u sc)

/-- The payment of calls. -/
noncomputable abbrev pay (K : ElabScope → String → Prop) (sc : ElabScope) : String → Nat :=
  charge (K sc) 3 (sliced hoistWeights.call)

/-- **The common rank**, with any heads `h` of the count and `h'` of the payment. -/
noncomputable abbrev entryRank (C : Contract) (K : ElabScope → String → Prop)
    (u h h' : ElabScope → String → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  rank (lead K u) h (value fun sc => scheme (pay K sc) (h' sc) .payment) (refined C)

variable {K : ElabScope → String → Prop}

/-- The raised charges are `Paid`. -/
theorem lead_paid (N : Names K) (U : Counts u) : Paid (lead K u) := fun sc f hf free =>
  have c := U.paid sc f hf free
  ⟨(if_neg (N.written sc _ (.fixed (by decide)))).trans c.byte,
    (if_neg (N.written sc _ (.fixed (by decide)))).trans c.hash,
    Nat.lt_of_lt_of_le c.call (charge_le _ _).1⟩

/-- The raised charges are zero on silent names. -/
theorem lead_silent (N : Names K) (U : Counts u) (sc : ElabScope) (f : String) (hf : Silent f) :
    lead K u sc f = 0 :=
  (if_neg (N.written sc f (hf.elim (.primitive ∘ .inr ∘ .inl)
    (·.elim (· ▸ .fixed (by decide)) (.primitive ∘ .inl))))).trans (U.silent sc f hf)

/-- **The inputs of the seven encoders.** -/
theorem entry_input (N : Names K) (U : Counts u) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) : ∀ a, EncodeInput (.call f args) a → WellFoundedRelation.rel
      (entryRank C K u h h' (.hoist a) sc) (entryRank C K u h h' (.hoist (.call f args)) sc) :=
  input_drops (lead_paid N U) builtin selected

/-- **The statements that an encoder generates**: the hypothesis `low` of
`EncodingRoute.encoding_at_scope`, at a knot whose outputs lie in `R`. -/
theorem entry_statements [FreshNames] {k : DecodeKnot C} (N : Names K) (U : Counts u)
    (builtin : sc.funs.all (·.1 != f) = true) (selected : isEncoder f = true)
    (out : OutputsWithin R k) (keep : ∀ e a, R e a → count (lead K u sc) a ≤ count (lead K u sc) e) :
    EncoderCodings.StatementsBelow (weightedRank C (entryRank C K u h h'))
      (weightedRank C (entryRank C K u h h') (.hoist (.call f args)) sc) k f args sc :=
  EncoderGeneratedLeading.statements_below (lead_paid N U) builtin selected
    fun e _ v run => keep e _ (out e _ v run)

/-- An undeclared internal decoder costs at least the reserve. -/
theorem decoder_pos (N : Names K) (free : Undeclared sc abiDecodeName) : 0 < lead K u sc abiDecodeName := by
  rw [lead, charge, if_pos (N.internal sc free)]; exact Nat.le_max_right _ _

/-- **The internal decoder costs no more than a name in `K sc`**, in both components. -/
theorem decoder_le (U : Counts u) (raised : K sc f) :
    lead K u sc abiDecodeName ≤ lead K u sc f ∧ pay K sc abiDecodeName ≤ pay K sc f := by
  have top {r : Nat} {v : String → Nat} (low : v abiDecodeName ≤ r) :
      charge (K sc) r v abiDecodeName ≤ charge (K sc) r v f :=
    Nat.le_trans (charge_le _ _).2 <| Nat.le_trans (Nat.max_le.mpr ⟨low, Nat.le_refl _⟩) <| by
      rw [charge, if_pos raised]; exact Nat.le_max_right _ _
  exact ⟨top (U.low sc), top (DispatchReserve.charges_low (sc := sc) _).2⟩

private theorem primitive_lt (N : Names K) (U : Counts u) (free : Undeclared sc abiDecodeName)
    (hf : Converts C f) : lead K u sc f < lead K u sc abiDecodeName ∨
      (lookupBy f C.enums).isSome = true := by
  have pos := decoder_pos (u := u) N free
  have zero (hs : Silent f) : lead K u sc f < lead K u sc abiDecodeName :=
    Nat.lt_of_le_of_lt (Nat.le_of_eq (lead_silent N U sc f hs)) pos
  rcases hf with rfl | hf | hf | hf
  · exact .inl (zero (.inl (by unfold castTy?; split <;> rfl)))
  · obtain ⟨t, hf⟩ := Option.isSome_iff_exists.mp hf
    exact .inl (zero (.inl (by unfold castTy?; rw [hf]; rfl)))
  · exact .inl (zero (.inr (.inr hf)))
  · exact .inr hf

private theorem refined_request (sc : ElabScope) (e a : RawExpr) (r : DecodeRequest C e a) :
    refined C (.hoist a) sc < refined C (.hoist e) sc :=
  RefinedPotential.transfer_hoist (DecodeCodings.request_potential r sc)

/-- **The request of `abi.decode`**, in every contract. The first two components do not rise and
`refined C` drops. -/
theorem entry_request (N : Names K) (U : Counts u) (free : Undeclared sc "abi.decode")
    {e a : RawExpr} (r : DecodeRequest C e a) : WellFoundedRelation.rel
      (entryRank C K u h h' (.hoist a) sc) (entryRank C K u h h' (.hoist e) sc) :=
  have low := decoder_le U (N.decode sc free)
  request_drops rfl low.1 low.2 (refined_request sc e a r) r

/-- **The decoder bounds in every raw scope**, where the enums are free (`enums_iff`). -/
theorem entry_bounds [FreshNames] (N : Names K) (U : Counts u)
    (enums : ∀ sc, EnumsFree C (lead K u sc))
    (keep : ∀ e a, R e a → ∀ sc, count (lead K u sc) a ≤ count (lead K u sc) e) :
    DecodeBounds C R (entryRank C K u h h') :=
  decode_bounds (fun _ => rfl) (fun sc free => (decoder_le U (N.decode sc free)).1)
    (fun sc free => (decoder_le U (N.decode sc free)).2)
    (fun sc free f hf => (primitive_lt N U free hf).elim id fun enum => by
      rw [enums sc f enum]
      exact decoder_pos N free)
    keep refined_request

/-- **Outputs at every measured knot** do not raise the count, in any scope: the premise `keep`. -/
theorem entry_outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (N : Names K) (U : Counts u) :
    OutputsWithin (fun e a => (∀ sc, count (lead K u sc) a ≤ count (lead K u sc) e) ∧
      RankPotential.Within C e a) (knotWith μ C) :=
  SliceCodings.outputsWithin_count μ C (lead_silent N U)

/-- **The enums are free exactly if none is raised and `u` charges none.** -/
theorem enums_iff : EnumsFree C (lead K u sc) ↔
    ∀ E, (lookupBy E C.enums).isSome = true → ¬ K sc E ∧ u sc E = 0 := by
  refine forall_congr' fun E => imp_congr_right fun _ => ?_
  by_cases k : K sc E <;> simp [lead, charge, k]

/-- **The enum premise at `leadV2`**: `DecodeDeclaredSlice.enums_free` covers the charge, by the names, and
the scheme has to leave the enums out of `K sc`. -/
theorem enums_supplied (names : ∀ f ∈ callValueName :: CallCodings.coders, lookupBy f C.enums = none)
    (out : ∀ E, (lookupBy E C.enums).isSome = true → ¬ K sc E) : EnumsFree C (lead K leadV2 sc) :=
  enums_iff.mpr fun E enum => ⟨out E enum, Nat.le_zero.mp <| Nat.le_trans (charge_le _ _).1
    (Nat.le_of_eq (DecodeDeclaredSlice.enums_free names sc E enum))⟩

/-- Copy and bytes statements read nothing of `C`, so they are generated without its enums too. -/
private theorem entry_plain [FreshNames] (N : Names K) (U : Counts u) (free : Undeclared sc abiDecodeName)
    (keep : ∀ e a, R e a → count (lead K u sc) a ≤ count (lead K u sc) e) {e : RawExpr} {s : RawStmt}
    (g : DecodeGenerated { C with enums := [] } R e s) :
    WellFoundedRelation.rel (entryRank C K u h h' (.stmt s) sc) (entryRank C K u h h' (.hoist e) sc) :=
  of_count (generated_drops rfl (fun _ hf =>
    (primitive_lt (C := { C with enums := [] }) N U free hf).elim id fun h => nomatch (h : false = true)) keep g)

/-- **The copy of the byte string**, for any enums. -/
theorem entry_copy [FreshNames] (N : Names K) (U : Counts u) (free : Undeclared sc abiDecodeName)
    (keep : ∀ e a, R e a → count (lead K u sc) a ≤ count (lead K u sc) e) {b b' : RawExpr} (T : RawExpr)
    (i n : Nat) (x : String) (ordinary : AbiDecodeOrdinary b) (r : R b b') : WellFoundedRelation.rel
      (entryRank C K u h h' (.stmt (.declMemory (.named "bytes") x (some b'))) sc)
      (entryRank C K u h h' (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc) :=
  entry_plain N U free keep (.copy T i n x ordinary r)

/-- **The statements of the block for a byte string**, for any enums. -/
theorem entry_bytes [FreshNames] (N : Names K) (U : Counts u) (free : Undeclared sc abiDecodeName)
    {b : RawExpr} {ty : String} {i n : Nat} {d : ByteSrc} {s : RawStmt} (o L x j : String)
    (input : DecodeInput b d) (dyn : dynBytesTy ty = true) (hs : s ∈ bytesBlock ty d (32 * i) n o L x j) :
    WellFoundedRelation.rel (entryRank C K u h h' (.stmt s) sc)
      (entryRank C K u h h' (.hoist (.call abiDecodeName [b, .name ty, .num i, .num n])) sc) :=
  entry_plain (R := fun _ _ => False) N U free nofun (.bytes o L x j input dyn hs)

/-- **A block or bytes statement that calls no charged enum**, if none is named `#abiDecode`. -/
theorem entry_statement [FreshNames] (N : Names K) (U : Counts u) (free : Undeclared sc abiDecodeName)
    (own : lookupBy abiDecodeName C.enums = none) {e : RawExpr} {s : RawStmt}
    (g : DecodeGenerated C (fun _ _ => False) e s) (calm : ∀ a ∈ charged (.stmt s),
      calls (fun E => (lookupBy E C.enums).isSome && lead K u sc E != 0) a = 0) :
    WellFoundedRelation.rel (entryRank C K u h h' (.stmt s) sc) (entryRank C K u h h' (.hoist e) sc) :=
  uncharged_drops (decoder_pos N free)
    (fun _ => primitive_lt N U free) own g calm

/-- **The counterexample**: an enum in `K sc`, not named `bytes` or `string`, where `sc` does not declare
`#abiDecode`. -/
theorem entry_fails [FreshNames] (N : Names K) (U : Counts u) (free : Undeclared sc abiDecodeName)
    (enum : (lookupBy E C.enums).isSome = true) (plain : dynBytesTy E = false) (raised : K sc E) :
    ¬ DecodeBounds C R (entryRank C K u h h') :=
  enum_fails (A := fun sc => scheme (lead K u sc) (h sc) .leading) (E := E) (sc := sc) ⟨rfl, rfl⟩
    (decoder_le U raised).1 (decoder_le U raised).2 free enum plain
    (fun e => N.written sc E (e ▸ .primitive (.inr (.inr (.inr rfl)))) raised)
    (fun e => N.written sc E (e ▸ .fixed (by decide)) raised)

/-! ## The names of the entry scheme -/

/-- **The names that the entry scheme raises in `sc`**, `partners f` being the names whose charge is tied to
that of `f`; no result here depends on them. -/
def Raised (partners : String → List String) (sc : ElabScope) (f : String) : Prop :=
  f = callValueName ∨ (∃ g ∈ f :: partners f, Undeclared sc g) ∧ ¬ Written f ∧ f ≠ sliceViewName

/-- **They meet `Names`.** -/
theorem raised_names (partners : String → List String) : Names (Raised partners) where
  written _ f hf k := k.elim (fun e => DispatchReserve.callable_written f hf (.inl e)) (·.2.1 hf)
  decode _ free := .inr ⟨⟨_, .head _, free⟩,
    fun hf => PassCodings.coding_unwritten hf (by decide), by decide⟩
  internal _ free := .inr ⟨⟨_, .head _, free⟩,
    fun hf => PassCodings.coding_unwritten hf (by decide), by decide⟩

/-- The rank with the heads of the entry scheme, which cost what the calls do. -/
example (partners : String → List String) :
    entryRank C (Raised partners) u (lead (Raised partners) u) (pay (Raised partners)) =
      StatementLexLift.pair (StatementLexLift.pair
        (value fun sc => scheme (charge (Raised partners sc) 1 (u sc)) (charge (Raised partners sc) 1 (u sc))
          .leading)
        (value fun sc => scheme (charge (Raised partners sc) 3 (sliced hoistWeights.call))
          (charge (Raised partners sc) 3 (sliced hoistWeights.call)) .payment)) (refined C) := rfl

/-- `K` without the enums of `C`. -/
def Enumless (C : Contract) (K : ElabScope → String → Prop) (sc : ElabScope) (f : String) : Prop :=
  K sc f ∧ lookupBy f C.enums = none

/-- They still meet `Names` if no enum is named `abi.decode` or `#abiDecode`. -/
theorem Names.enumless (N : Names K) (names : lookupBy "abi.decode" C.enums = none)
    (internal : lookupBy abiDecodeName C.enums = none) :
    Names (Enumless C K) :=
  ⟨fun sc f hf k => N.written sc f hf k.1, fun sc free => ⟨N.decode sc free, names⟩,
    fun sc free => ⟨N.internal sc free, internal⟩⟩

/-- **The decoder bounds at the entry scheme with the enums left out**, at `leadV2` and in every raw scope,
if no enum is named `#callValue` or in `CallCodings.coders`. -/
theorem enumless_bounds [FreshNames] (partners : String → List String)
    (names : ∀ f ∈ callValueName :: CallCodings.coders, lookupBy f C.enums = none)
    (keep : ∀ e a, R e a → ∀ sc, count (lead (Enumless C (Raised partners)) leadV2 sc) a ≤
      count (lead (Enumless C (Raised partners)) leadV2 sc) e) :
    DecodeBounds C R (entryRank C (Enumless C (Raised partners)) leadV2 h h') :=
  entry_bounds ((raised_names partners).enumless (names _ (by decide)) (names _ (by decide))) leadV2_counts
    (fun _ => enums_supplied names fun E enum k => by rw [k.2] at enum; cases enum) keep

/-- The passes do not write the name `Color`. -/
theorem color_unwritten : ¬ Written "Color" := by
  have first {p : String} (hp : 0 < p.endPos.byteIdx) (ne : 'C' ≠ p.get 0) :=
    HoistConditional.prefix_first_ne_export "Color" p hp ne
  have narrow : narrowTy? "Color" = none := by
    unfold narrowTy?
    rw [first (p := "uint") (by decide) (by decide), first (p := "int") (by decide) (by decide)]; rfl
  have none : castTy? "Color" = none ∧ bytesTy? "Color" = none := by
    constructor
    · unfold castTy?; rw [narrow]; rfl
    · unfold bytesTy?; rw [first (p := "bytes") (by decide) (by decide)]; rfl
  generalize eq : "Color" = f at none
  intro hf
  cases hf with
  | type p n => cases p <;> (unfold tyName at eq; split at eq <;>
      simp [String.ext_iff, toString, PrimTy.toStr] at eq)
  | primitive prim => subst eq; simp [none] at prim
  | fixed h => subst eq; exact absurd h (by decide)
  | bytePrefix n => simp [String.ext_iff] at eq
  | mark n => simp [String.ext_iff, abiBytesMark, toString] at eq

/-- A contract with one enum. -/
def painted : Contract := { vars := [], enums := [("Color", ["Red"])] }

/-- **With the enums raised the bounds fail for `painted`**, at any partners, outputs and heads. -/
theorem color_fails [FreshNames] (partners : String → List String) :
    ¬ DecodeBounds painted R (entryRank painted (Raised partners) leadV2 h h') :=
  entry_fails (raised_names partners) leadV2_counts (sc := { funs := [] }) (E := "Color") rfl rfl rfl
    (.inr ⟨⟨_, .head _, rfl⟩, color_unwritten, by decide⟩)

/-- Callbacks that stop at the declaration of a converted value. -/
private def spy : DecodeKnot painted
  | .stmt (.decl (.named E) _ (some (.call f [.name _]))) => throw s!"{E} by {f}"
  | .stmt _ => pure []
  | .hoist e => pure ([], e)
  | .callRet .. => throw ""

/-- What `run` throws in the scope that declares nothing, after `bytes memory b = new bytes(32);`. -/
private def thrown (run : ElabM (SProg painted × RawExpr)) : Option String :=
  match (do
    let _ ← elabStmtsP painted
      [.declMemory (.named "bytes") "b" (some (.newArr (.named "bytes") (.num 32)))]
    run) { funs := [] } ([], 0) {} with
  | .ok _ => none | .error e => some e

-- Production decodes to the enum, and its internal decoder asks for the statement of `enum_fails`.
#guard thrown (Solidity.hoist painted (.call "abi.decode" [.name "b", .name "Color"])) == none
#guard thrown (hoistDecode painted spy abiDecodeName [.name "b", .name "Color", .num 0, .num 1]) ==
  some "Color by Color"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.entry_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_input
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.entry_statements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_statements
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.entry_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_request
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.entry_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.entry_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_copy
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.entry_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_bytes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.entry_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.enumless_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms enumless_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode.color_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms color_fails

end Solidity.ElabKnotLaws.RankClosed.EntryEncodeDecode
