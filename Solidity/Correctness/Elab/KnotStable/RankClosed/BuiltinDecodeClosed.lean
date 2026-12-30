import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeScopedRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecoderReservedComparisons
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputsPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential

/-!
# The decoder field at the common reserved rank

`rank A B C` is `pair (pair (value A) (value B)) (refined C)`: a leading and a payment component of
`DispatchReserve`, given by schemes `A` and `B` that may read the scope, before
`FreshCallValue.refined C`. At `DispatchReserve.leading` and `.payment` it is the landed reserved rank.

* `decode_field`: the field `RankCompose.OpenRoutes.decode` at `rank A B C`, with the guards of the
  field and no others, for schemes that are the landed ones in every scope that does not declare
  `#sliceDecode` (`LandedOutside`).
* `decode_field_landed`: the same conclusion at the landed schemes, for a call in a scope that does not
  declare `#sliceDecode`. It is not the whole field: in the other scopes `LeadingCount.lead` leaves all
  three decoders free, so there the landed count pays for no generated statement, and no comparison of
  the decoder is assumed there at this charge.

**Proved here.** The last component drops from `abi.decode` to `#abiDecode`, so that request is lower
exactly where the pair in front does not rise (`request_iff`). At the landed schemes it does not rise in
any scope that does not declare `abi.decode` (`landed_request`): also where only `#abiDecode` is
declared, and where `#sliceDecode` is. So no hypothesis is left on the request at the landed schemes.
In scopes that declare neither `#abiDecode` nor `#sliceDecode` the statements for a byte string are
lower too, in every contract (`landed_bytes`). `DecoderReservedComparisons` has such comparisons at
schemes that charge a call of `#callValue` nothing; the landed leading scheme charges it, so they are
proved again at that scheme, from `DecodeCodings.generated_lt`.
`decode_route_on` restricts the scopes of `DecodeScopedRoute.decode_route`.

**Hypotheses that remain**, and the plan step that is to discharge each:

* `member`, the bounds `MemberScoped`, and `out`, the outputs `OutputsWithin`:
  `et3r-rank-open-discharge`;
* `outside`, the copy and the statements of a block that is not for a byte string (`Blocks`), at the
  landed schemes, in scopes that declare neither `#abiDecode` nor `#sliceDecode`. `landed_blocks` proves
  it if `R` does not raise the reserved count, which `et3r-rank-open-discharge` is to supply with its
  `R`, and no enum of `C` is named `#callValue` or like a charged coder. Only the block uses the
  condition on enums. No step is known to supply that one, and a `Contract` need not meet it: an enum's
  block calls the enum's own name, and `DecodeCodings.enum_needed` shows for the count alone that a
  charge on that name can lose the drop;
* `sliceRequest` and `sliceStatements`, the request and the same statements at `A` and `B`, in scopes
  that declare `#sliceDecode`: `et3r-rank-closed-decode-declared-slice`, which also chooses `A` and `B`.

`et3r-rank-closed-builtin-routes` is to supply the last two items at the charge it uses.
`Statements` ranges over `DecodeGenerated`, which admits more statements than one run emits.

**`Solidity.Goals.elabKernelTotal` is not proved here** and stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.BuiltinDecodeClosed
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases ElabAgree.HoistBuiltinDecreases.Decode
open DecodeLexLift (DecodeBounds Undeclared)
open DispatchReserve (Scheme Light value)
open ScopedEntryRoute (MemberScoped)
open StatementLexLift (Stays rel_iff)

/-- `sc` declares a function named `#sliceDecode`. -/
abbrev DeclaresSlice (sc : ElabScope) : Prop := sc.funs.any (·.1 == "#sliceDecode") = true

/-- The two components in front, at a leading scheme `A` and a payment scheme `B`. -/
noncomputable abbrev front (A B : ElabScope → Scheme) : Call → ElabScope → Nat × Nat :=
  StatementLexLift.pair (value A) (value B)

/-- The nested rank at a leading scheme `A` and a payment scheme `B`. -/
noncomputable abbrev rank (A B : ElabScope → Scheme) (C : Contract) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (front A B) (FreshCallValue.refined C)

/-- The common reserved rank at the landed schemes. -/
noncomputable abbrev landed (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  rank DispatchReserve.leading DispatchReserve.payment C

/-- `A` and `B` are the landed schemes in every scope that does not declare `#sliceDecode`. -/
def LandedOutside (A B : ElabScope → Scheme) : Prop :=
  ∀ sc, ¬ DeclaresSlice sc → A sc = DispatchReserve.leading sc ∧ B sc = DispatchReserve.payment sc

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {A B : ElabScope → Scheme} {sc : ElabScope}
  {e a : RawExpr}

/-- A component reads its scheme at the scope of the call only. -/
theorem rank_congr {A' B' : ElabScope → Scheme} (first : A sc = A' sc) (second : B sc = B' sc)
    (i : Call) : rank A B C i sc = rank A' B' C i sc := by
  have eq {S S' : ElabScope → Scheme} (h : S sc = S' sc) : value S i sc = value S' i sc := by
    cases i <;> simp only [value, h]
  unfold rank front StatementLexLift.pair
  rw [eq first, eq second]

/-! ## The request of `abi.decode` -/

/-- **The request is lower exactly where the two components in front do not rise**, as a pair:
`refined C` drops, in every contract and scope. -/
theorem request_iff (h : DecodeRequest C e a) :
    WellFoundedRelation.rel (rank A B C (.hoist a) sc) (rank A B C (.hoist e) sc) ↔
      Stays (front A B) (.hoist a) sc (front A B (.hoist e) sc) :=
  ⟨fun low => (rel_iff.mp low).stays, fun stays => rel_iff.mpr (.of_stays stays
    (RefinedPotential.transfer_hoist (DecodeCodings.request_potential h sc)))⟩

/-- **One component does not rise at the request** exactly where it charges `#abiDecode` no more than
`abi.decode`. -/
theorem request_value (light : Light (A sc)) (h : DecodeRequest C e a) :
    value A (.hoist a) sc ≤ value A (.hoist e) sc ↔
      (A sc).w.call abiDecodeName ≤ (A sc).w.call "abi.decode" := by
  obtain ⟨m, ha, he⟩ := DecodeCodings.request_charge h (A sc).w light.atom
  simp only [value, ha, he, Nat.add_le_add_iff_right]

/-- Where `abi.decode` is not declared it counts no less than `#abiDecode`: a declared `#sliceDecode`
frees both. -/
private theorem lead_decode (free : Undeclared sc "abi.decode") :
    LeadingCount.lead sc abiDecodeName ≤ LeadingCount.lead sc "abi.decode" := by
  have undeclared : CallCodings.coding sc "abi.decode" = true := by
    rw [CallCodings.coding, show sc.funs.all (·.1 != "abi.decode") = true from free]; decide
  rw [LeadingCount.lead, LeadingCount.lead, LeadingCount.counted, LeadingCount.counted, undeclared,
    show LeadingCount.shares abiDecodeName = LeadingCount.shares "abi.decode" by decide]
  cases CallCodings.coding sc abiDecodeName <;> simp

/-- **At the landed schemes neither component rises at the request**, in every scope that does not
declare `abi.decode`, whichever of `#abiDecode` and `#sliceDecode` it declares. -/
theorem landed_request (free : Undeclared sc "abi.decode") (h : DecodeRequest C e a) :
    Stays (front DispatchReserve.leading DispatchReserve.payment) (.hoist a) sc
      (front DispatchReserve.leading DispatchReserve.payment (.hoist e) sc) := by
  have named : abiDecodeName ≠ callValueName ∧ "abi.decode" ≠ callValueName := by decide
  refine NestedOrdinaryOutside.stays_pair_iff.mpr (.inr
    ⟨(request_value (A := DispatchReserve.leading) (DispatchReserve.scheme_light ..) h).mpr ?_,
      (request_value (A := DispatchReserve.payment) (DispatchReserve.scheme_light ..) h).mpr ?_⟩) <;>
    simp only [DispatchReserve.held, DispatchReserve.scheme_call, DispatchReserve.charge,
      if_neg named.1, if_neg named.2]
  · exact lead_decode free
  · decide

-- The request where the scope declares `#abiDecode` and not `abi.decode`.
example (b T : RawExpr) (single : (T matches .tuple _) = false) :
    WellFoundedRelation.rel
      (landed C (.hoist (.call abiDecodeName [b, T, .num 0, .num (decodeHeadWords C T)]))
        (LeadingCount.declares abiDecodeName))
      (landed C (.hoist (.call "abi.decode" [b, T])) (LeadingCount.declares abiDecodeName)) :=
  (request_iff (.internal b T single)).mpr (landed_request (by decide) (.internal b T single))

variable [FreshNames]

/-! ## The generated statements -/

/-- **The comparisons at the statements of the internal decoder** other than those for a byte string, in
the scopes in `P` that do not declare `#abiDecode`. Each compares one statement with the call that generates
it, in the scope of that call. -/
structure Blocks (P : ElabScope → Prop) (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → (Nat × Nat) × Nat) : Prop where
  /-- The declaration that copies the hoisted argument `b'` into memory. -/
  copy : ∀ sc (b b' T : RawExpr) (i n : Nat) (x : String), P sc → Undeclared sc abiDecodeName →
    AbiDecodeOrdinary b → R b b' →
    WellFoundedRelation.rel (p (.stmt (.declMemory (.named "bytes") x (some b'))) sc)
      (p (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc)
  /-- A statement of the block for a type that is not a byte string. -/
  block : ∀ sc (b T : RawExpr) (i n : Nat) (d : ByteSrc) (reader : ElabScope) (ss : List RawStmt),
    P sc → Undeclared sc abiDecodeName → DecodeInput b d →
    (∀ ty, T = .name ty → dynBytesTy ty = false) →
    AbiDecodeStmts C reader T d i (headCheck d n) ss → ∀ s ∈ ss,
    WellFoundedRelation.rel (p (.stmt s) sc)
      (p (.hoist (.call abiDecodeName [b, T, .num i, .num n])) sc)

/-- The same comparisons with those at the statements of the block for a byte string. -/
structure Statements (P : ElabScope → Prop) (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → (Nat × Nat) × Nat) : Prop extends Blocks P C R p where
  /-- A statement of the block for a byte string. -/
  bytes : ∀ sc (b : RawExpr) (ty : String) (i n : Nat) (d : ByteSrc) (o L x j : String),
    P sc → Undeclared sc abiDecodeName → DecodeInput b d → dynBytesTy ty = true →
    ∀ s ∈ bytesBlock ty d (32 * i) n o L x j,
    WellFoundedRelation.rel (p (.stmt s) sc)
      (p (.hoist (.call abiDecodeName [b, .name ty, .num i, .num n])) sc)

/-- Every statement of `DecodeGenerated` is one of the three. -/
theorem Statements.below {P : ElabScope → Prop} {p : Call → ElabScope → (Nat × Nat) × Nat}
    (S : Statements P C R p) (at_sc : P sc) (free : Undeclared sc abiDecodeName) {s : RawStmt}
    (g : DecodeGenerated C R e s) : WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc) := by
  cases g with
  | copy T i n x ordinary h => exact S.copy _ _ _ T i n x at_sc free ordinary h
  | block input other h hs => exact S.block _ _ _ _ _ _ _ _ at_sc free input other h _ hs
  | bytes o L x j input dyn hs => exact S.bytes _ _ _ _ _ _ o L x j at_sc free input dyn _ hs

/-! ### At the landed schemes -/

/-- The charge of a call in `DispatchReserve.leading`. -/
noncomputable abbrev reserved (sc : ElabScope) : String → Nat :=
  DispatchReserve.charge (· = callValueName) 1 (LeadingCount.lead sc)

omit [FreshNames] in
/-- It is zero on `Silent` names, so `SliceCodings.outputsWithin_count` gives the premise `keep` of
`landed_blocks` at every measured knot. -/
theorem reserved_silent (sc : ElabScope) (f : String) (h : OutputCodings.Silent f) :
    reserved sc f = 0 := by
  rw [reserved, DispatchReserve.charge, if_neg, LeadingCount.lead_silent sc f h]
  rintro rfl; exact OutputsPaymentCharges.marker_not_silent (by decide) (by decide) h

omit [FreshNames] in
/-- A conversion of the decoder is cheaper than `#abiDecode`, where `sc` declares neither `#abiDecode`
nor `#sliceDecode` and no enum of `C` has a charged name. -/
private theorem converts_lt (enums : ∀ f ∈ callValueName :: CallCodings.coders, lookupBy f C.enums = none)
    (slice : ¬ DeclaresSlice sc) (free : Undeclared sc abiDecodeName) (f : String)
    (h : SliceDecodeCosts.Converts C f) : reserved sc f < reserved sc abiDecodeName := by
  have partner : CallCodings.coding sc "#sliceDecode" = true := by
    rw [CallCodings.coding, show sc.funs.all (·.1 != "#sliceDecode") = true from
      List.all_eq_true.mpr fun x hx => bne_iff_ne.mpr fun eq =>
        slice (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr eq⟩)]
    decide
  have one : reserved sc abiDecodeName = 1 :=
    (if_neg (by decide)).trans (LeadingCount.lead_one (by decide) free (by
      rw [show LeadingCount.shares abiDecodeName = ["#sliceDecode"] by decide]
      simp only [List.all_cons, partner, List.all_nil, Bool.and_self]))
  have zero : reserved sc f = 0 := by
    rcases h with rfl | h | h | h
    · exact reserved_silent sc _ (.inl (by unfold castTy?; split <;> rfl))
    · obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
      exact reserved_silent sc _ (.inl (by unfold castTy?; rw [h]; rfl))
    · exact reserved_silent sc _ (.inr (.inr h))
    · have out : f ∉ callValueName :: CallCodings.coders := fun hf => by rw [enums f hf] at h; cases h
      simp only [List.mem_cons, not_or] at out
      exact (if_neg out.1).trans (LeadingCount.lead_other out.2)
  rw [one, zero]; exact Nat.zero_lt_one

/-- The leading component drops at a generated statement, so the loops of a block are paid for. The
contract `C'` that the statement is generated in need not be the `C` of the rank. -/
private theorem landed_drop {C' : Contract} {args : List RawExpr} {s : RawStmt}
    (enums : ∀ f ∈ callValueName :: CallCodings.coders, lookupBy f C'.enums = none)
    (keep : ∀ e a, R e a →
      OutputCodings.count (reserved sc) a ≤ OutputCodings.count (reserved sc) e)
    (slice : ¬ DeclaresSlice sc) (free : Undeclared sc abiDecodeName)
    (g : DecodeGenerated C' R (.call abiDecodeName args) s) :
    WellFoundedRelation.rel (landed C (.stmt s) sc)
      (landed C (.hoist (.call abiDecodeName args)) sc) := by
  refine rel_iff.mpr (.first (rel_iff.mpr (.first ?_)))
  have low := DecodeCodings.generated_lt (converts_lt enums slice free) keep g
  have := LeadingCount.peak_le_stmtCount (reserved sc) s
  change max (LoopCodings.peak (OutputCodings.count (reserved sc)) s)
    (LoopCodings.most _ (s.flatMapDeep DispatchReserve.roots)) + 0 * _ <
      OutputCodings.count (reserved sc) (.call abiDecodeName args)
  rw [DecoderReservedComparisons.generated_roots g, LoopCodings.most]
  omega

/-- **The statements for a byte string are lower at the landed schemes**, in every contract and every
scope that declares neither `#abiDecode` nor `#sliceDecode`. -/
theorem landed_bytes {b : RawExpr} {ty : String} {i n : Nat} {d : ByteSrc} (o L x j : String)
    (slice : ¬ DeclaresSlice sc) (free : Undeclared sc abiDecodeName) (input : DecodeInput b d)
    (dyn : dynBytesTy ty = true) : ∀ s ∈ bytesBlock ty d (32 * i) n o L x j,
    WellFoundedRelation.rel (landed C (.stmt s) sc)
      (landed C (.hoist (.call abiDecodeName [b, .name ty, .num i, .num n])) sc) :=
  fun _ hs => landed_drop (C' := default) (R := fun _ _ => False) (fun _ _ => rfl)
    (fun _ _ h => h.elim) slice free (.bytes o L x j input dyn hs)

/-- **The hypothesis `outside` of the two results below, under conditions on `C` and `R`**: no enum of
`C` is named `#callValue` or like a name of `CallCodings.coders`, and `R` does not raise the reserved
count. The copy does not use the first. -/
theorem landed_blocks
    (enums : ∀ f ∈ callValueName :: CallCodings.coders, lookupBy f C.enums = none)
    (keep : ∀ sc e a, R e a →
      OutputCodings.count (reserved sc) a ≤ OutputCodings.count (reserved sc) e) :
    Blocks (¬ DeclaresSlice ·) C R (landed C) where
  copy _ _ _ T i n x slice free ordinary h := landed_drop (C' := default) (fun _ _ => rfl)
    (keep _) slice free (.copy T i n x ordinary h)
  block _ _ _ _ _ _ _ _ slice free input other h _ hs :=
    landed_drop enums (keep _) slice free (.block input other h hs)

/-- With `landed_bytes`, `Blocks` gives every comparison at the landed schemes. -/
theorem Blocks.statements (S : Blocks (¬ DeclaresSlice ·) C R (landed C)) :
    Statements (¬ DeclaresSlice ·) C R (landed C) :=
  { S with bytes := fun _ _ _ _ _ _ o L x j slice free input dyn =>
      landed_bytes o L x j slice free input dyn }

/-- **`DecodeBounds` at `rank A B C`**, from the comparisons that are left: the scopes that declare
`#sliceDecode` are compared at `A` and `B`, the others at the landed schemes. -/
theorem decode_bounds (same : LandedOutside A B)
    (outside : Blocks (¬ DeclaresSlice ·) C R (landed C))
    (sliceRequest : ∀ sc e a, DeclaresSlice sc → Undeclared sc "abi.decode" → DecodeRequest C e a →
      Stays (front A B) (.hoist a) sc (front A B (.hoist e) sc))
    (sliceStatements : Statements DeclaresSlice C R (rank A B C)) :
    DecodeBounds C R (rank A B C) where
  request sc e a free h := by
    by_cases slice : DeclaresSlice sc
    · exact (request_iff h).mpr (sliceRequest sc e a slice free h)
    · obtain ⟨first, second⟩ := same sc slice
      rw [rank_congr first second, rank_congr first second]
      exact (request_iff h).mpr (landed_request free h)
  statement sc e s free g := by
    by_cases slice : DeclaresSlice sc
    · exact sliceStatements.below slice free g
    · obtain ⟨first, second⟩ := same sc slice
      rw [rank_congr first second, rank_congr first second]
      exact outside.statements.below slice free g

/-! ## The field -/

/-- **`RankCompose.OpenRoutes.decode` at the reserved rank**, for every call, scope, state and memo
that the field admits. The module header says which step is to supply each hypothesis. `A` and `B` are
free where `#sliceDecode` is declared, and there the comparisons are asked at them, not at the landed
schemes. -/
theorem decode_field (same : LandedOutside A B) (member : MemberScoped C R (rank A B C))
    (outside : Blocks (¬ DeclaresSlice ·) C R (landed C))
    (sliceRequest : ∀ sc e a, DeclaresSlice sc → Undeclared sc "abi.decode" → DecodeRequest C e a →
      Stays (front A B) (.hoist a) sc (front A B (.hoist e) sc))
    (sliceStatements : Statements DeclaresSlice C R (rank A B C))
    {k : DecodeKnot C} (out : OutputsWithin R k) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C (rank A B C) (.call f args) sc site.entry site.scope :=
  DecodeScopedRoute.decode_route NestedBuiltinLift.nested_trans member
    (decode_bounds same outside sliceRequest sliceStatements) out

-- The conclusion is the field `decode`, word for word.
example (same : LandedOutside A B) (member : MemberScoped C R (rank A B C))
    (outside : Blocks (¬ DeclaresSlice ·) C R (landed C))
    (sliceRequest : ∀ sc e a, DeclaresSlice sc → Undeclared sc "abi.decode" → DecodeRequest C e a →
      Stays (front A B) (.hoist a) sc (front A B (.hoist e) sc))
    (sliceStatements : Statements DeclaresSlice C R (rank A B C))
    {k : DecodeKnot C} (out : OutputsWithin R k) (routes : RankCompose.OpenRoutes C (rank A B C) k) :
    RankCompose.OpenRoutes C (rank A B C) k :=
  { routes with decode := decode_field same member outside sliceRequest sliceStatements out }

/-! ## The landed schemes -/

section Restrict
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {P : ElabScope → Prop}

open Classical in
/-- `p` in the scopes in `P`; the others come above them, in the order of the expression height. -/
private noncomputable def restrict (P : ElabScope → Prop) (p : Call → ElabScope → α) (i : Call)
    (sc : ElabScope) : (Nat × Nat) × α :=
  (if P sc then (0, 0) else (1, match i with | .hoist e => ElabCallHeight.height e | _ => 0), p i sc)

omit [FreshNames] in
private theorem restrict_iff {i j : Call} {sc' : ElabScope} (h : P sc) :
    WellFoundedRelation.rel (restrict P p i sc') (restrict P p j sc) ↔
      P sc' ∧ WellFoundedRelation.rel (p i sc') (p j sc) := by
  by_cases h' : P sc' <;> simp [restrict, h, h', WellFoundedRelation.rel, Prod.lex_def, InvImage]
  · exact fun low => (Nat.lt_irrefl 0 low).elim
  · exact Nat.not_lt_zero 1

omit [FreshNames] in
private theorem restrict_above {i j : Call} (h : ¬ P sc)
    (low : (match i with | .hoist e => ElabCallHeight.height e | _ => 0) <
      match j with | .hoist e => ElabCallHeight.height e | _ => 0) :
    WellFoundedRelation.rel (restrict P p i sc) (restrict P p j sc) := by
  simp only [restrict, if_neg h]
  exact .left _ _ (.right _ low)

/-- **`DecodeScopedRoute.decode_route` for the scopes in `P`**: the inequalities of the
decoder are asked there only. -/
theorem decode_route_on (trans : Transitive α) (member : MemberScoped C R p)
    (request : ∀ sc e a, P sc → Undeclared sc "abi.decode" → DecodeRequest C e a →
      WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc))
    (statement : ∀ sc e s, P sc → Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc))
    {k : DecodeKnot C} (out : OutputsWithin R k) :
    ∀ f args sc st memo, P sc → sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C p (.call f args) sc site.entry site.scope := by
  intro f args sc st memo at_sc free decoder site reached
  obtain ⟨structural, decode⟩ := height_bounds C R
  have high := MemberScoped.of_bounds structural
  have low := DecodeScopedRoute.decode_route (p := restrict P p)
    (RankPotential.LexLift.lex_trans RankPotential.LexLift.pair_trans trans)
    { request := fun sc e a h => by
        by_cases at_sc : P sc
        · exact (restrict_iff at_sc).mpr ⟨at_sc, member.request sc e a h⟩
        · exact restrict_above at_sc (high.request sc e a h)
      statement := fun sc e s h => by
        by_cases at_sc : P sc
        · exact (restrict_iff at_sc).mpr ⟨at_sc, member.statement sc e s h⟩
        · exact restrict_above at_sc (high.statement sc e s h) }
    { request := fun sc e a free h => by
        by_cases at_sc : P sc
        · exact (restrict_iff at_sc).mpr ⟨at_sc, request sc e a at_sc free h⟩
        · exact restrict_above at_sc (decode.request sc e a h)
      statement := fun sc e s free h => by
        by_cases at_sc : P sc
        · exact (restrict_iff at_sc).mpr ⟨at_sc, statement sc e s at_sc free h⟩
        · exact restrict_above at_sc (decode.statement sc e s h) }
    out f args sc st memo free decoder site reached
  exact Prod.lex_def.mpr ((Prod.lex_def.mp low).imp_right
    fun ⟨tie, low⟩ => ⟨tie, ((restrict_iff at_sc).mp low).2⟩)

end Restrict

/-- **At the landed schemes, for the calls in scopes that do not declare `#sliceDecode`**, with the
guards of the field. Nothing is asked of the decoder in the other scopes. -/
theorem decode_field_landed (member : MemberScoped C R (landed C))
    (outside : Blocks (¬ DeclaresSlice ·) C R (landed C))
    {k : DecodeKnot C} (out : OutputsWithin R k) :
    ∀ f args sc st memo, ¬ DeclaresSlice sc → sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C (landed C) (.call f args) sc site.entry site.scope :=
  decode_route_on NestedBuiltinLift.nested_trans member
    (fun _ _ _ _ free h => (request_iff h).mpr (landed_request free h))
    (fun _ _ _ at_sc free g => outside.statements.below at_sc free g) out

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinDecodeClosed.landed_blocks' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_blocks
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinDecodeClosed.decode_field' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinDecodeClosed.decode_field_landed' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_field_landed

end Solidity.ElabKnotLaws.RankClosed.BuiltinDecodeClosed
