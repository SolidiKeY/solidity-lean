import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeScopedRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputRelation
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Syntax.Elab.Surface.PlainRun

/-!
# The decoder comparison where a scope declares `#sliceDecode`

`DecodeLexLift.DecodeBounds` covers every raw scope that does not declare `#abiDecode`, so also one that
declares `#sliceDecode`.

**At the landed charges it fails** (`landed_fails`). `LeadingCount.lead` frees all three decoders where
`#sliceDecode` is declared, so the loop that copies a decoded byte string ties in the leading count and
rises in the payment. The route has no guard that excludes it: `landed_reached` finds a reached site that
is not lower whenever `#abiDecode(b, bytes, i, n)` decodes in such a scope and `b` costs nothing. Three
evaluated runs of `hoist` below are examples of that premise.

**The second leading charge.** `leadV2` is `settled (codingIn sc)`, which `LeadingCount.landed_fail`
already evaluates at a declared `#sliceDecode`. It is the landed charge in every scope that does not
declare `#sliceDecode` (`leadV2_outside`, `rankV2_outside`), and at all other names in every scope
(`leadV2_other`). The payment is the landed one. At it:

* `decodeBounds` proves `DecodeBounds` in every raw scope, from free enums, outputs that do not raise the
  count and a last component that drops at the request; `nested_drops` covers loop bodies.
* `slice_charges`, `reservedV2_silent`, `outputs`: the conditions of the slice and output files.
* `uncounted_iff`: `CallCodings.Uncounted` fails where `#sliceDecode` is declared and `abi.decode` is not,
  or where a generated name is charged (`generated_counted`). `CallCodings.noRise`, `.pairFalls_outside`
  and `.bounds_callValue`, `LeadingCount.call_noRise` and `.callValue_noRise`, and
  `OutsideOrdinary.LeadingBounds.ofUncounted` take it; `LeadingCount.Component.names` is it.
* `pays`: at `rankV2` the reserve replaces it for `#callValue` only; for other names the bounds of
  `OutsideOrdinary` fail in those scopes (`dispatch_fails`). At `raisedV2` every name pays, and
  `decodeBounds` holds. The other steps at a raised form are those that `DispatchReserve` lists as missing.

`slice_charged`: where neither `abi.decode` nor `#abiDecode` is declared, `DecodeBounds` and
`SliceCodings.Charges` force a leading charge on `#sliceDecode`, declared or not, unless the payment of
`#abiDecode` covers the loops of each generated statement at a type that costs nothing.

Nothing here proves `Solidity.Goals.elabKernelTotal`, or the member bounds that `decode_route` also
takes; nor does it move another route to these ranks.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode ElabAgree.HoistBuiltinDecreases.CallEntry
open CallCodings (coders coding Uncounted) open PassCodings (codingIn) open SliceCodings (settled)
open DecodeCodings (EnumsFree generated_named generated_lt request_charge)
open DecodeLexLift (DecodeBounds Undeclared) open OutputCodings (Silent count)
open DispatchReserve (Scheme charge held scheme value roots Pays)
open ElabLoopMeasure (stmtCount) open LoopCodings (most) open LoopPayment (hoistWeights)
open SliceDecodeCosts (Converts) open SlicePayment (sliced) open StatementLexLift (rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {q : Call → ElabScope → Nat}

/-- `sc` declares a function named `#sliceDecode`. -/
abbrev DeclaresSlice (sc : ElabScope) : Prop := sc.funs.any (·.1 == "#sliceDecode") = true

/-- The nested rank at the two landed charges of `DispatchReserve`, before a last component `q`. -/
noncomputable abbrev landed (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value DispatchReserve.leading) (value DispatchReserve.payment)) q

private theorem lead_free (h : DeclaresSlice sc) : LeadingCount.lead sc abiDecodeName = 0 := by
  have free : coding sc "#sliceDecode" = false := by
    rw [coding, show sc.funs.all (·.1 != "#sliceDecode") = false by simpa using h, Bool.and_false]
  rw [LeadingCount.lead_zero_iff, LeadingCount.counted,
    show LeadingCount.shares abiDecodeName = ["#sliceDecode"] from rfl, List.all_cons, free,
    Bool.false_and, Bool.and_false]

/-- A call that costs nothing in the first component and less than `s` in the second is not above `s`. -/
private theorem not_below {l p : Call → ElabScope → Nat} {i j : Call}
    (zero : l j sc = 0) (rise : p j sc < p i sc) :
    ¬ WellFoundedRelation.rel (StatementLexLift.pair (StatementLexLift.pair l p) q i sc)
      (StatementLexLift.pair (StatementLexLift.pair l p) q j sc) := fun low => by
  rcases rel_iff.mp low with h | ⟨h, _⟩
  · rcases rel_iff.mp h with h | ⟨_, h⟩
    · exact absurd (zero ▸ (h : l i sc < l j sc)) (Nat.not_lt_zero _)
    · exact Nat.lt_asymm rise h
  · exact Nat.ne_of_gt rise (congrArg Prod.snd h)

/-- The loop that copies the bytes of a decoded byte string, the last statement of `bytesBlock`. -/
def bytesLoop (d : ByteSrc) (o L x j : String) : RawStmt :=
  .whileLoop {} (.binop .lt (.name j) (.name L))
    [.assign (.index (.name x) (.name j)) (abiByte d (.binop .add ((RawExpr.name o).addN 32) (.name j))),
     .assign (.name j) (.binop .add (.name j) (.num 1))]

theorem bytesLoop_mem (T : String) (d : ByteSrc) (h n : Nat) (o L x j : String) :
    bytesLoop d o L x j ∈ bytesBlock T d h n o L x j :=
  List.mem_append_right _ (.tail _ (.tail _ (.head _)))

/-- **The loop is not below its call at the landed charges**, whatever `q` is, where `sc` declares
`#sliceDecode` and `b` costs nothing: the leading counts tie at zero and the payment rises. -/
theorem landed_rises (declared : DeclaresSlice sc) {b : RawExpr}
    (count : value DispatchReserve.leading (.hoist b) sc = 0)
    (paid : value DispatchReserve.payment (.hoist b) sc = 0)
    (d : ByteSrc) (o L x j : String) (T : String) (i n : Nat) :
    ¬ WellFoundedRelation.rel (landed q (.stmt (bytesLoop d o L x j)) sc)
      (landed q (.hoist (.call abiDecodeName [b, .name T, .num i, .num n])) sc) := by
  have named : abiDecodeName ≠ callValueName := by decide
  refine not_below ?_ ?_
  · change charge (· = callValueName) 1 (LeadingCount.lead sc) abiDecodeName +
      max (value DispatchReserve.leading (.hoist b) sc) 0 = 0
    rw [count, charge, if_neg named, lead_free declared]; rfl
  · change charge (· = callValueName) 3 (sliced hoistWeights.call) abiDecodeName +
      max (value DispatchReserve.payment (.hoist b) sc) 0 < _
    rw [paid, charge, if_neg named, show sliced hoistWeights.call abiDecodeName = 0 by decide]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_left 1 _)

/-- **`DecodeBounds` fails at the landed charges**, in every contract and for every `R` and `q`. -/
theorem landed_fails [FreshNames] : ¬ DecodeBounds C R (landed q) := fun D =>
  landed_rises (sc := LeadingCount.declares "#sliceDecode") (by decide) (b := .name "b") rfl rfl
    "b" "o" "L" "x" "j" "bytes" 0 1
    (D.statement _ _ _ (by decide) (.bytes "o" "L" "x" "j" (.memory "b" nofun) (by decide)
      (bytesLoop_mem ..)))

/-- `x` never succeeds in `sc`. -/
private def Fails {α : Type} (sc : ElabScope) (x : ElabM α) : Prop := ∀ a, ¬ ElabAgree.Out sc x a

private theorem fails_bind {α β : Type} {x : ElabM α} {f : α → ElabM β}
    (h : ∀ a, Fails sc (f a)) : Fails sc (x >>= f) := fun b out =>
  have ⟨a, _, last⟩ := out.bind; h a b last

private theorem fails_first {α β : Type} {x : ElabM α} {f : α → ElabM β}
    (h : Fails sc x) : Fails sc (x >>= f) := fun _ out => have ⟨a, first, _⟩ := out.bind; h a first

private theorem fails_stmts {S : RawStmt → ElabM (SProg C)} {ss : List RawStmt} {s : RawStmt}
    (hs : s ∈ ss) (h : Fails sc (S s)) : Fails sc (elabStmtsPWith C S ss) := by
  induction ss with
  | nil => cases hs
  | cons t ts ih =>
    unfold elabStmtsPWith
    rcases List.mem_cons.mp hs with rfl | hs
    · exact fails_first h
    · exact fails_bind fun _ => fails_first (ih hs)

/-- **Production reaches a site that is not below its call**: whenever `#abiDecode(b, bytes, i, n)`
decodes in a scope that declares `#sliceDecode`, at any knot, state and memo, for a `b` that costs
nothing. Where `sc` does not declare `#abiDecode` either, `DecodeScopedRoute.decode_route` concludes the
opposite for this call, so at the landed charges its premises cannot all hold there. -/
theorem landed_reached [FreshNames] (declared : DeclaresSlice sc) {b : RawExpr}
    (count : value DispatchReserve.leading (.hoist b) sc = 0)
    (paid : value DispatchReserve.payment (.hoist b) sc = 0) {k : DecodeKnot C} {i n : Nat}
    {st : ECtx × Nat} {memo : CallMemo} {out}
    (run : hoistDecode C k abiDecodeName [b, .name "bytes", .num i, .num n] sc st memo = .ok out) :
    ∃ site, DecodeReached k
        (fun K => hoistDecode C K abiDecodeName [b, .name "bytes", .num i, .num n]) sc st memo site ∧
      ¬ LowerV2 C (landed q) (.call abiDecodeName [b, .name "bytes", .num i, .num n]) sc
        site.entry site.scope := by
  classical
  refine Classical.byContradiction fun none => ?_
  have low := fun site reached => Classical.byContradiction fun h => none ⟨site, reached, h⟩
  rw [hoistDecode_cut_run C (ElabV3.weightedRank C (landed q)) _ k _ _ sc st memo low] at run
  refine absurd ⟨_, _, _, _, run⟩ ((?_ : Fails sc _) out.1.1)
  have name : (abiDecodeName == "abi.decode") = false := by decide
  have dyn : dynBytesTy "bytes" = true := by decide
  unfold hoistDecode abiDecodeWith
  simp only [name, dyn, Bool.false_eq_true, if_false, if_true]
  refine fails_bind fun _ => fails_bind fun (P, Q, d) => fails_first ?_
  change Fails sc (abiDecodeBytesWith C _ "bytes" d (32 * i) n)
  unfold abiDecodeBytesWith
  refine fails_bind fun o => fails_bind fun L => fails_bind fun x => fails_bind fun j => fails_first ?_
  refine fails_stmts (bytesLoop_mem "bytes" d (32 * i) n (toString o) (toString L) (toString x)
    (toString j)) fun _ ⟨_, _, _, _, run⟩ => ?_
  have high : ¬ WellFoundedRelation.rel
      (ElabV3.weightedRank C (landed q) (.stmt (bytesLoop d (toString o) (toString L) (toString x)
        (toString j))) sc)
      (ElabV3.weightedRank C (landed q) (.hoist (.call abiDecodeName [b, .name "bytes", .num i,
        .num n])) sc) := fun low => by
    cases low with
    | left _ _ h =>
      exact WellFoundedRelation.wf.induction
        (C := fun a : Nat × Nat × Nat => ¬ WellFoundedRelation.rel a a) _ (fun a ih h => ih a h h) h
    | right _ h => exact landed_rises declared count paid d _ _ _ _ "bytes" i n h
  simp only [ElabV2.cut, if_neg high] at run
  cases run

/-! ## The leading charge that keeps the decoders together -/

/-- **The second leading charge**: `#abiDecode` costs one where `sc` does not declare it, and
`abi.decode` and `#sliceDecode` cost one where `sc` does not declare `abi.decode`. A declaration of
`#sliceDecode` frees nothing: production opens that call before it reads the scope. -/
abbrev leadV2 (sc : ElabScope) : String → Nat := settled (codingIn sc)

theorem leadV2_le_one (sc : ElabScope) (f : String) : leadV2 sc f ≤ 1 := by
  unfold leadV2 settled codingIn; split <;> exact Bool.toNat_le _

/-- **It differs from `LeadingCount.lead` at the three decoders only**, in every scope. -/
theorem leadV2_other {f : String} (h : f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"]) :
    leadV2 sc f = LeadingCount.lead sc f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [leadV2, settled, if_neg h.2.2, LeadingCount.lead, LeadingCount.counted, LeadingCount.shares,
    if_neg h.2.2, if_neg (not_or.mpr ⟨h.1, h.2.1⟩), List.all_nil, Bool.and_true, codingIn]

/-- **It is `LeadingCount.lead` in every scope that does not declare `#sliceDecode`.** -/
theorem leadV2_outside (h : ¬ DeclaresSlice sc) : leadV2 sc = LeadingCount.lead sc := by
  have slice : coding sc "#sliceDecode" = true := by
    rw [coding, show sc.funs.all (·.1 != "#sliceDecode") = true by
      simpa only [List.all_eq_not_any_not, bne, Bool.not_not, Bool.not_eq_true'] using Bool.eq_false_iff.mpr h]; decide
  funext f
  by_cases hf : f ∈ ["abi.decode", abiDecodeName, "#sliceDecode"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      simp [leadV2, settled, codingIn, LeadingCount.lead, LeadingCount.counted, LeadingCount.shares,
        slice, abiDecodeName]
  · exact leadV2_other hf

private theorem coded_one {f : String} (hf : f ∈ coders) (free : Undeclared sc f) :
    codingIn sc f = 1 := by
  rw [codingIn, coding, List.contains_iff_mem.mpr hf, show sc.funs.all (·.1 != f) = true from free]; rfl

/-- `DispatchReserve.leading` at the second charge, with the same reserve of one at `#callValue`. -/
noncomputable abbrev leadingV2 : ElabScope → Scheme := held 1 leadV2 .leading

/-- The charge of a call in `leadingV2`. -/
noncomputable abbrev reservedV2 (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (leadV2 sc)

/-- **The common reserved rank with the second leading charge**, before a last component `q`. -/
noncomputable abbrev rankV2 (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value leadingV2) (value DispatchReserve.payment)) q

/-- **The raised rank with the second leading charge**: the calls cost what they cost in `rankV2`, and
every head costs at least the reserve. -/
noncomputable abbrev raisedV2 (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair
    (value (DispatchReserve.raised (· = callValueName) 1 leadV2 .leading))
    (value (DispatchReserve.raised (· = callValueName) 3 (fun _ => sliced hoistWeights.call) .payment))) q

/-- **Outside scopes that declare `#sliceDecode` both ranks are equal** at every call, so a landed
comparison there is one at `rankV2` by rewriting. -/
theorem rankV2_outside (h : ¬ DeclaresSlice sc) (i : Call) : rankV2 q i sc = landed q i sc := by
  have : leadingV2 sc = DispatchReserve.leading sc := by simp only [held, leadV2_outside h]
  have same : value leadingV2 i sc = value DispatchReserve.leading i sc := by
    cases i <;> simp only [value, this]
  exact congrArg (fun n => ((n, value DispatchReserve.payment i sc), q i sc)) same

/-! ## The repaired comparison -/

/-- The decoder writes no call statement. -/
private theorem decoded_roots {V : RawExpr → Prop} {s : RawStmt} (h : Decoded V s) :
    s.flatMapDeep roots = [] := by
  rw [RawStmt.flatMapDeep_eq]
  induction h with
  | loop _ _ ih =>
    simp only [roots, RawStmt.blocks, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.flatMap_eq_nil_iff]
    intro t ht
    rw [RawStmt.flatMapDeep_eq]; exact ih t ht
  | _ => rfl

private theorem generated_roots [FreshNames] {e : RawExpr} {s : RawStmt} (g : DecodeGenerated C R e s) :
    s.flatMapDeep roots = [] := by
  obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases g <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | h⟩ := generated_named g
  · rw [RawStmt.flatMapDeep_eq]; rfl
  · exact decoded_roots h

/-- **From the hoist of `#abiDecode` every generated statement drops in the leading component**, at
any charges `c` of calls and `h` of heads: a copy, a statement of a block and one of the block for a
byte string. The loops in it are paid for by this drop, however deep they nest. -/
theorem generated_drops [FreshNames] {S : ElabScope → Scheme} {c h : String → Nat}
    (at_sc : S sc = scheme c h .leading) (names : ∀ f, Converts C f → c f < c abiDecodeName)
    (keep : ∀ e a, R e a → count c a ≤ count c e) {e : RawExpr} {s : RawStmt}
    (g : DecodeGenerated C R e s) : value S (.stmt s) sc < value S (.hoist e) sc := by
  simp only [value, at_sc, Scheme.weight, generated_roots g, most]
  have := LeadingCount.peak_le_stmtCount c s
  have := generated_lt names keep g
  simp only [scheme, count] at *
  omega

/-- **The bound passes to every statement nested in a generated one**, a loop body included. -/
theorem nested_le {S : ElabScope → Scheme} {s t : RawStmt} (h : t ∈ s.flatMapDeep fun s => [s]) :
    value S (.stmt t) sc ≤ value S (.stmt s) sc := by
  rw [RawStmt.flatMapDeep_eq] at h
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨b, hb, r, hr, h⟩
  · exact Nat.le_refl _
  · exact Nat.le_trans (nested_le h) (DispatchReserve.nested_le hb hr rfl)
termination_by sizeOf s
decreasing_by exact SurfacePlainRun.sizeOf_blocks hb hr

private theorem leadV2_uncoded {f : String} (h : f ∉ coders) : leadV2 sc f = 0 :=
  (leadV2_other fun hf => h <| (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"],
    g ∈ coders) f hf).trans (LeadingCount.lead_other h)

/-- **Silence**: the reserved charge is zero on `OutputCodings.Silent` names, in every scope. -/
theorem reservedV2_silent (sc : ElabScope) (f : String) (h : Silent f) : reservedV2 sc f = 0 := by
  rw [reservedV2, charge, if_neg, leadV2_uncoded]
  · rcases h with h | rfl | h
    · exact PassCodings.coding_unwritten (.primitive (.inr (.inl h)))
    · decide
    · exact PassCodings.coding_unwritten (.primitive (.inl h))
  · rintro rfl; exact OutputsPaymentCharges.marker_not_silent (by decide) (by decide) h

/-- **So hoisting raises the reserved count in no scope**, at every measured knot: the premise `keep`
of `decodeBounds`. -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e a => (∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e) ∧
      RankPotential.Within C e a) (knotWith μ C) :=
  SliceCodings.outputsWithin_count μ C reservedV2_silent

/-- **`SliceCodings.Charges`** holds at the reserved charge in every scope. -/
theorem slice_charges (sc : ElabScope) : SliceCodings.Charges (reservedV2 sc) := by
  have same (f) (h : f ≠ callValueName) : reservedV2 sc f = leadV2 sc f := if_neg h
  constructor
  · rw [same _ (by decide), same _ (by decide), leadV2_uncoded (by decide)]; exact Nat.zero_le _
  · rw [same _ (by decide), same _ (by decide), same _ (by decide),
      leadV2_uncoded (f := sliceViewName) (by decide)]; exact Nat.le_refl _

/-- The enums of `C` are free at the reserved charge if none is named `#callValue` or like an encoder
or a decoder. -/
theorem enums_free (h : ∀ f ∈ callValueName :: coders, lookupBy f C.enums = none) (sc : ElabScope) :
    EnumsFree C (reservedV2 sc) := fun E enum => by
  have out : E ∉ callValueName :: coders := fun hE => by rw [h E hE] at enum; cases enum
  simp only [List.mem_cons, not_or] at out
  have uncoded : codingIn sc E = 0 := by
    rw [codingIn, coding, Bool.eq_false_iff.mpr fun hc => out.2 (List.contains_iff_mem.mp hc)]; rfl
  rw [reservedV2, charge, if_neg out.1, leadV2, settled, if_neg, uncoded]
  rintro rfl; exact out.2 (by decide)

private theorem converts_lt (enums : EnumsFree C (reservedV2 sc)) (free : Undeclared sc abiDecodeName)
    (f : String) (h : Converts C f) : reservedV2 sc f < reservedV2 sc abiDecodeName := by
  have one : reservedV2 sc abiDecodeName = 1 := (if_neg (by decide)).trans (coded_one (by decide) free)
  have zero : reservedV2 sc f = 0 := by
    rcases h with rfl | h | h | h
    · exact reservedV2_silent sc _ (.inl (by unfold castTy?; split <;> rfl))
    · obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
      exact reservedV2_silent sc _ (.inl (by unfold castTy?; rw [h]; rfl))
    · exact reservedV2_silent sc _ (.inr (.inr h))
    · exact enums f h
  rw [one, zero]; exact Nat.zero_lt_one

/-- **From `abi.decode` to `#abiDecode` neither component rises**, where `sc` does not declare
`abi.decode`. -/
theorem request_noRise [FreshNames] (free : Undeclared sc "abi.decode") {e a : RawExpr}
    (h : DecodeRequest C e a) :
    value leadingV2 (.hoist a) sc ≤ value leadingV2 (.hoist e) sc ∧
      value DispatchReserve.payment (.hoist a) sc ≤ value DispatchReserve.payment (.hoist e) sc := by
  have named : abiDecodeName ≠ callValueName ∧ "abi.decode" ≠ callValueName := by decide
  constructor
  · obtain ⟨m, ha, he⟩ := request_charge h (leadingV2 sc).w rfl
    have one : reservedV2 sc "abi.decode" = 1 := (if_neg named.2).trans (coded_one (by decide) free)
    have low : reservedV2 sc abiDecodeName ≤ 1 := by
      rw [reservedV2, charge, if_neg named.1]; exact leadV2_le_one ..
    simp only [value, ha, he]
    exact Nat.add_le_add_right (Nat.le_trans low (Nat.le_of_eq one.symm)) m
  · obtain ⟨m, ha, he⟩ := request_charge h (DispatchReserve.payment sc).w rfl
    simp only [value, ha, he]
    refine Nat.add_le_add_right (Nat.le_of_eq ?_) m
    change charge (· = callValueName) 3 (sliced hoistWeights.call) abiDecodeName =
      charge (· = callValueName) 3 (sliced hoistWeights.call) "abi.decode"
    rw [charge, charge, if_neg named.1, if_neg named.2]; decide

/-- **The repaired comparison**: `DecodeBounds` in every raw scope, so also where `#sliceDecode` is
declared, at the charges of `rankV2` and any charges `h`, `h'` of heads, for the decoder writes no call
statement. Both `rankV2` and `raisedV2` are such ranks. The premises:

* `enums`: the enums of `C` are free. Names suffice (`enums_free`); without it the strict drop fails
  (`DecodeCodings.enum_needed`);
* `keep`: outputs do not raise the count, as `outputs` gives at every measured knot;
* `last`: the last component drops from `abi.decode` to `#abiDecode`, as `refined C` does. -/
theorem decodeBounds [FreshNames] (h h' : ElabScope → String → Nat)
    (enums : ∀ sc, EnumsFree C (reservedV2 sc))
    (keep : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e)
    (last : ∀ sc e a, DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    DecodeBounds C R (StatementLexLift.pair (StatementLexLift.pair
      (value fun sc => scheme (reservedV2 sc) (h sc) .leading)
      (value fun sc => scheme (charge (· = callValueName) 3 (sliced hoistWeights.call)) (h' sc) .payment)) q) where
  request sc e a free r := rel_iff.mpr <| .of_stays
    (LoopPaymentCharges.middle_stays (StatementLexLift.stays_nat_iff.mpr (request_noRise free r).1)
      (StatementLexLift.stays_nat_iff.mpr (request_noRise free r).2)) (last sc e a r)
  statement sc _ _ free g := rel_iff.mpr <| .first <| rel_iff.mpr <| .first <|
    generated_drops rfl (converts_lt (enums sc) free) (fun e a r => keep e a r sc) g

/-- **Every statement nested in a generated one is below the call too**, a loop body included. -/
theorem nested_drops [FreshNames] (enums : EnumsFree C (reservedV2 sc)) (free : Undeclared sc abiDecodeName)
    (keep : ∀ e a, R e a → count (reservedV2 sc) a ≤ count (reservedV2 sc) e) {e : RawExpr}
    {s t : RawStmt} (g : DecodeGenerated C R e s) (h : t ∈ s.flatMapDeep fun s => [s]) :
    WellFoundedRelation.rel (rankV2 q (.stmt t) sc) (rankV2 q (.hoist e) sc) :=
  rel_iff.mpr <| .first <| rel_iff.mpr <| .first <|
    Nat.lt_of_le_of_lt (nested_le h) (generated_drops rfl (converts_lt enums free) keep g)

/-- **The two reserved ranks with `refined C` last meet the decoder bounds.** -/
theorem decodeBounds_refined [FreshNames] (enums : ∀ sc, EnumsFree C (reservedV2 sc))
    (keep : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e) :
    DecodeBounds C R (rankV2 (FreshCallValue.refined C)) ∧
      DecodeBounds C R (raisedV2 (FreshCallValue.refined C)) :=
  have last sc e a (h : DecodeRequest C e a) :=
    RefinedPotential.transfer_hoist (DecodeCodings.request_potential h sc)
  ⟨decodeBounds _ _ enums keep last, decodeBounds _ _ enums keep last⟩

/-- The names that the second charge counts. -/
def countedV2 (sc : ElabScope) (f : String) : Bool := leadV2 sc f != 0

/-- **`CallCodings.Uncounted` at the second charge, exactly**: no generated name is charged, and a scope
that declares `#sliceDecode` declares `abi.decode` too. -/
theorem uncounted_iff [FreshNames] : Uncounted countedV2 sc ↔
    (∀ k, countedV2 sc (CallArm.seName k) = false) ∧
      (DeclaresSlice sc → ¬ Undeclared sc "abi.decode") := by
  have zero {f : String} : countedV2 sc f = false ↔ leadV2 sc f = 0 := by simp [countedV2]
  refine ⟨fun u => ⟨u.generated, fun slice free => ?_⟩, fun ⟨names, both⟩ =>
    ⟨fun g hg => ?_, names, zero.mpr ?_, fun _ => zero.mpr ?_⟩⟩
  · have := zero.mp (u.declared "#sliceDecode" slice)
    exact absurd ((coded_one (by decide) free).symm.trans this) (by decide)
  · rw [zero]
    have declared {f : String} (h : sc.funs.any (·.1 == f) = true) : codingIn sc f = 0 := by
      rw [codingIn, coding, show sc.funs.all (·.1 != f) = false by simpa using h, Bool.and_false]; rfl
    by_cases hs : g = "#sliceDecode"
    · subst hs; exact declared (by simpa [Undeclared] using both hg)
    · exact (if_neg hs).trans (declared hg)
  all_goals exact leadV2_uncoded (by decide)

/-- **It fails in the scope that declares `#sliceDecode` alone**, for every `FreshNames`. -/
theorem uncounted_fails [FreshNames] : ¬ Uncounted countedV2 (LeadingCount.declares "#sliceDecode") :=
  fun u => (uncounted_iff.mp u).2 (by decide) (by decide)

/-- **A generated name can be charged where `LeadingCount.lead` leaves it free**: some fresh names
spell `abi.decode`. -/
theorem generated_counted : ∃ _ : FreshNames, CallArm.seName 0 = "abi.decode" ∧
    LeadingCount.counted (LeadingCount.declares "#sliceDecode") (CallArm.seName 0) = false ∧
    countedV2 (LeadingCount.declares "#sliceDecode") (CallArm.seName 0) = true := by
  obtain ⟨F, hF⟩ : ∃ F : FreshNames, @CallArm.seName F 0 = "abi.decode" :=
    ⟨.ofTable [("abi.decode", "se0")], by decide⟩
  exact ⟨F, hF, by rw [hF]; decide, by rw [hF]; decide⟩

/-- **What replaces `Uncounted`**, in every scope and for every `FreshNames`: `#callValue` pays at
`leadingV2`, and every name pays at the raised form of the same charge. `DispatchReserve.callValue_stays`
takes the first and `dispatch_noRise` the second. -/
theorem pays [FreshNames] (sc : ElabScope) (K : String → Prop) (f : String) :
    Pays (leadingV2 sc) sc callValueName ∧
      Pays (DispatchReserve.raised K 1 leadV2 .leading sc) sc f :=
  ⟨DispatchReserve.held_pays fun g _ => leadV2_le_one sc g,
    DispatchReserve.raised_pays (leadV2_le_one sc) f⟩

/-- **At `leadingV2` no other name has the dispatch bounds**: a call `f()` with a result, outside the top
level, where `sc` declares `#sliceDecode` and not `abi.decode`. -/
theorem dispatch_fails [FreshNames] (declared : DeclaresSlice sc) (free : Undeclared sc "abi.decode")
    (top : sc.top = false) {f : String} (hf : f ≠ callValueName) (x : Var × PrimTy) {w : Nat}
    {t rn sf : Bool} : ¬ OutsideOrdinary.LeadingBounds C (value leadingV2) sc f [] (some x)
      (value leadingV2 (.callRet f [] (some x) w t false rn sf) sc) := by
  refine DispatchReserve.held_dispatch_rises hf (g := "#sliceDecode") ?_ declared top x
  have one : reservedV2 sc "#sliceDecode" = 1 := (if_neg (by decide)).trans (coded_one (by decide) free)
  exact Nat.lt_of_lt_of_eq Nat.zero_lt_one one.symm

/-- **`#sliceDecode` has to be charged in the leading component**, where `sc` declares neither
`abi.decode` nor `#abiDecode`, if some statement of `#abiDecode(b, T, i, n)` holds more loops than the
payment charges that name, at a `T` that costs nothing. `q` is arbitrary. -/
theorem slice_charged [FreshNames] {S B : ElabScope → Scheme} {u h v h' : String → Nat}
    (leads : S sc = scheme u h .leading) (pays : B sc = scheme v h' .payment)
    (D : DecodeBounds C R (StatementLexLift.pair (StatementLexLift.pair (value S) (value B)) q))
    (slice : SliceCodings.Charges u) (free : Undeclared sc "abi.decode")
    (inner : Undeclared sc abiDecodeName) {T : RawExpr} {i n : Nat} {s : RawStmt}
    (g : DecodeGenerated C R (.call abiDecodeName [.name "b", T, .num i, .num n]) s)
    (count : count u T = 0) (cost : SlicePayment.cost v T = 0) (more : v abiDecodeName < stmtCount s) :
    0 < u "#sliceDecode" := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  have := slice.decode
  have low : value S (.hoist (.call abiDecodeName [.name "b", .name "bytes", .num 0,
      .num (decodeHeadWords C (.name "bytes"))])) sc ≤
      value S (.hoist (.call "abi.decode" [.name "b", .name "bytes"])) sc := by
    rcases rel_iff.mp (D.request sc _ _ free (.internal (.name "b") (.name "bytes") rfl)) with h | ⟨h, _⟩
    · exact (rel_iff.mp h).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
    · exact Nat.le_of_eq (congrArg Prod.fst h)
  simp only [value, leads] at low
  change u abiDecodeName + 0 ≤ u "abi.decode" + 0 at low
  refine not_below ?_ ?_ (D.statement sc _ _ inner g)
  · simp only [value, leads]
    change u abiDecodeName + max 0 (max (OutputCodings.count u T) 0) = 0
    omega
  · simp only [value, pays]
    change v abiDecodeName + max 0 (max (SlicePayment.cost v T) 0) < _ + 1 * stmtCount s
    omega

/-- Whether hoisting `e` succeeds in the scope that declares `#sliceDecode`, after
`bytes memory b = new bytes(64);`. -/
private def decodes (e : RawExpr) : Bool :=
  let C0 : Contract := { vars := [] }
  match (do
    let _ ← elabStmtsP C0 [.declMemory (.named "bytes") "b" (some (.newArr (.named "bytes") (.num 64)))]
    Solidity.hoist C0 e : ElabM _) (LeadingCount.declares "#sliceDecode") ([], 0) {} with
  | .ok _ => true | .error _ => false

-- Production decodes there: the declaration stops neither the two requests nor the slice call.
#guard decodes (.call "abi.decode" [.name "b", .name "bytes"])
#guard decodes (.call abiDecodeName [.name "b", .name "bytes", .num 0, .num 1])
#guard decodes (.call "#sliceDecode" [.call "#sliceRaw" [.name "b", .num 0, .num 64], .name "bytes"])

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.landed_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.landed_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.decodeBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decodeBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.uncounted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uncounted_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.dispatch_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_fails

end Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice
