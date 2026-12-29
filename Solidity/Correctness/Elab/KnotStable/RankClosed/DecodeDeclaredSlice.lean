import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeScopedRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputRelation
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer
import Solidity.Syntax.Elab.Surface.PlainRun
import Solidity.Syntax.Elab.Surface.PlainRun

/-!
# The decoder comparison where a scope declares `#sliceDecode`

`DecodeLexLift.DecodeBounds` asks for a drop from `#abiDecode` to its statements in every scope that
does not declare `#abiDecode`, so also in one that declares `#sliceDecode`. No source program declares
that name; the goal quantifies over raw scopes, and the case is not left out here.

**At the landed charges it fails.** `LeadingCount.lead` frees all three decoders where `#sliceDecode`
is declared, so with `DispatchReserve.leading` and `.payment` in front the loop that copies a decoded
byte string ties in the first component and rises in the second (`landed_rises`, `landed_fails`, for
every contract, relation and last component). The decoder route has no guard that excludes the loop:
`landed_reached` finds a reached site that is not lower whenever `#abiDecode(b, bytes, i, n)` decodes in
such a scope and `b` costs nothing. Two runs of the elaborator below succeed there.

**The second leading charge.** `leadV2` charges `#sliceDecode` what `abi.decode` costs, and each of
`abi.decode` and `#abiDecode` one where it is not declared. It is the landed charge in every scope that
does not declare `#sliceDecode` (`leadV2_outside`; `rankV2_outside` for the rank), and in every scope at
all other names (`leadV2_other`). The payment is the landed one.

* `decodeBounds`: `DecodeBounds` at `rankV2`, in every raw scope, from free enums, outputs that do not
  raise the count (`outputs`) and a last component that drops at the request; `decodeBounds_refined`
  has `refined C` there. `generated_drops` is the drop of the leading count alone, for any charge;
  `nested_drops` gives it for loop bodies. `request_noRise` is the step from `abi.decode`.
* `slice_charges`, `reservedV2_silent`, `passes`, `raw_opens`: the conditions of the slice, output and
  pass files. `raw_opens` keeps the premise `RawOpenAgrees` of the landed one.
* `uncounted_iff`: `CallCodings.Uncounted` fails where `#sliceDecode` is declared and `abi.decode` is
  not (`uncounted_fails`), or where a generated name is charged, which now happens in scopes where the
  landed charge is free (`generated_counted`). `CallCodings.noRise`, `.pairFalls_outside` and
  `.bounds_callValue`, `LeadingCount.call_noRise`, `.callValue_noRise` and `.component`, and
  `OutsideOrdinary.LeadingBounds.ofUncounted` take that condition. At the reserved forms `Pays`
  replaces it (`pays`), in every scope and for every `FreshNames`.

**The conflict is not one of this charge.** `slice_charged`: at any two charges in the shape of
`DispatchReserve.scheme`, `DecodeBounds` and `SliceCodings.Charges` make a leading component charge the
declared `#sliceDecode`, unless the payment covers the loops of every generated statement. Generated
statements have unboundedly many nested loops (`loops_unbounded`), so no payment does
(`uncounted_conflict`). The last two use `BoxArm`, a named hypothesis on what the type reader returns for
`bool[1]…[1]`: `AbiTy.of` is `partial`, and the hypothesis is evaluated at small depths only.

Nothing here proves `Solidity.Goals.elabKernelTotal`, or the member bounds that `decode_route` also
takes; nor does it move another route to `rankV2`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice
open Semantics ElabV2 ElabAgree ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode ElabAgree.HoistBuiltinDecreases.CallEntry
open CallCodings (coders coding Uncounted)
open DecodeCodings (EnumsFree generated_named generated_lt request_charge)
open DecodeLexLift (DecodeBounds Undeclared)
open DispatchReserve (Part Scheme charge held scheme value roots Pays)
open ElabLoopMeasure (stmtCount)
open LoopCodings (most)
open LoopPayment (hoistWeights)
open OutputCodings (Silent count callWeights)
open PassCodings (codingIn)
open SliceCodings (settled)
open SliceDecodeCosts (Converts)
open SlicePayment (sliced)
open StatementLexLift (rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {q : Call → ElabScope → Nat}

/-- `sc` declares a function named `#sliceDecode`. -/
abbrev DeclaresSlice (sc : ElabScope) : Prop := sc.funs.any (·.1 == "#sliceDecode") = true

/-! ## The landed charges -/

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
    ¬ WellFoundedRelation.rel (StatementLexLift.pair (StatementLexLift.pair l p) q i sc) (StatementLexLift.pair (StatementLexLift.pair l p) q j sc) := fun low => by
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
`#sliceDecode` and the argument `b` costs nothing: the leading counts tie at zero and the payment
rises. -/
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

variable [FreshNames]

/-- **`DecodeBounds` fails at the landed charges**, in every contract and for every `R` and `q`. -/
theorem landed_fails : ¬ DecodeBounds C R (landed q) := fun D =>
  landed_rises (sc := LeadingCount.declares "#sliceDecode") (by decide) (b := .name "b") rfl rfl
    "b" "o" "L" "x" "j" "bytes" 0 1
    (D.statement _ _ _ (by decide) (.bytes "o" "L" "x" "j" (.memory "b" nofun) (by decide)
      (bytesLoop_mem ..)))

/-! ## Production reaches that loop -/

/-- `x` never succeeds in `sc`. -/
private def Fails {α : Type} (sc : ElabScope) (x : ElabM α) : Prop :=
  ∀ st m out, x sc st m ≠ .ok out

omit [FreshNames] in
private theorem fails_bind {α β : Type} {x : ElabM α} {f : α → ElabM β}
    (h : ∀ a, Fails sc (f a)) : Fails sc (x >>= f) := fun st m out run => by
  change (do let ((a, s), n) ← x sc st m; f a sc s n) = _ at run
  cases hx : x sc st m with
  | error => rw [hx] at run; cases run
  | ok v => rw [hx] at run; exact h _ _ _ _ run

omit [FreshNames] in
private theorem fails_first {α β : Type} {x : ElabM α} {f : α → ElabM β}
    (h : Fails sc x) : Fails sc (x >>= f) := fun st m out run => by
  change (do let ((a, s), n) ← x sc st m; f a sc s n) = _ at run
  cases hx : x sc st m with
  | error => rw [hx] at run; cases run
  | ok v => exact h _ _ _ hx

omit [FreshNames] in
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
nothing. So the conclusion of `DecodeScopedRoute.decode_route` is false there at the landed charges,
and no guard on the reached sites can restore it. -/
theorem landed_reached (declared : DeclaresSlice sc) {b : RawExpr}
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
  refine absurd run ((?_ : Fails sc _) st memo out)
  have name : (abiDecodeName == "abi.decode") = false := by decide
  have dyn : dynBytesTy "bytes" = true := by decide
  unfold hoistDecode abiDecodeWith
  simp only [name, dyn, Bool.false_eq_true, if_false, if_true]
  refine fails_bind fun _ => fails_bind fun (P, Q, d) => ?_
  refine fails_first ?_
  change Fails sc (abiDecodeBytesWith C _ "bytes" d (32 * i) n)
  unfold abiDecodeBytesWith
  refine fails_bind fun o => fails_bind fun L => fails_bind fun x => fails_bind fun j => fails_first ?_
  refine fails_stmts (bytesLoop_mem "bytes" d (32 * i) n (toString o) (toString L) (toString x)
    (toString j)) fun st m out run => ?_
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

omit [FreshNames] in
theorem leadV2_le_one (sc : ElabScope) (f : String) : leadV2 sc f ≤ 1 := by
  unfold leadV2 settled codingIn; split <;> exact Bool.toNat_le _

omit [FreshNames] in
/-- **It differs from `LeadingCount.lead` at the three decoders only**, in every scope. -/
theorem leadV2_other {f : String} (h : f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"]) :
    leadV2 sc f = LeadingCount.lead sc f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [leadV2, settled, if_neg h.2.2, LeadingCount.lead, LeadingCount.counted, LeadingCount.shares,
    if_neg h.2.2, if_neg (not_or.mpr ⟨h.1, h.2.1⟩), List.all_nil, Bool.and_true, codingIn]

omit [FreshNames] in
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

omit [FreshNames] in
/-- What it charges the decoders. -/
theorem leadV2_decoders (sc : ElabScope) :
    leadV2 sc "abi.decode" = codingIn sc "abi.decode" ∧
      leadV2 sc "#sliceDecode" = codingIn sc "abi.decode" ∧
      leadV2 sc abiDecodeName = codingIn sc abiDecodeName :=
  ⟨rfl, rfl, rfl⟩

omit [FreshNames] in
private theorem coded_one {f : String} (hf : f ∈ coders) (free : Undeclared sc f) :
    codingIn sc f = 1 := by
  rw [codingIn, coding, List.contains_iff_mem.mpr hf, show sc.funs.all (·.1 != f) = true from free]
  rfl

/-- `DispatchReserve.leading` at the second charge, with the same reserve of one at `#callValue`. -/
noncomputable abbrev leadingV2 : ElabScope → Scheme := held 1 leadV2 .leading

/-- The charge of a call in `leadingV2`. -/
noncomputable abbrev reservedV2 (sc : ElabScope) : String → Nat :=
  charge (· = callValueName) 1 (leadV2 sc)

/-- **The common reserved rank with the second leading charge**, before a last component `q`. -/
noncomputable abbrev rankV2 (q : Call → ElabScope → Nat) : Call → ElabScope → (Nat × Nat) × Nat :=
  StatementLexLift.pair (StatementLexLift.pair (value leadingV2) (value DispatchReserve.payment)) q

omit [FreshNames] in
/-- **Outside scopes that declare `#sliceDecode` both ranks are equal** at every call, so a landed
comparison there is one at `rankV2` by rewriting. -/
theorem rankV2_outside (h : ¬ DeclaresSlice sc) (i : Call) : rankV2 q i sc = landed q i sc := by
  have : leadingV2 sc = DispatchReserve.leading sc := by simp only [held, leadV2_outside h]
  have same : value leadingV2 i sc = value DispatchReserve.leading i sc := by
    cases i <;> simp only [value, this]
  exact congrArg (fun n => ((n, value DispatchReserve.payment i sc), q i sc)) same

/-! ## The repaired comparison -/

omit [FreshNames] in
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

private theorem generated_roots {e : RawExpr} {s : RawStmt} (g : DecodeGenerated C R e s) :
    s.flatMapDeep roots = [] := by
  obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases g <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | h⟩ := generated_named g
  · rw [RawStmt.flatMapDeep_eq]; rfl
  · exact decoded_roots h

/-- **From the hoist of `#abiDecode` every generated statement drops in the leading component**, at
any charges `c` of calls and `h` of heads: a copy, a statement of a block and one of the block for a
byte string. The loops in it are paid for by this drop, however deep they nest. -/
theorem generated_drops {S : ElabScope → Scheme} {c h : String → Nat}
    (at_sc : S sc = scheme c h .leading) (names : ∀ f, Converts C f → c f < c abiDecodeName)
    (keep : ∀ e a, R e a → count c a ≤ count c e) {e : RawExpr} {s : RawStmt}
    (g : DecodeGenerated C R e s) : value S (.stmt s) sc < value S (.hoist e) sc := by
  simp only [value, at_sc, Scheme.weight, generated_roots g, most]
  have := LeadingCount.peak_le_stmtCount c s
  have := generated_lt names keep g
  simp only [scheme, count] at *
  omega

omit [FreshNames] in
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

/-! ### The conditions at the reserved charge -/

omit [FreshNames] in
private theorem leadV2_uncoded {f : String} (h : f ∉ coders) : leadV2 sc f = 0 :=
  (leadV2_other fun hf => h <| (by decide : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"],
    g ∈ coders) f hf).trans (LeadingCount.lead_other h)

omit [FreshNames] in
theorem leadV2_silent (sc : ElabScope) (f : String) (h : Silent f) : leadV2 sc f = 0 := by
  refine leadV2_uncoded ?_
  rcases h with h | rfl | h
  · exact PassCodings.coding_unwritten (.primitive (.inr (.inl h)))
  · decide
  · exact PassCodings.coding_unwritten (.primitive (.inl h))

omit [FreshNames] in
/-- **Silence**: the reserved charge is zero on `OutputCodings.Silent` names, in every scope. -/
theorem reservedV2_silent (sc : ElabScope) (f : String) (h : Silent f) : reservedV2 sc f = 0 := by
  rw [reservedV2, charge, if_neg, leadV2_silent sc f h]
  rintro rfl; exact OutputsPaymentCharges.marker_not_silent (by decide) (by decide) h

/-- **So hoisting raises the reserved count in no scope**, at every measured knot: the premise `keep`
of `decodeBounds`. -/
theorem outputs {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e a => (∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e) ∧
      RankPotential.Within C e a) (knotWith μ C) :=
  SliceCodings.outputsWithin_count μ C reservedV2_silent

omit [FreshNames] in
/-- **The conditions on the passes**, as `DispatchReserve.reserved_passes` gives them for the landed
charge. -/
theorem passes (sc : ElabScope) : TryPushCodings.Conditions (count (reservedV2 sc)) :=
  TryPushCodings.count_conditions fun f h => by
    have out := PassCodings.coding_unwritten h
    rw [reservedV2, charge, if_neg, leadV2_uncoded out]
    rintro rfl; exact DispatchReserve.callable_written _ h (.inl rfl)

omit [FreshNames] in
/-- **`SliceCodings.Charges`** holds in every scope, with and without the reserve. -/
theorem slice_charges (sc : ElabScope) :
    SliceCodings.Charges (leadV2 sc) ∧ SliceCodings.Charges (reservedV2 sc) := by
  have base : SliceCodings.Charges (leadV2 sc) :=
    SliceCodings.settled_charges
      (by rw [codingIn, coding, show coders.contains "#sliceIndex" = false by decide]; exact Nat.zero_le _)
      (by rw [codingIn, coding, show coders.contains sliceViewName = false by decide]; rfl)
  refine ⟨base, ?_⟩
  have same (f) (h : f ≠ callValueName) : reservedV2 sc f = leadV2 sc f := if_neg h
  constructor
  · rw [same _ (by decide), same _ (by decide)]; exact base.element
  · rw [same _ (by decide), same _ (by decide), same _ (by decide)]; exact base.decode

omit [FreshNames] in
/-- **The raw openings** transfer as for the landed charge (`SliceRawOpenTransfer.leading_rawOpens`),
from the same premise on the production opener. -/
theorem raw_opens (agrees : SliceRawOpenTransfer.RawOpenAgrees) (sc : ElabScope) :
    SliceCodings.RawOpens (reservedV2 sc) := by
  have landed (f) (h : f ≠ callValueName ∧ f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"]) :
      reservedV2 sc f = LeadingCount.lead sc f := (if_neg h.1).trans (leadV2_other h.2)
  obtain ⟨nodes, plain⟩ := SliceRawOpenTransfer.leading_nodes sc
  have fit : SliceOpenBoundsV2.Plain (reservedV2 sc) :=
    ⟨(landed _ (by decide)).trans plain.1, (landed _ (by decide)).trans plain.2⟩
  have nodesV2 : SliceOpenBoundsV2.NodeCharges (reservedV2 sc) := by
    constructor
    · rw [landed _ (by decide)]; exact nodes.refused
    · rw [landed _ (by decide), landed _ (by decide), landed _ (by decide)]; exact nodes.copy
    · rw [landed _ (by decide)]; exact nodes.element
    · rw [landed _ (by decide), landed _ (by decide), landed _ (by decide)]; exact nodes.length
    · rw [reservedV2, charge, charge, if_neg (by decide), if_neg (by decide)]; exact Nat.le_refl _
  exact fun t b i j v pre h =>
    SliceOpenBoundsV2.raw_count nodesV2 (.inl fit) (agrees t b i j v pre h)

omit [FreshNames] in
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

omit [FreshNames] in
private theorem converts_lt (enums : EnumsFree C (reservedV2 sc)) (free : Undeclared sc abiDecodeName)
    (f : String) (h : Converts C f) : reservedV2 sc f < reservedV2 sc abiDecodeName := by
  have one : reservedV2 sc abiDecodeName = 1 :=
    (if_neg (by decide)).trans (coded_one (by decide) free)
  have zero : reservedV2 sc f = 0 := by
    rcases h with rfl | h | h | h
    · exact reservedV2_silent sc _ (.inl (by unfold castTy?; split <;> rfl))
    · refine reservedV2_silent sc _ (.inl ?_)
      obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp h
      unfold castTy?; rw [h]; rfl
    · exact reservedV2_silent sc _ (.inr (.inr h))
    · exact enums f h
  rw [one, zero]; exact Nat.zero_lt_one

omit [FreshNames] in
/-- **From `abi.decode` to `#abiDecode` neither component rises**, where `sc` does not declare
`abi.decode`. -/
theorem request_noRise (free : Undeclared sc "abi.decode") {e a : RawExpr} (h : DecodeRequest C e a) :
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

/-- **The repaired comparison**: `DecodeBounds` at the common reserved rank with the second leading
charge, in every raw scope, so also where `#sliceDecode` is declared. The premises:

* `enums`: the enums of `C` are free. Names suffice (`enums_free`), and without it the strict drop
  fails (`DecodeCodings.enum_needed`);
* `keep`: outputs do not raise the count. `outputs` gives it at every measured knot;
* `last`: the last component drops from `abi.decode` to `#abiDecode`, as `potential C` does
  (`DecodeCodings.request_potential`) and `refined C` (`decodeBounds_refined`). -/
theorem decodeBounds (enums : ∀ sc, EnumsFree C (reservedV2 sc))
    (keep : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e)
    (last : ∀ sc e a, DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    DecodeBounds C R (rankV2 q) where
  request sc e a free h := rel_iff.mpr <| .of_stays
    (LoopPaymentCharges.middle_stays (StatementLexLift.stays_nat_iff.mpr (request_noRise free h).1)
      (StatementLexLift.stays_nat_iff.mpr (request_noRise free h).2)) (last sc e a h)
  statement sc _ _ free g := rel_iff.mpr <| .first <| rel_iff.mpr <| .first <|
    generated_drops rfl (converts_lt (enums sc) free) (fun e a h => keep e a h sc) g

/-- **Every statement nested in a generated one is below the call too**, a loop body included. -/
theorem nested_drops (enums : EnumsFree C (reservedV2 sc)) (free : Undeclared sc abiDecodeName)
    (keep : ∀ e a, R e a → count (reservedV2 sc) a ≤ count (reservedV2 sc) e) {e : RawExpr}
    {s t : RawStmt} (g : DecodeGenerated C R e s) (h : t ∈ s.flatMapDeep fun s => [s]) :
    WellFoundedRelation.rel (rankV2 q (.stmt t) sc) (rankV2 q (.hoist e) sc) :=
  rel_iff.mpr <| .first <| rel_iff.mpr <| .first <|
    Nat.lt_of_le_of_lt (nested_le h) (generated_drops rfl (converts_lt enums free) keep g)

/-- **`decodeBounds` with `refined C` as the last component.** -/
theorem decodeBounds_refined (enums : ∀ sc, EnumsFree C (reservedV2 sc))
    (keep : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e) :
    DecodeBounds C R (rankV2 (FreshCallValue.refined C)) :=
  decodeBounds enums keep fun sc _ _ h =>
    RefinedPotential.transfer_hoist (DecodeCodings.request_potential h sc)

/-! ## The dispatches -/

/-- The names that the second charge counts. -/
def countedV2 (sc : ElabScope) (f : String) : Bool := leadV2 sc f != 0

/-- **`CallCodings.Uncounted` at the second charge, exactly**: no generated name is charged, and a scope
that declares `#sliceDecode` declares `abi.decode` too. -/
theorem uncounted_iff : Uncounted countedV2 sc ↔
    (∀ k, countedV2 sc (CallArm.seName k) = false) ∧
      (DeclaresSlice sc → ¬ Undeclared sc "abi.decode") := by
  have zero {f : String} : countedV2 sc f = false ↔ leadV2 sc f = 0 := by simp [countedV2]
  refine ⟨fun u => ⟨u.generated, fun slice free => ?_⟩, fun ⟨names, both⟩ =>
    ⟨fun g hg => ?_, names, zero.mpr ?_, fun _ => zero.mpr ?_⟩⟩
  · have := zero.mp (u.declared "#sliceDecode" slice)
    rw [(leadV2_decoders sc).2.1, coded_one (by decide) free] at this
    cases this
  · rw [zero]
    have declared {f : String} (h : sc.funs.any (·.1 == f) = true) : codingIn sc f = 0 := by
      rw [codingIn, coding, show sc.funs.all (·.1 != f) = false by simpa using h, Bool.and_false]; rfl
    by_cases hs : g = "#sliceDecode"
    · subst hs
      exact (leadV2_decoders sc).2.1.trans (declared (by simpa [Undeclared] using both hg))
    · exact (if_neg hs).trans (declared hg)
  · exact leadV2_uncoded (by decide)
  · exact leadV2_uncoded (by decide)

/-- **It fails in the scope that declares `#sliceDecode` alone**, for every `FreshNames`. -/
theorem uncounted_fails : ¬ Uncounted countedV2 (LeadingCount.declares "#sliceDecode") :=
  fun u => (uncounted_iff.mp u).2 (by decide) (by decide)

omit [FreshNames] in
/-- **A generated name can be charged where `LeadingCount.lead` leaves it free**: some fresh names
spell `abi.decode`. -/
theorem generated_counted : ∃ _ : FreshNames, CallArm.seName 0 = "abi.decode" ∧
    LeadingCount.counted (LeadingCount.declares "#sliceDecode") (CallArm.seName 0) = false ∧
    countedV2 (LeadingCount.declares "#sliceDecode") (CallArm.seName 0) = true := by
  obtain ⟨F, hF⟩ : ∃ F : FreshNames, @CallArm.seName F 0 = "abi.decode" :=
    ⟨.ofTable [("abi.decode", "se0")], by decide⟩
  exact ⟨F, hF, by rw [hF]; decide, by rw [hF]; decide⟩

/-- **At the reserved rank `Uncounted` is not needed**: `#callValue` pays at `leadingV2` for every
dispatch, declared and generated names included, in every scope and for every `FreshNames`; and every
name pays at the raised form of the same charge. `DispatchReserve.callValue_stays`, `captured_stays`
and `dispatch_noRise` take these. -/
theorem pays (sc : ElabScope) (K : String → Prop) (f : String) :
    Pays (leadingV2 sc) sc callValueName ∧
      Pays (DispatchReserve.raised K 1 leadV2 .leading sc) sc f :=
  ⟨DispatchReserve.held_pays fun g _ => leadV2_le_one sc g,
    DispatchReserve.raised_pays (leadV2_le_one sc) f⟩

/-! ## No charge does both -/

section Conflict
variable {S B : ElabScope → Scheme} {u h v h' : String → Nat}
  (leads : S sc = scheme u h .leading) (pays : B sc = scheme v h' .payment)
include leads pays

/-- **`#sliceDecode` has to be charged in the leading component**, where `sc` declares neither
`abi.decode` nor `#abiDecode`, if some statement of `#abiDecode(b, T, i, n)` holds more loops than the
payment charges that name, at a `T` that costs nothing. `q` is arbitrary. -/
theorem slice_charged (D : DecodeBounds C R (StatementLexLift.pair (StatementLexLift.pair (value S) (value B)) q))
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
    · rcases rel_iff.mp h with h | ⟨h, _⟩
      · exact Nat.le_of_lt h
      · exact Nat.le_of_eq h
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

/-- **With `#abiDecode` free in the payment**, as at the landed charges, the block for `bytes` shows
it. -/
theorem slice_charged_landed (D : DecodeBounds C R (StatementLexLift.pair (StatementLexLift.pair (value S) (value B)) q))
    (slice : SliceCodings.Charges u) (free : Undeclared sc "abi.decode")
    (inner : Undeclared sc abiDecodeName) (paid : v abiDecodeName = 0) : 0 < u "#sliceDecode" :=
  slice_charged leads pays D slice free inner
    (.bytes (ty := "bytes") (i := 0) (n := 1) "o" "L" "x" "j" (.memory "b" nofun) (by decide)
      (bytesLoop_mem ..)) rfl rfl (by rw [paid]; exact Nat.succ_pos _)

end Conflict

/-! ### A payment charge does not replace it -/

/-- The type `bool[1]…[1]`, `n` deep: as written, as ABI type and as declared. -/
def boxes : Nat → RawExpr
  | 0 => .name "bool"
  | n + 1 => .index (boxes n) (.num 1)
@[inherit_doc boxes] def boxTy : Nat → AbiTy
  | 0 => .val .bool
  | n + 1 => .fixed (boxTy n) 1
@[inherit_doc boxes] def boxRaw : Nat → RawTy
  | 0 => .named "bool"
  | n + 1 => .fixed (boxRaw n) 1

/-- **What the type reader does at these types.** It is evaluated below for small depths; the kernel
cannot run the `partial` function `AbiTy.of`. -/
def BoxArm (C : Contract) : Prop :=
  ∀ n, abiDecodeTy? C (boxes (n + 2)) = some (boxTy (n + 2), boxRaw (n + 2))

/-- `x` succeeds from every state of `sc`, with an output in `Q`. -/
private def Runs {α : Type} (sc : ElabScope) (x : ElabM α) (Q : α → Prop) : Prop :=
  ∀ st m, ∃ a st' m', x sc st m = .ok ((a, st'), m') ∧ Q a

omit [FreshNames] in
private theorem runs_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Runs sc (pure a) Q :=
  fun st m => ⟨a, st, m, rfl, h⟩

omit [FreshNames] in
private theorem runs_bind {α β : Type} {x : ElabM α} {f : α → ElabM β} {P : α → Prop} {Q : β → Prop}
    (hx : Runs sc x P) (hf : ∀ a, P a → Runs sc (f a) Q) : Runs sc (x >>= f) Q := fun st m => by
  obtain ⟨a, st', m', run, ha⟩ := hx st m
  obtain ⟨b, st'', m'', run', hb⟩ := hf a ha st' m'
  refine ⟨b, st'', m'', ?_, hb⟩
  change (do let ((a, s), n) ← x sc st m; f a sc s n) = _
  rw [run]; exact run'

omit [FreshNames] in
private theorem runs_fresh (b : String) : Runs sc (freshCapture b) fun _ => True :=
  fun _ _ => ⟨_, _, _, rfl, trivial⟩

private theorem runs_abiFresh : Runs sc abiFresh fun _ => True :=
  fun _ _ => ⟨_, _, _, rfl, trivial⟩

private theorem runs_word (d : ByteSrc) {k : AbiKind} (h : k = .bool ∨ k = .uint 256) (o : RawExpr) :
    Runs sc (abiWordAt d k o) fun _ => True := by
  unfold abiWordAt
  refine runs_bind runs_abiFresh fun w _ => ?_
  obtain ⟨out, eq⟩ : ∃ out, abiDecodeAt k.tyName d w o = some out := by
    rcases h with rfl | rfl
    · exact ⟨_, rfl⟩
    · rw [show (AbiKind.uint 256).tyName = "uint256" by decide]; exact ⟨_, rfl⟩
  rw [eq]; exact runs_pure trivial

/-- **The nested reader writes loops as deep as the type**, at every source and position. -/
private theorem runs_boxes (d : ByteSrc) : ∀ (n : Nat) (p : RawExpr) (put : RawExpr → RawStmt) (key : String),
    Runs sc (abiReadGen C d (boxTy n) (boxRaw n) p put [] key) fun ss => ∃ s ∈ ss, n ≤ stmtCount s
  | 0, p, put, key => by
    rw [abiReadGen_eq C d _ _ p put [] key]
    refine runs_bind (runs_word d (.inl rfl) p) fun out _ => ?_
    simp only [boxRaw, lookupBy]
    split
    · refine runs_bind (P := fun _ => True) (runs_pure trivial) fun _ _ =>
        runs_bind runs_abiFresh fun w _ => runs_pure ?_
      exact ⟨_, List.mem_append_right _ (.head _), Nat.zero_le _⟩
    · exact runs_pure ⟨_, List.mem_append_right _ (.head _), Nat.zero_le _⟩
  | n + 1, p, put, key => by
    rw [abiReadGen_eq C d _ _ p put [] key]
    refine runs_bind (runs_fresh "mv") fun x _ => ?_
    refine runs_bind (P := fun ss => ∃ s ∈ ss, n + 1 ≤ stmtCount s) ?_ fun ss h => ?_
    · change Runs sc (abiSeqReadGen C d (boxTy n) (boxRaw n) (.num 1) p _ [] (key ++ "[]")) _
      rw [abiSeqReadGen_eq C d _ _ _ p _ [] (key ++ "[]")]
      refine runs_bind runs_abiFresh fun i _ => runs_bind runs_abiFresh fun pos _ =>
        runs_bind runs_abiFresh fun qn _ => ?_
      have finish (pre : List RawStmt) (init dec next : RawStmt) (c : RawExpr) (body : List RawStmt)
          (h : ∃ s ∈ body, n ≤ stmtCount s) :
          Runs sc (pure (pre ++ [init, .whileLoop {} c ([dec] ++ body ++ [next])]))
            fun ss => ∃ s ∈ ss, n + 1 ≤ stmtCount s := by
        obtain ⟨s, hs, deep⟩ := h
        have := (ElabV2.mem_le (List.mem_append_left [next] (List.mem_append_right [dec] hs))).1
        exact runs_pure ⟨_, List.mem_append_right _ (.tail _ (.head _)),
          Nat.succ_le_succ (Nat.le_trans deep this)⟩
      dsimp only
      split
      · exact runs_bind (runs_boxes d n _ _ _) fun body h => finish _ _ _ _ _ body h
      · refine runs_bind (runs_word d (.inr rfl) _) fun _ _ => runs_bind runs_abiFresh fun _ _ =>
          runs_bind (runs_boxes d n _ _ _) fun _ ⟨s, hs, deep⟩ => ?_
        exact finish _ _ _ _ _ _ ⟨s, List.mem_append_right _ hs, deep⟩
    · obtain ⟨s, hs, deep⟩ := h
      exact runs_pure ⟨s, List.mem_append_left _ (List.mem_append_right _ hs), deep⟩

/-- **Given `BoxArm`, some generated statement holds more than any number of loops**, at a type that
costs nothing. -/
theorem loops_unbounded (arm : BoxArm C) (m : Nat) : ∃ n s,
    DecodeGenerated C R (.call abiDecodeName [.name "b", boxes (n + 2), .num 0, .num 1]) s ∧
      m < stmtCount s := by
  let d : ByteSrc := "b"
  let put : RawExpr → RawStmt := fun v => .declMemory (boxRaw (m + 3)) (toString (Var.fresh "mv" 0)) (some v)
  have named : ∀ ty, boxes (m + 3) = .name ty →
      lookupBy ty C.enums = none ∧ (valueKind? ty).isSome = false := nofun
  have fresh : AbiDecodeFresh { funs := [] } "mv" (toString (Var.fresh "mv" 0)) :=
    ⟨_, ⟨([], 0), {}, _, _, rfl⟩, rfl⟩
  have block {ss : List RawStmt} {s : RawStmt} (deep : m + 3 ≤ stmtCount s) (hs : s ∈ ss)
      (h : AbiDecodeStmts C { funs := [] } (boxes (m + 3)) d 0 (headCheck d 1) ss) :
      ∃ n s, DecodeGenerated C R (.call abiDecodeName [.name "b", boxes (n + 2), .num 0, .num 1]) s ∧
        m < stmtCount s :=
    ⟨m + 1, s, .block (.memory "b" nofun) nofun h hs, by omega⟩
  cases hd : (boxTy (m + 3)).dynamic
  · obtain ⟨ss, _, _, run, s, hs, deep⟩ :=
      runs_boxes (C := C) (sc := { funs := [] }) d (m + 3) (.num (32 * 0)) put "" ([], 0) {}
    exact block deep (List.mem_append_right _ hs)
      (.nested _ _ _ ss named rfl (arm (m + 1)) rfl hd ⟨_, _, _, _, run⟩ fresh)
  · obtain ⟨⟨s1, off⟩, _, _, word, _⟩ :=
      runs_word (sc := { funs := [] }) d (.inr rfl) (.num (32 * 0)) ([], 0) {}
    obtain ⟨at0, _, _, start, _⟩ := runs_abiFresh (sc := { funs := [] }) ([], 0) {}
    obtain ⟨ss, _, _, run, s, hs, deep⟩ :=
      runs_boxes (C := C) (sc := { funs := [] }) d (m + 3) (.name at0) put "" ([], 0) {}
    exact block deep (List.mem_append_right _ (List.mem_append_right _ hs))
      (.nestedDyn _ _ _ at0 s1 ss off named rfl (arm (m + 1)) rfl hd ⟨_, _, _, _, word⟩
        ⟨_, _, _, _, run⟩ fresh ⟨_, _, _, _, start⟩)

omit [FreshNames] in
private theorem boxes_free (u : String → Nat) :
    ∀ n, count u (boxes n) = 0 ∧ SlicePayment.cost u (boxes n) = 0
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hu, hv⟩ := boxes_free u n
    simp only [count, SlicePayment.cost] at hu hv
    constructor <;> simp only [boxes, count, SlicePayment.cost, ElabV3.exprPotential, hu, hv] <;> rfl

/-- **No charge meets both**, given `BoxArm`: where `sc` declares `#sliceDecode` and neither
`abi.decode` nor `#abiDecode`, a leading component that counts `u` and frees declared names
(`Uncounted.declared`) does not meet `DecodeBounds` and `SliceCodings.Charges` together. The payment
charge `v`, the two head charges and `q` are arbitrary, so a payment charge cannot take the place of
the leading one. -/
theorem uncounted_conflict (arm : BoxArm C) {S B : ElabScope → Scheme} {u h v h' : String → Nat}
    (leads : S sc = scheme u h .leading) (pays : B sc = scheme v h' .payment)
    (D : DecodeBounds C R (StatementLexLift.pair (StatementLexLift.pair (value S) (value B)) q)) (slice : SliceCodings.Charges u)
    (declared : DeclaresSlice sc) (free : Undeclared sc "abi.decode")
    (inner : Undeclared sc abiDecodeName) : ¬ Uncounted (fun _ f => u f != 0) sc := fun names => by
  obtain ⟨n, s, g, more⟩ := loops_unbounded (R := R) arm (v abiDecodeName)
  have pos := slice_charged leads pays D slice free inner g (boxes_free u _).1 (boxes_free v _).2 more
  have zero : u "#sliceDecode" = 0 := by simpa using names.declared "#sliceDecode" declared
  omega

/-! ## Uses and evaluated checks -/

/-- **`DecodeScopedRoute.decode_route` takes `decodeBounds`**: with scoped member bounds at the same
rank, every reached decoder site is lower, in scopes that declare `#sliceDecode` too. -/
example (enums : ∀ sc, EnumsFree C (reservedV2 sc))
    (keep : ∀ e a, R e a → ∀ sc, count (reservedV2 sc) a ≤ count (reservedV2 sc) e)
    (trans : Transitive ((Nat × Nat) × Nat))
    (B : ScopedEntryRoute.MemberScoped C R (rankV2 (FreshCallValue.refined C))) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f args sc st memo) (free : sc.funs.all (·.1 != f) = true)
    (decoder : (f == "abi.decode" || f == abiDecodeName) = true) (site)
    (reached : DecodeReached k (fun K => hoistDecode C K f args) sc st memo site) :
    LowerV2 C (rankV2 (FreshCallValue.refined C)) (.call f args) sc site.entry site.scope :=
  DecodeScopedRoute.decode_route trans B (decodeBounds_refined enums keep) out f args sc st memo free
    decoder site reached

private def C0 : Contract := { vars := [] }

/-- Whether hoisting `e` succeeds in the scope that declares `#sliceDecode`, after
`bytes memory b = new bytes(64);`. -/
private def decodes (e : RawExpr) : Bool :=
  match (do
    let _ ← elabStmtsP C0
      [.declMemory (.named "bytes") "b" (some (.newArr (.named "bytes") (.num 64)))]
    Solidity.hoist C0 e : ElabM _) (LeadingCount.declares "#sliceDecode") ([], 0) {} with
  | .ok _ => true
  | .error _ => false

-- Production decodes there: the declaration stops neither the two requests nor the slice call.
#guard decodes (.call "abi.decode" [.name "b", .name "bytes"])
#guard decodes (.call abiDecodeName [.name "b", .name "bytes", .num 0, .num 1])
#guard decodes (.call "#sliceDecode" [.call "#sliceRaw" [.name "b", .num 0, .num 64], .name "bytes"])

/-- The depth of `boxTy`. -/
private def boxDepth : AbiTy → Option Nat
  | .val .bool => some 0
  | .fixed t 1 => (boxDepth t).map (· + 1)
  | _ => none

-- `BoxArm C0` at the depths two to five.
#guard (List.range 4).all fun n => match abiDecodeTy? C0 (boxes (n + 2)) with
  | some (t, T) => boxDepth t == some (n + 2) && reprStr T == reprStr (boxRaw (n + 2))
  | none => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.landed_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.landed_reached' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_reached
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.rankV2_outside' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rankV2_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.decodeBounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decodeBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.nested_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.decodeBounds_refined' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decodeBounds_refined
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.raw_opens' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raw_opens
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.uncounted_iff' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uncounted_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.pays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.slice_charged' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_charged
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice.uncounted_conflict' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uncounted_conflict

end Solidity.ElabKnotLaws.RankClosed.DecodeDeclaredSlice
