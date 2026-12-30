import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReservedOutputCharges

/-!
# Laws of reserved schemes at the second leading charge

`Reserved K r u c h` collects the conditions on the charges `c` of calls and `h` of heads: they are
equal, they are `r` at the names raised by `K` and `u` at the others, `u` is at most `r`, `K` raises no
name of `TryPushCodings.Written`, and it raises `#callValue`. `K` may read the scope. The charges are then
`DispatchReserve.charge` (`Reserved.call_eq`). If `u` is at most `r`, every `K` that raises `#callValue`
and no written name has such charges (`Reserved.of_charge`).

The leading charges are over `leadV2` with reserve 1 and the payment over `sliced hoistWeights.call`
with reserve 3.

* `leading_silent`, `payment_charges`, `outputsWithin`: the charge premises of
  `OutputRelation.outputsWithin_scoped` and its conclusion. Of the raised names they use `written`: so
  none is silent (`Reserved.disjoint`).
* `slices_iff`: `SliceCodings.Charges` at the leading charge holds in a scope exactly if the raised names
  are `Tied` there. The conditions of `Reserved` do not give it: `untied_fails` raises `abi.decode`
  without `#sliceDecode`, in the scope that declares `abi.decode`.
* `leading_outside`: where `#sliceDecode` is not declared, the leading value is the one over
  `LeadingCount.lead` with the same raised names.
* `callValue_conditions`: the conditions are met if only `#callValue` is raised.

`CallCodings.Uncounted` is not claimed: `DecodeDeclaredSlice.uncounted_iff` says where it fails. The raised
entry scheme is not treated here, and `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntrySchemeLaws
open Semantics ElabV2 ElabV3 ElabControlProof ElabAgree.HoistBuiltinDecreases RankPotential
open LoopPayment (hoistWeights)
open OutputCodings (Silent count)
open SlicePayment (cost sliced)
open TryPushCodings (Written)
open DispatchReserve (charge scheme value charges_low)
open DecodeDeclaredSlice (leadV2 leadV2_le_one leadV2_outside reservedV2 DeclaresSlice)
open DecodeLexLift (Undeclared)

/-- **The conditions** on the charges `c` of calls and `h` of heads: the names of `K` are raised to the
reserve `r`, and the others cost what `u` says. -/
structure Reserved (K : ElabScope → String → Prop) (r : Nat) (u c h : ElabScope → String → Nat) :
    Prop where
  head : ∀ sc f, h sc f = c sc f
  raised : ∀ sc f, K sc f → c sc f = r
  free : ∀ sc f, ¬ K sc f → c sc f = u sc f
  low : ∀ sc f, u sc f ≤ r
  written : ∀ sc f, Written f → ¬ K sc f
  callValue : ∀ sc, K sc callValueName

variable {K K' : ElabScope → String → Prop} {r : Nat} {u c h c' h' : ElabScope → String → Nat}
  {sc : ElabScope} {f : String}

/-- Every silent name is one that the passes write. -/
theorem silent_written (h : Silent f) : Written f := by
  rcases h with cast | rfl | bytes
  · exact .primitive (.inr (.inl cast))
  · exact .fixed (by decide)
  · exact .primitive (.inl bytes)

namespace Reserved

/-- **What the output laws need of the raised names**: none is silent. -/
theorem disjoint (R : Reserved K r u c h) (sc : ElabScope) (f : String) (s : Silent f) : ¬ K sc f :=
  R.written sc f (silent_written s)

/-- The conditions fix the charges of calls. -/
theorem call_eq (R : Reserved K r u c h) (sc : ElabScope) : c sc = charge (K sc) r (u sc) := by
  funext f
  unfold DispatchReserve.charge
  split
  · next k => rw [R.raised sc f k, Nat.max_eq_right (R.low sc f)]
  · next k => exact R.free sc f k

/-- They fix the charges of heads too. -/
theorem head_eq (R : Reserved K r u c h) (sc : ElabScope) : h sc = charge (K sc) r (u sc) :=
  (funext (R.head sc)).trans (R.call_eq sc)

/-- **No charge is above that of `#callValue`**, which is the reserve. -/
theorem le_callValue (R : Reserved K r u c h) (sc : ElabScope) (f : String) :
    c sc f ≤ r ∧ c sc callValueName = r := by
  refine ⟨?_, R.raised sc _ (R.callValue sc)⟩
  have := (DispatchReserve.charge_le (K := K sc) (r := r) (u sc) f).2
  have := R.low sc f
  rw [R.call_eq]; omega

/-- **Every such `K` has charges that meet the conditions**, if `u` is at most `r`:
`charge`, for calls and heads alike. -/
theorem of_charge (low : ∀ sc f, u sc f ≤ r) (written : ∀ sc f, Written f → ¬ K sc f)
    (callValue : ∀ sc, K sc callValueName) :
    Reserved K r u (fun sc => charge (K sc) r (u sc)) (fun sc => charge (K sc) r (u sc)) where
  head _ _ := rfl
  raised sc f k := (if_pos k).trans (Nat.max_eq_right (low sc f))
  free _ _ k := if_neg k
  low := low
  written := written
  callValue := callValue

end Reserved

/-! ## The output relation -/

private theorem leadV2_written (h : Written f) : leadV2 sc f = 0 := by
  have decoder : ∀ g ∈ ["abi.decode", abiDecodeName, "#sliceDecode"], g ∈ OutputCodings.coders := by
    decide
  exact (DecodeDeclaredSlice.leadV2_other fun hf => TryPushCodings.written_free h (decoder f hf)).trans
    (LeadingCount.lead_other (PassCodings.coding_unwritten h))

/-- **A written name keeps the leading charge zero**, in every scope. -/
theorem leading_written (L : Reserved K 1 leadV2 c h) (sc : ElabScope) (f : String)
    (w : Written f) : c sc f = 0 := (L.free sc f (L.written sc f w)).trans (leadV2_written w)

/-- **The leading charge is zero on silent names**, in every scope. -/
theorem leading_silent (L : Reserved K 1 leadV2 c h) (sc : ElabScope) (f : String)
    (s : Silent f) : c sc f = 0 := leading_written L sc f (silent_written s)

/-- **The payment agrees with `hoistWeights.call` on silent names and dominates it at every name.** -/
theorem payment_charges (P : Reserved K 3 (fun _ => sliced hoistWeights.call) c h) (sc : ElabScope) :
    (∀ f, Silent f → c sc f = hoistWeights.call f) ∧ ∀ f, hoistWeights.call f ≤ c sc f := by
  rw [P.call_eq]
  refine ReservedOutputCharges.charge_transfer (K sc) 3 _ _ (P.disjoint sc) (fun f s => ?_)
    OutputsPaymentCharges.sliced_landed
  have := OutputsPaymentCharges.sliced_silent f s
  have := OutputsPaymentCharges.sliced_landed f
  omega

/-- **Hoisting raises neither the weight, nor the leading count, nor the payment** of an expression in
any scope, at every measured knot. The two charges may raise different names. -/
theorem outputsWithin [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract)
    (L : Reserved K 1 leadV2 c h) (P : Reserved K' 3 (fun _ => sliced hoistWeights.call) c' h') :
    OutputsWithin (fun e a => Within C e a ∧ ∀ sc,
      count (c sc) a ≤ count (c sc) e ∧ cost (c' sc) a ≤ cost (c' sc) e) (knotWith μ C) :=
  OutputRelation.outputsWithin_scoped μ C c c' (leading_silent L)
    (fun sc => (payment_charges P sc).1) fun sc => (payment_charges P sc).2

/-! ## The slice charges -/

/-- What the slice charges ask of the names `K` raised in `sc`: `#sliceAt` is raised with `#sliceIndex`,
`#sliceDecode` with an `abi.decode` that `sc` declares, and a view only with `#sliceDecode` and where
`abi.decode` is declared and not raised. -/
structure Tied (K : String → Prop) (sc : ElabScope) : Prop where
  element : K "#sliceIndex" → K "#sliceAt"
  decode : K "abi.decode" → ¬ Undeclared sc "abi.decode" → K "#sliceDecode"
  view : K sliceViewName → K "#sliceDecode" ∧ ¬ K "abi.decode" ∧ ¬ Undeclared sc "abi.decode"

private theorem decode_free : leadV2 sc "abi.decode" = 0 ↔ ¬ Undeclared sc "abi.decode" := by
  rw [show leadV2 sc "abi.decode" = (CallCodings.coding sc "abi.decode").toNat from rfl,
    CallCodings.coding, show CallCodings.coders.contains "abi.decode" = true by decide,
    Bool.true_and, Undeclared]
  cases sc.funs.all (·.1 != "abi.decode") <;> simp

/-- **`SliceCodings.Charges` holds at the leading charge exactly where the raised names are tied.** The
names that are not raised satisfy it by `DecodeDeclaredSlice.slice_charges`. -/
theorem slices_iff (L : Reserved K 1 leadV2 c h) (sc : ElabScope) :
    SliceCodings.Charges (c sc) ↔ Tied (K sc) sc := by
  have base := DecodeDeclaredSlice.slice_charges sc
  have plain (f) (ne : f ≠ callValueName) : reservedV2 sc f = leadV2 sc f := if_neg ne
  have element := base.element
  have decode := base.decode
  rw [plain _ (by decide), plain _ (by decide)] at element
  rw [plain _ (by decide), plain _ (by decide), plain _ (by decide)] at decode
  have same : leadV2 sc "#sliceDecode" = leadV2 sc "abi.decode" := rfl
  have index : leadV2 sc "#sliceAt" = 0 :=
    (DecodeDeclaredSlice.leadV2_other (by decide)).trans (LeadingCount.lead_other (by decide))
  have low := leadV2_le_one sc "abi.decode"
  have free := decode_free (sc := sc)
  have at_ (f) : K sc f ∧ c sc f = 1 ∨ ¬ K sc f ∧ c sc f = leadV2 sc f :=
    (Classical.em (K sc f)).imp (fun k => ⟨k, L.raised sc f k⟩) fun k => ⟨k, L.free sc f k⟩
  have i := at_ "#sliceIndex"
  have a := at_ "#sliceAt"
  have d := at_ "abi.decode"
  have s := at_ "#sliceDecode"
  have v := at_ sliceViewName
  constructor
  · rintro ⟨element', decode'⟩
    refine ⟨fun k => ?_, fun k n => ?_, fun k => ⟨?_, ?_, ?_⟩⟩ <;> grind
  · rintro ⟨element', decode', view⟩
    constructor <;> grind

/-- **So it holds in every scope** if a view is never raised, `#sliceAt` is raised with `#sliceIndex` and
`#sliceDecode` with `abi.decode`. -/
theorem slices (L : Reserved K 1 leadV2 c h) (element : ∀ sc, K sc "#sliceIndex" → K sc "#sliceAt")
    (decode : ∀ sc, K sc "abi.decode" → K sc "#sliceDecode") (view : ∀ sc, ¬ K sc sliceViewName)
    (sc : ElabScope) : SliceCodings.Charges (c sc) :=
  (slices_iff L sc).mpr ⟨element sc, fun k _ => decode sc k, fun k => absurd k (view sc)⟩

/-- **`Reserved` alone does not give the slice charges**: raise `#callValue` and `abi.decode`. In the scope
that declares `abi.decode`, that name costs one and `#sliceDecode` nothing. -/
theorem untied_fails : ∃ K c, Reserved K 1 leadV2 c c ∧
    ¬ SliceCodings.Charges (c (LeadingCount.declares "abi.decode")) := by
  have R := Reserved.of_charge (K := fun _ f => f = callValueName ∨ f = "abi.decode") leadV2_le_one
    (fun _ f w k => k.elim (fun e => DispatchReserve.callable_written f w (.inl e)) fun e =>
      TryPushCodings.written_free w (e ▸ by decide)) fun _ => .inl rfl
  exact ⟨_, _, R, fun S => absurd (((slices_iff R _).mp S).decode (.inr rfl) (by decide)) (by decide)⟩

/-! ## Scopes that do not declare `#sliceDecode` -/

/-- **The leading value over `leadV2` is the one over `LeadingCount.lead`** at every call, where `sc` does
not declare `#sliceDecode` and both raise the same names. -/
theorem leading_outside (L : Reserved K 1 leadV2 c h) (L' : Reserved K 1 LeadingCount.lead c' h')
    (out : ¬ DeclaresSlice sc) (i : Call) :
    value (fun sc => scheme (c sc) (h sc) .leading) i sc =
      value (fun sc => scheme (c' sc) (h' sc) .leading) i sc := by
  have same : scheme (c sc) (h sc) .leading = scheme (c' sc) (h' sc) .leading := by
    rw [L.call_eq, L.head_eq, L'.call_eq, L'.head_eq, leadV2_outside out]
  cases i <;> simp only [value, same]

/-! ## The conditions can be met -/

/-- **If only `#callValue` is raised, the conditions are met**, by `charge` for calls and heads: over
`leadV2` (these charges are `reservedV2`), over `LeadingCount.lead`, as `leading_outside` takes it, and by
the payment. That name is tied in every scope. -/
theorem callValue_conditions :
    let K : ElabScope → String → Prop := fun _ => (· = callValueName)
    let raise (r : Nat) (u : ElabScope → String → Nat) := fun sc => charge (K sc) r (u sc)
    Reserved K 1 leadV2 reservedV2 reservedV2 ∧
    Reserved K 1 LeadingCount.lead (raise 1 LeadingCount.lead) (raise 1 LeadingCount.lead) ∧
    Reserved K 3 (fun _ => sliced hoistWeights.call) (raise 3 fun _ => sliced hoistWeights.call)
      (raise 3 fun _ => sliced hoistWeights.call) ∧
    ∀ sc, Tied (K sc) sc := by
  have free (_ : ElabScope) (f : String) (w : Written f) : f ≠ callValueName :=
    fun e => DispatchReserve.callable_written f w (.inl e)
  exact ⟨.of_charge leadV2_le_one free fun _ => rfl,
    .of_charge (fun _ f => (charges_low f).1) free fun _ => rfl,
    .of_charge (fun sc f => (charges_low (sc := sc) f).2) free fun _ => rfl,
    fun _ => ⟨fun k => absurd k (show "#sliceIndex" ≠ callValueName by decide),
      fun k => absurd k (show "abi.decode" ≠ callValueName by decide),
      fun k => absurd k (show sliceViewName ≠ callValueName by decide)⟩⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySchemeLaws.outputsWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outputsWithin
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySchemeLaws.slices_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySchemeLaws.untied_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms untied_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySchemeLaws.leading_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySchemeLaws.callValue_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_conditions

end Solidity.ElabKnotLaws.RankClosed.EntrySchemeLaws
