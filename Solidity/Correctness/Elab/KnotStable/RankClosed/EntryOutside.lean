import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsideClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing

/-!
# The Outside cut agreement where some names do not pay

The rank is `pair (pair (value A) (value B)) q`, with `DispatchReserve.value` at two scope-dependent
schemes `A` and `B` and any last component `q`. `OutsideClosed.outsideAgree_of_pays` asks every callee to
pay. Here an undeclared callee need not pay if it is `Unpaid`: a name of
`TryPushCodings.Written`, or `#sliceV`. Every theorem is for all contracts and all `FreshNames`.

* `Transfers C q` is what is asked of `q`: the landed comparisons (`Keeps`) and, if a fresh name spells
  `#callValue`, the inequality `CapturePays`. `callValue_outside` and `nested_cut_agree` are the landed
  agreements, at `#callValue` and at another undeclared callee, with such a `q` last.
* `Reserved r R sc` is what is asked of `A` and `B`, each with its own reserve `r`. An undeclared name that
  is not `Unpaid`, such as `#callValue`, then pays (`Reserved.pays`), so `OutsideClosed.kept` and
  `DispatchReserve.dispatch_noRise` apply.
* `Residual` is what is left: the cut agreement at an undeclared `Unpaid` callee, in the contexts where it
  is of function type. In the others both runs refuse the call (`untyped_run`). `residual_of_shapes` has
  it from the bounds of `NestedOrdinaryOutside.Shapes` there.
* `outsideAgree_iff`: under these conditions `OutsideAgree` holds if and only if `Residual` does, so the
  residual asks no more than needed; `outsideAgree` is the direction to use. `outsideAgree_iff_of_kept` is
  the same for any two leading components, in place of schemes, from the conditions at `#callValue` and
  the bounds at the other names that are not `Unpaid`.
* `entry_outside` is the case of the entry charges: `A` is `RaisedEntry.entry` with reserve 1 at
  `DecodeDeclaredSlice.leadV2`, `B` is `RaisedEntry.payment`, and `q` is any component with the
  transfers, such as `ReasonTrailing.trailing C` (`trailing_transfers`). `entry_reserved` serves other
  bounded charges, `LeadingCount.lead` included. `Residual` at the entry charges is not decided here.

**`Residual` can be false under these conditions.** Where the head of an `Unpaid` name is free at both
schemes and `B` charges a function in scope, the bounds of `residual_of_shapes` fail in every contract
(`free_candidate_fails`). The `#guard` at the end runs such a parent, at two schemes that are `Reserved`: a
call through a local named `bool8` whose only candidate is `#sliceCopy`. The measured knot returns and its
cut an error, so by evaluation `Residual` is false for that contract, with the default fresh names; no
theorem here states that. Those schemes are computable stand-ins, not the entry charges. At the entry
charges the bounds fail at the same callee (`entry_candidate_fails`), so `residual_of_shapes` does not give
the residual there. All hypotheses hold at `DispatchReserve.raised`, where every name pays (an example).
The conditions are meant for the plan step `et3r-rank-open-discharge`, which is to choose `A`, `B` and `q`.
No final rank is chosen here, and nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryOutside
open Semantics ElabV2 CallArm ElabAgree ElabAgree.CallDispatchConditional
open DispatchReserve (Scheme Light Pays Head value)
open FreshCallValue (CutAgrees Undeclared Keeps CapturePays)
open NestedCallValueOutside (AgreesUndeclared Kept)
open NestedOrdinaryOutside (NestedLow Shapes)
open StatementLexLift (rel_iff)
open TryPushCodings (Written)

local notation "pair" => StatementLexLift.pair

variable [FreshNames] {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {t rn sf : Bool}

/-! ## The last component -/

/-- **What is asked of the last component `q`.** -/
structure Transfers (C : Contract) (q : Call → ElabScope → Nat) : Prop where
  /-- What the landed potential puts below an undeclared call, `q` does too. -/
  keeps : Keeps C q
  /-- At a clash the captured call `#callValue(as…)` lies below its parent `#callValue(e, as…)`. -/
  pays : (∃ n, seName n = callValueName) → CapturePays C q

/-- `FreshCallValue.refined C` has them. -/
theorem refined_transfers (C : Contract) : Transfers C (FreshCallValue.refined C) :=
  ⟨FreshCallValue.refined_keeps C, fun _ => FreshCallValue.refined_pays C⟩

section Trailing
variable {c m q : Call → ElabScope → Nat}

/-- **The agreement at the callee `#callValue`**, where neither `c` nor `m` rises at a reached call, or `c`
drops: `NestedCallValueOutside.refined_outside` at any `q` with the transfers. -/
theorem callValue_outside (T : Transfers C q)
    (keep : ∀ e as res w rn sf sc, Undeclared sc → Kept C c m sc e as res w rn sf) :
    AgreesUndeclared C (pair (pair c m) q) :=
  NestedCallValueOutside.nested_outside fun e as res w rn sf sc h =>
    (keep e as res w rn sf sc h).map₂
      (NestedCallValueOutside.clauses_of_keeps (sf := sf) T.keeps T.pays h)
      fun _ front low => front.imp_right fun front => .inr ⟨front.1, front.2, low⟩

/-- **The agreement at another undeclared callee**, at any knot, from the bounds on the shapes:
`OrdinaryOutsideRefined.nested_cut_agree` at any `q` that keeps the landed comparisons. -/
theorem nested_cut_agree (keeps : Keeps C q) (k : DecodeKnot C)
    (h : sc.funs.all (·.1 != f) = true) (hf : f ≠ callValueName)
    (keep : Shapes C sc f args res (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
      (m (.callRet f args res w t false rn sf) sc))) :
    CutAgrees C (pair (pair c m) q) k (.callRet f args res w t false rn sf) sc := by
  intro st memo
  have landed (k' : DecodeKnot C) := NestedOrdinaryOutside.nested_cut_agree (w := w) (t := t)
    (rn := rn) (sf := sf) k' ⟨rfl, h⟩ hf keep st memo
  refine (landed k).trans (.trans ?_ (landed _).symm)
  refine congrArg (fun k => knotF C k (.callRet f args res w t false rn sf) sc st memo) ?_
  refine cut_congr fun i sc' low => (if_pos (Prod.lex_def.mpr ?_)).symm
  exact (Prod.lex_def.mp low).imp_right fun ⟨same, inner⟩ => ⟨same, rel_iff.mpr <|
    (rel_iff.mp inner).imp_right fun ⟨tie, low⟩ =>
      ⟨tie, keeps f args res w t rn sf sc h i sc' same low⟩⟩

end Trailing

/-! ## Contexts without a dispatch -/

omit [FreshNames] in
private theorem ctx_bind {γ : Type} (g : ECtx → ElabM γ) (st : ECtx × Nat) (memo : CallMemo) :
    (ctx >>= g) sc st memo = g st.1 sc st memo := rfl

omit [FreshNames] in
private theorem pure_run {β γ : Type} (a : β) (g : β → ElabM γ) (st : ECtx × Nat) (memo : CallMemo) :
    (pure a >>= g) sc st memo = g a sc st memo := rfl

/-- The core of `untyped_run`: no function in scope is found. -/
private theorem untyped_core (rc : ElabRec C) (h : sc.funs.all (·.1 != f) = true)
    (hf : f ≠ callValueName) {st : ECtx × Nat} (memo : CallMemo)
    (untyped : fnTyOf? C st.1 f = none) :
    elabCallRetCore C rc f args res w t false rn sf sc st memo =
      .error s!"{f} is not a function declared before this one" := by
  let refused : ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)) :=
    throw s!"{f} is not a function declared before this one"
  have index : sc.funs.findIdx? (·.1 == f) = none :=
    List.findIdx?_eq_none_iff.mpr fun x hx => by have := List.all_eq_true.mp h x hx; simp_all
  have plain : (!false && f == callValueName) = false := by simp [hf]
  have outside : (!false && sc.funs.all (·.1 != f)) = true := by simpa using h
  unfold elabCallRetCore
  refine (read_at (g := fun _ => refused) ?_).trans rfl
  rw [plain, outside, if_neg Bool.false_ne_true, pure_bind, if_pos rfl]
  refine (ctx_bind ..).trans ?_
  rw [untyped]
  refine (pure_run ..).trans ?_
  iterate 2 refine (read_at (g := fun _ => refused) ?_).trans rfl
  refine (congrFun (congrFun (congrFun (if_neg Bool.false_ne_true) sc) st) memo).trans ?_
  conv in (occs := 1) (List.findIdx? _ _) => rw [index]
  rfl

/-- **Where an undeclared `f` other than `#callValue` is not of function type its call is refused**, at
any knot. -/
theorem untyped_run (k : DecodeKnot C) (h : sc.funs.all (·.1 != f) = true)
    (hf : f ≠ callValueName) {st : ECtx × Nat} (memo : CallMemo)
    (untyped : fnTyOf? C st.1 f = none) :
    knotF C k (.callRet f args res w t false rn sf) sc st memo =
      .error s!"{f} is not a function declared before this one" := by
  have none : sc.funs.find? (·.1 == f) = none :=
    List.find?_eq_none.mpr fun x hx => by have := List.all_eq_true.mp h x hx; simp_all
  change (CallMemo.enter (_ && ((sc.funs.find? _).map _).getD false) _ _ >>= fun entry =>
    elabCallRetCore C (rec C k) f args res w t false rn sf >>= fun out =>
      CallMemo.leave entry >>= fun _ => pure out) sc st memo = _
  rw [none, Option.map_none, Option.getD_none, Bool.and_false]
  exact congrArg (Except.bind · _) (untyped_core _ h hf memo untyped)

/-! ## The names left out -/

/-- **The names that need not pay** where they are undeclared: those that the passes write, and `#sliceV`. -/
def Unpaid (f : String) : Prop := Written f ∨ f = sliceViewName

omit [FreshNames] in
/-- `#callValue` is not one of them. -/
theorem callValue_paid : ¬ Unpaid callValueName := fun h => h.elim
  (DispatchReserve.callable_written _ · (.inl rfl)) (by decide)

/-- **The residual**: the cut agreement at an undeclared `Unpaid` callee, in the contexts where it is
of function type. -/
def Residual (C : Contract) (p : Call → ElabScope → (Nat × Nat) × Nat) : Prop :=
  ∀ f args res w t rn sf sc, sc.funs.all (·.1 != f) = true → Unpaid f →
    ∀ (st : ECtx × Nat) (memo : CallMemo), (fnTyOf? C st.1 f).isSome = true →
      let k := knotWith (ElabV3.weightedRank C p) C
      let i := Call.callRet f args res w t false rn sf
      knotF C k i sc st memo =
        knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p i sc) k) i sc st memo

section Assembly
variable {c m q : Call → ElabScope → Nat}

/-- The residual from the bounds on the shapes at these callees. -/
theorem residual_of_shapes (keeps : Keeps C q)
    (low : ∀ f args res w t rn sf sc, sc.funs.all (·.1 != f) = true → Unpaid f →
      Shapes C sc f args res (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
        (m (.callRet f args res w t false rn sf) sc))) :
    Residual C (pair (pair c m) q) := fun f args res w t rn sf sc h left st memo _ =>
  nested_cut_agree keeps _ h (fun e => callValue_paid (e ▸ left))
    (low f args res w t rn sf sc h left) st memo

/-- **`OutsideAgree` is exactly the residual**, for any two leading components that are kept at
`#callValue` and at the other paid names. -/
theorem outsideAgree_iff_of_kept (T : Transfers C q)
    (callValue : ∀ e as res w rn sf sc, Undeclared sc → Kept C c m sc e as res w rn sf)
    (ordinary : ∀ f args res w t rn sf sc, f ≠ callValueName → sc.funs.all (·.1 != f) = true →
      ¬ Unpaid f → Shapes C sc f args res
        (NestedLow c m sc (c (.callRet f args res w t false rn sf) sc)
          (m (.callRet f args res w t false rn sf) sc))) :
    OutsideAgree C (pair (pair c m) q) ↔ Residual C (pair (pair c m) q) := by
  refine ⟨fun all f args res w t rn sf sc h _ st memo _ => all f args res w t rn sf sc h st memo,
    fun left => NestedCallValueOutside.outsideAgree_of_ordinary
      (fun f args res w t rn sf sc hf h => ?_) (callValue_outside T callValue)⟩
  by_cases paid : Unpaid f
  · intro st memo
    cases typed : fnTyOf? C st.1 f with
    | none => exact (untyped_run _ h hf memo typed).trans (untyped_run _ h hf memo typed).symm
    | some => exact left f args res w t rn sf sc h paid st memo (by rw [typed]; rfl)
  · exact nested_cut_agree T.keeps _ h hf (ordinary f args res w t rn sf sc hf h paid)

end Assembly

/-! ## Two reserved schemes -/

/-- **What is asked of a scheme with reserve `r`** in the scope `sc`: atoms and operators but `**` are
free, `r` bounds the call of every name that a dispatch writes and every head, and the head of an
undeclared name costs `r`, unless it is `Unpaid`. -/
structure Reserved (r : Nat) (R : Scheme) (sc : ElabScope) : Prop where
  light : Light R
  call : ∀ g, Head sc g → R.w.call g ≤ r
  head : ∀ g, R.head g ≤ r
  reserve : ∀ f, sc.funs.all (·.1 != f) = true → ¬ Unpaid f → r ≤ R.head f

variable {A B : ElabScope → Scheme} {r r' : Nat} {q : Call → ElabScope → Nat}

/-- **An undeclared name that is not `Unpaid` pays**, `#callValue` among them. -/
theorem Reserved.pays {R : Scheme} (a : Reserved r R sc) (h : sc.funs.all (·.1 != f) = true)
    (paid : ¬ Unpaid f) : Pays R sc f :=
  ⟨a.light, fun g hg => Nat.le_trans (a.call g hg) (a.reserve f h paid),
    fun g => Nat.le_trans (a.head g) (a.reserve f h paid)⟩

/-- **`OutsideAgree` at two reserved schemes is exactly the residual.** -/
theorem outsideAgree_iff (a : ∀ sc, Reserved r (A sc) sc) (b : ∀ sc, Reserved r' (B sc) sc)
    (T : Transfers C q) :
    OutsideAgree C (pair (pair (value A) (value B)) q) ↔
      Residual C (pair (pair (value A) (value B)) q) :=
  outsideAgree_iff_of_kept T
    (fun _ _ _ _ _ _ sc h =>
      OutsideClosed.kept ((a sc).pays h callValue_paid) ((b sc).pays h callValue_paid))
    fun _ _ _ _ _ _ _ sc _ h paid => NestedOrdinaryOutside.nested_of_leading
      (DispatchReserve.dispatch_noRise ((a sc).pays h paid))
      (DispatchReserve.dispatch_noRise ((b sc).pays h paid))

/-- **`OutsideAgree` at two reserved schemes**, from the residual. -/
theorem outsideAgree (a : ∀ sc, Reserved r (A sc) sc) (b : ∀ sc, Reserved r' (B sc) sc)
    (T : Transfers C q) (left : Residual C (pair (pair (value A) (value B)) q)) :
    OutsideAgree C (pair (pair (value A) (value B)) q) :=
  (outsideAgree_iff a b T).mpr left

/-- `DispatchReserve.raised` is reserved, where `r` bounds the charges. -/
private theorem raised_reserved {K : String → Prop} {u : ElabScope → String → Nat}
    {p : DispatchReserve.Part} (low : ∀ g, u sc g ≤ r) :
    Reserved r (DispatchReserve.raised K r u p sc) sc := by
  have P := DispatchReserve.raised_pays (K := K) (p := p) low
  have top (f) : (DispatchReserve.raised K r u p sc).head f = r := by
    simp only [DispatchReserve.raised, DispatchReserve.scheme_call]; exact Nat.max_eq_right (low f)
  exact ⟨(P "").light, fun g hg => Nat.le_trans ((P "").call g hg) (Nat.le_of_eq (top "")),
    fun g => Nat.le_of_eq (top g), fun f _ _ => Nat.le_of_eq (top f).symm⟩

-- The hypotheses can be met together, the residual included: `OutsideClosed.outsideAgree_raised` again.
example (K : String → Prop) (C : Contract) :
    OutsideAgree C (pair (pair (value (DispatchReserve.raised K 1 LeadingCount.lead .leading))
      (value (DispatchReserve.raised K 3 (fun _ => LoopPaymentV2.charges) .payment)))
      (FreshCallValue.refined C)) := by
  have pays (sc) (f) := (DispatchReserve.final_pays (K := K) sc f).2
  exact outsideAgree
    (fun sc => raised_reserved fun g => (DispatchReserve.charges_low (sc := sc) g).1)
    (fun sc => raised_reserved fun g => (DispatchReserve.charges_low (sc := sc) g).2)
    (refined_transfers C) <| residual_of_shapes (refined_transfers C).keeps
      fun f _ _ _ _ _ _ sc _ _ => NestedOrdinaryOutside.nested_of_leading
        (DispatchReserve.dispatch_noRise (pays sc f).1) (DispatchReserve.dispatch_noRise (pays sc f).2)

/-- **The entry charges are reserved**, where `r` bounds what they are made from. -/
theorem entry_reserved {u : ElabScope → String → Nat} {p : DispatchReserve.Part}
    (low : ∀ g, u sc g ≤ r) : Reserved r (RaisedEntry.entry r u p sc) sc := by
  have le (g) := (DispatchReserve.charge_le (K := RaisedEntry.Raised sc) (r := r) (u sc) g).2
  refine ⟨DispatchReserve.scheme_light .., fun g _ => ?_, fun g => ?_, fun f h paid => ?_⟩ <;>
    simp only [RaisedEntry.entry, DispatchReserve.scheme_call]
  iterate 2 have := le g; have := low g; omega
  rw [DispatchReserve.charge, if_pos ((RaisedEntry.raised_undeclared h).resolve_right paid)]; omega

/-- `ReasonTrailing.trailing C` has the transfers. -/
theorem trailing_transfers (C : Contract) : Transfers C (ReasonTrailing.trailing C) :=
  ⟨ReasonTrailing.trailing_keeps C, fun _ => ReasonTrailing.trailing_pays C⟩

/-- **`OutsideAgree` at the entry charges is exactly its residual**, for any last component with the
transfers. The leading charge is `leadV2`. -/
theorem entry_outside (T : Transfers C q) :
    let p := pair (pair (value (RaisedEntry.entry 1 DecodeDeclaredSlice.leadV2 .leading))
      (value RaisedEntry.payment)) q
    OutsideAgree C p ↔ Residual C p :=
  outsideAgree_iff (fun sc => entry_reserved (DecodeDeclaredSlice.leadV2_le_one sc))
    (fun sc => entry_reserved fun g => (DispatchReserve.charges_low (sc := sc) g).2) T

/-! ## Where the residual fails -/

/-- **The bounds on the shapes fail at a call `f()` whose head is free at both schemes**, with a result and
below the top, if `B` charges a function `g` in scope: `OutsideClosed.held_candidate_fails` at any two
schemes, `B` light. So the premise of `residual_of_shapes` is false where such an `f` is `Unpaid` and
undeclared. -/
theorem free_candidate_fails {g : String} (b : Light (B sc))
    (freeA : (A sc).head f = 0) (freeB : (B sc).head f = 0) (top : sc.top = false)
    (scope : sc.funs.any (·.1 == g) = true) (charged : 0 < (B sc).w.call g) (x : Var × PrimTy) :
    ¬ Shapes C sc f [] (some x) (NestedLow (value A) (value B) sc
      (value A (.callRet f [] (some x) w t false rn sf) sc)
      (value B (.callRet f [] (some x) w t false rn sf) sc)) := fun low => by
  have none : DispatchNames [] := fun _ h => nomatch h
  rcases low.candidate top g [] scope none rfl with low | ⟨-, low⟩
  · have free : value A (.callRet f [] (some x) w t false rn sf) sc = 0 := by
      simp [value, freeA, ElabV3.exprPotentials]
    exact absurd (free ▸ low) (Nat.not_lt_zero _)
  · have := (DispatchReserve.dispatch_iff b none none x g).mp low
    omega

/-- **At the entry charges the bounds fail** at `bool8()`, where `#sliceCopy` is in scope. -/
theorem entry_candidate_fails (top : sc.top = false)
    (scope : sc.funs.any (·.1 == "#sliceCopy") = true) (x : Var × PrimTy) :
    let c := value (RaisedEntry.entry 1 DecodeDeclaredSlice.leadV2 .leading)
    let m := value RaisedEntry.payment
    ¬ Shapes C sc "bool8" [] (some x) (NestedLow c m sc
      (c (.callRet "bool8" [] (some x) w t false rn sf) sc)
      (m (.callRet "bool8" [] (some x) w t false rn sf) sc)) := by
  have free : ¬ RaisedEntry.Raised sc "bool8" := RaisedEntry.raised_written (.type .bool 8)
  refine free_candidate_fails (DispatchReserve.scheme_light ..) ?_ ?_ top scope ?_ x <;>
    simp only [RaisedEntry.entry, DispatchReserve.scheme_call]
  · rw [DispatchReserve.charge, if_neg free, DecodeDeclaredSlice.leadV2_other (by decide),
      LeadingCount.lead_other (by decide)]
  · rw [DispatchReserve.charge, if_neg free]; decide
  · exact Nat.lt_of_lt_of_le (by decide) (DispatchReserve.charge_le (r := 3) _ "#sliceCopy").1

/-- A computable scheme where a call and a head cost the same: the charges `u`, raised to `r` at the
undeclared names other than `bool8`, a name of `Written`. -/
private def spare (r : Nat) (u : ElabScope → String → Nat) (p : DispatchReserve.Part)
    (sc : ElabScope) : Scheme :=
  let cost f := if sc.funs.all (·.1 != f) && f != "bool8" then r else u sc f
  DispatchReserve.scheme cost cost p

private theorem spare_reserved {u : ElabScope → String → Nat} {p : DispatchReserve.Part}
    (low : ∀ g, u sc g ≤ r) : Reserved r (spare r u p sc) sc := by
  refine ⟨DispatchReserve.scheme_light .., fun g _ => ?_, fun g => ?_, fun f h paid => ?_⟩ <;>
    simp only [spare, DispatchReserve.scheme_call]
  iterate 2 split <;> first | exact Nat.le_refl _ | exact low g
  have : f ≠ "bool8" := fun e => paid (.inl (e ▸ .type .bool 8))
  rw [if_pos (by simp [h, this])]; exact Nat.le_refl _

-- The schemes of the run below meet the conditions, so `Residual` is all that is left there.
example (C : Contract) :
    let p := pair (pair (value (spare 1 LeadingCount.lead .leading))
      (value (spare 3 (fun _ => LoopPaymentV2.charges) .payment))) (FreshCallValue.refined C)
    OutsideAgree C p ↔ Residual C p :=
  outsideAgree_iff (fun sc => spare_reserved fun g => (DispatchReserve.charges_low (sc := sc) g).1)
    (fun sc => spare_reserved fun g => (DispatchReserve.charges_low (sc := sc) g).2) (refined_transfers C)

-- `x0 = f()` through a local `f` of function type, where the only candidate is `#sliceCopy`. For `f` named
-- `bool8` the measured knot returns, and cut below this parent it does not; named `h`, both return.
#guard
  let agrees (f : String) : Bool × Bool :=
    let d : FunDecl := { params := [], rets := [("r", .prim .uint)], body := [] }
    let C : Contract := { vars := [], funs := [("#sliceCopy", d)] }
    let μ := ElabV3.weightedRank C (pair (pair (value (spare 1 LeadingCount.lead .leading))
      (value (spare 3 (fun _ => LoopPaymentV2.charges) .payment))) (FreshCallValue.refined C))
    let sc : ElabScope := { funs := C.funs, top := false }
    let i : Call := .callRet f [] (some (.fresh "x" 0, .uint)) 256 false false false false
    let runs (k : DecodeKnot C) : Bool :=
      (knotF C k i sc ([(f, .val .uint 256 [("#" ++ (FunDecl.sigTy? C d).getD "", 1)]),
        ("x0", .val .uint 256 [])], 0) {}).isOk
    (runs (knotWith μ C), runs (cut μ (μ i sc) (knotWith μ C)))
  agrees "bool8" == (true, false) && agrees "h" == (true, true)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.callValue_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callValue_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.nested_cut_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_cut_agree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.untyped_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms untyped_run
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.residual_of_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms residual_of_shapes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.outsideAgree_iff_of_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_iff_of_kept
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.outsideAgree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.outsideAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outsideAgree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.entry_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_outside
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.free_candidate_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms free_candidate_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryOutside.entry_candidate_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_candidate_fails

end Solidity.ElabKnotLaws.RankClosed.EntryOutside
