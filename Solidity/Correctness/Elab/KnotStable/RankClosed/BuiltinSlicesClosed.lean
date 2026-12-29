import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceNested
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer

/-!
# The slices field at the common reserved rank

`slices` proves the field `RankCompose.OpenRoutes.slices` at `rank C`: the components
`DispatchReserve.value` of the leading and the payment schemes, then
`FreshCallValue.refined C`. The proof is conditional; `Goals.elabKernelTotal` is not proved here.

Its hypotheses are

* `ScopedEntryRoute.MemberScoped` and `OutputsWithin` for the output relation `R`, and `Within C`
  for each output;
* `SliceNested.RawBounds` at the three components;
* `Requested C R`: the request bound, and the last component of the held index and of a local
  prelude statement when the first two components tie;
* `Reserved R`: the first two components at the held index and in the copy loop;
* `RewrittenPrelude C`: the prelude statements that make a call through an expression.

Proved here: `copy_trailing`, the last component in the copy loop under `ElementCopy`, and
`local_le`, the first two components at every `LocalStmt` that is not `Rewritten`.

**The residual.** A reserved scheme charges a call statement with any other callee as a call of
`#callValue`. `SliceCodings.LocalStmt` admits such a statement, and `rewritten_rises` gives one
that is not below its opening call. That statement is not shown to be in a prelude, nor excluded
from one: `inlineSliceOpen` is opaque to the kernel. So the comparison stays a hypothesis at its
original site, where the bounds require it (`rewrittenPrelude_of_bounds`).
`rewrittenPrelude_of_agrees` discharges it from `SliceRawOpenTransfer.RawOpenAgrees`, which is not
proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional RankCompose
open DispatchReserve (Part Scheme value held roots weight_le)
open FreshCallValue (refined)
open RankPotential (Within hoistCost stmtCost weight weights unit binary)
open SliceCodings (LocalStmt LocalRoot)
open SliceNested (RawBounds)
open StatementLexLift (pair rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}

/-- The leading component: the coding count with the reserve of `#callValue`. -/
noncomputable abbrev lead : Call → ElabScope → Nat := value DispatchReserve.leading
/-- The payment component: the loop payment with the reserve of `#callValue`. -/
noncomputable abbrev paid : Call → ElabScope → Nat := value DispatchReserve.payment
/-- **The common reserved rank.** -/
noncomputable abbrev rank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair lead paid) (refined C)

private theorem below {i j : Call} (first : lead i sc ≤ lead j sc) (second : paid i sc ≤ paid j sc)
    (last : lead i sc = lead j sc → paid i sc = paid j sc → refined C i sc < refined C j sc) :
    WellFoundedRelation.rel (rank C i sc) (rank C j sc) := by
  rcases Nat.lt_or_eq_of_le first with drop | tie
  · exact rel_iff.mpr (.first (rel_iff.mpr (.first drop)))
  rcases Nat.lt_or_eq_of_le second with drop | tie'
  · exact rel_iff.mpr (.first (rel_iff.mpr (.inr ⟨tie, drop⟩)))
  · exact rel_iff.mpr (.inr ⟨Prod.ext tie tie', last tie tie'⟩)

section Copy
open scoped RankPotential
open RankPotential

/-- The last component drops from a dedicated copy to each statement of its loop, when the element
copy has one of the shapes of `ElementCopy`. -/
theorem copy_trailing {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt}
    (T : RawTy) (L j r : String) (h : inlineSliceOpen t view = .ok (v, pre))
    (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy) :
    ∀ s ∈ sliceCopyBody v T L j r copy,
      refined C (.stmt s) sc < refined C (.hoist (.call "#sliceCopy" [view])) sc := by
  intro s hs
  refine RefinedPotential.transfer_hoist ?_
  change stmtCost C sc s < hoistCost C (.call "#sliceCopy" [view])
  have := slice_open_weight (C := C) h
  have add := sliceAdd_weight (C := C) v.off (.name j)
  rw [SliceDecodeCosts.call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
  simp only [weights, weight, unit] at *
  revert s
  cases hc <;>
    simp only [sliceCopyBody, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true] <;>
    exact ⟨by statement_cost, by statement_cost, by statement_cost, by statement_cost⟩

end Copy

section Local
variable {b i j : RawExpr}

/-- A call statement that `DispatchReserve.roots` reads as a call of `#callValue`. -/
def Rewritten (s : RawStmt) : Prop :=
  ∃ e as, s = .call e as ∧ (∀ f, e ≠ .name f) ∧ roots s = [.call callValueName (e :: as)]

variable {r : Nat} {u : ElabScope → String → Nat} {p : Part}

private theorem root_le {a : RawExpr} (h : LocalRoot b i j a) (f : String) (rest : List RawExpr) :
    exprPotential (held r u p sc).w a ≤
      exprPotential (held r u p sc).w (.call f (.call "#sliceRaw" [b, i, j] :: rest)) := by
  have checked : LocalStmt b i j (.require a) := ⟨rfl, by
    simpa only [statementCallExprs, RawStmt.exprs, List.forall_mem_singleton] using h⟩
  cases p with
  | payment =>
    refine Nat.le_trans ?_ (SliceNested.local_payment checked f rest)
    exact Nat.le_trans ((LoopCodings.peak_le.mp (Nat.le_refl _)).1 a (.head _))
      (Nat.le_add_right _ _)
  | leading =>
    refine Nat.le_trans ?_ (Nat.le_trans (SliceCodings.local_bounds (default : Contract) sc
      (DispatchReserve.charge (· = callValueName) r (u sc)) f rest checked).1 ?_)
    · exact (EncoderCodings.stmtCount_le.mp (Nat.le_refl _)).1 a (.head _)
    · exact part_potential_le (OutputCodings.callWeights _) _ _ (.head _)

private theorem head_le {f : String} : (held r u p sc).head f ≤ (held r u p sc).w.call f := by
  simp only [held, DispatchReserve.scheme_call, DispatchReserve.charge]
  split <;> simp

/-- Neither component of the reserve rises at a local prelude statement, unless the statement is
`Rewritten`. -/
theorem local_le {s : RawStmt} (h : LocalStmt b i j s) (plain : ¬ Rewritten s) (f : String)
    (rest : List RawExpr) : value (held r u p) (.stmt s) sc ≤
      value (held r u p) (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest))) sc := by
  have loops : ElabLoopMeasure.stmtCount s = 0 := by
    have := h.1
    cases s <;> simp_all only [RawStmt.blocks, ElabLoopMeasure.stmtCount, List.cons_ne_nil]
  change (held r u p sc).weight s + _ * ElabLoopMeasure.stmtCount s ≤ _
  rw [loops, Nat.mul_zero, Nat.add_zero]
  have own (a) (ha : a ∈ statementCallExprs s) := root_le (r := r) (u := u) (p := p) (sc := sc)
    (h.2 a ha) f rest
  refine weight_le.mpr ⟨fun a ha => own a ?_, ?_, by simp [h.1]⟩
  · unfold statementCallExprs; split <;> first | exact .tail _ ha | exact ha
  have args {e : RawExpr} {as : List RawExpr} (same : s = .call e as) :
      exprPotentials (held r u p sc).w as ≤
        exprPotential (held r u p sc).w (.call f (.call "#sliceRaw" [b, i, j] :: rest)) :=
    potentials_le _ _ _ fun a ha => own a (by
      subst same; unfold statementCallExprs
      split <;> first | exact .tail _ (.tail _ ha) | exact .tail _ ha)
  have free {n m : String} (h : builtinMember n m = true) :
      (held r u p sc).head (n ++ "." ++ m) = 0 := by
    refine Eq.trans (DispatchReserve.scheme_call _).2 (if_neg fun same => ?_)
    simp only [builtinMember, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
      exact absurd same (by decide)
  by_cases call : ∃ e as, s = .call e as
  · obtain ⟨e, as, rfl⟩ := call
    have inner := args rfl
    by_cases named : ∃ g, e = .name g
    · obtain ⟨g, rfl⟩ := named
      refine Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_right head_le _) (own _ (.head _)),
        Nat.zero_le _⟩
    have other := fun shape => plain ⟨e, as, rfl, fun g same => named ⟨g, same⟩, shape⟩
    unfold roots at other ⊢
    split
    · rename_i same; cases same; exact absurd ⟨_, rfl⟩ named
    · rename_i same; cases same
      split
      · rename_i member
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_of_eq
          ((congrArg (· + _) (free member)).trans (Nat.zero_add _))) inner, Nat.zero_le _⟩
      · rename_i member
        split
        · exact Nat.zero_le _
        · rename_i known
          exact absurd (by simp only [member, known, if_false, Bool.false_eq_true]) other
    · rename_i same; cases same
      split
      · exact Nat.zero_le _
      · rename_i known
        exact absurd (by split <;> simp_all) other
    · rename_i same; cases same
      exact absurd (by split <;> simp_all) other
    · exact Nat.zero_le _
  · have none : roots s = [] := by
      cases s <;> first | rfl | exact absurd ⟨_, _, rfl⟩ call
    rw [none]; exact Nat.zero_le _

/-- **`LocalStmt` alone does not bound a rewritten call.** The statement `0()` is local to
`#sliceRaw(0, 0, 0)` and is not below any dedicated call on that slice. This does not say that an
opening produces the statement. -/
theorem rewritten_rises (sc : ElabScope) : let s := RawStmt.call (.num 0) []
    LocalStmt (.num 0) (.num 0) (.num 0) s ∧ Rewritten s ∧ ∀ f, opensView f = true →
      ¬ WellFoundedRelation.rel (rank C (.stmt s) sc)
        (rank C (.hoist (.call f [.call "#sliceRaw" [.num 0, .num 0, .num 0]])) sc) := by
  refine ⟨⟨rfl, ?_⟩, ⟨_, _, rfl, nofun, rfl⟩, fun f opens low => ?_⟩
  · simpa only [statementCallExprs, RawStmt.exprs, List.forall_mem_singleton] using
      LocalRoot.value (.arg (.head _))
  have high (r u p) : r ≤ value (held r u p) (.stmt (.call (.num 0) [])) sc := by
    refine Nat.le_trans ?_ (DispatchReserve.statement_le_iff.mp (Nat.le_refl _)).2
    rw [RawStmt.flatMapDeep_eq]
    simp only [roots, RawStmt.blocks, List.flatMap_nil, List.append_nil, LoopCodings.most,
      Scheme.root, held, DispatchReserve.scheme_call, if_true]
    omega
  have first : 1 ≤ lead (.stmt (.call (.num 0) [])) sc := high ..
  have second : 3 ≤ paid (.stmt (.call (.num 0) [])) sc := high ..
  have cases : f = "#sliceAt" ∨ f = "#sliceLength" ∨ f = "#sliceDecode" ∨ f = "#sliceCopy" := by
    simpa only [opensView, Bool.or_eq_true, beq_iff_eq, or_assoc] using opens
  let e := Call.hoist (.call f [.call "#sliceRaw" [.num 0, .num 0, .num 0]])
  have name : f ≠ callValueName := by rcases cases with rfl | rfl | rfl | rfl <;> decide
  have value_eq (r u p) : value (held r u p) e sc = u sc f + max (u sc "#sliceRaw" + 0) 0 := by
    have plain {g} (h : g ≠ callValueName) :
        DispatchReserve.charge (· = callValueName) r (u sc) g = u sc g := if_neg h
    rw [← plain name, ← plain (g := "#sliceRaw") (by decide)]
    cases p <;> rfl
  have parent : lead e sc = LeadingCount.lead sc f ∧
      paid e sc = SlicePayment.sliced LoopPayment.hoistWeights.call f := by
    constructor
    · refine (value_eq ..).trans ?_
      rw [LeadingCount.lead_other (f := "#sliceRaw") (by decide)]; rfl
    · exact value_eq ..
  have count := (DispatchReserve.charges_low (sc := sc) f).1
  have one : LeadingCount.lead sc f = 0 ∨ paid e sc = 0 := by
    rw [parent.2]
    rcases cases with rfl | rfl | rfl | rfl <;>
      first | exact .inr (by decide) | exact .inl (LeadingCount.lead_other (by decide))
  rw [← parent.1] at count one
  rcases rel_iff.mp low with h | ⟨h, _⟩
  · rcases rel_iff.mp h with h | ⟨h, h'⟩
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans count first))
    · change lead (.stmt (.call (.num 0) [])) sc = lead e sc at h
      change paid (.stmt (.call (.num 0) [])) sc < paid e sc at h'
      omega
  · have h' : paid (.stmt (.call (.num 0) [])) sc = paid e sc := congrArg Prod.snd h
    have h : lead (.stmt (.call (.num 0) [])) sc = lead e sc := congrArg Prod.fst h
    omega

end Local

/-! ## The bounds -/

/-- The request bound, and the two comparisons of the last component after a double tie. Each tie
field may use the landed comparison of potentials, as in `SliceNested.TieTransfers`. -/
structure Requested (C : Contract) (R : RawExpr → RawExpr → Prop) : Prop where
  request : ∀ sc e a, SliceRequest R e a →
    WellFoundedRelation.rel (rank C (.hoist a) sc) (rank C (.hoist e) sc)
  held : ∀ sc off len ix past x ix', R ix ix' →
    let e := RawExpr.call "#sliceIndex" [off, len, ix, past]
    let s := RawStmt.decl (.named "uint") x (some ix')
    stmtCost C sc s < hoistCost C e → lead (.stmt s) sc = lead (.hoist e) sc →
    paid (.stmt s) sc = paid (.hoist e) sc → refined C (.stmt s) sc < refined C (.hoist e) sc
  localPrelude : ∀ sc f rest t b i j v pre s, opensView f = true →
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre →
    LocalStmt b i j s →
    let e := RawExpr.call f (.call "#sliceRaw" [b, i, j] :: rest)
    stmtCost C sc s < hoistCost C e → lead (.stmt s) sc = lead (.hoist e) sc →
    paid (.stmt s) sc = paid (.hoist e) sc → refined C (.stmt s) sc < refined C (.hoist e) sc

/-- The first two components at the held index declaration and at the statements of the copy loop. -/
structure Reserved (R : RawExpr → RawExpr → Prop) : Prop where
  held : ∀ sc off len ix past x ix', R ix ix' →
    let e := Call.hoist (.call "#sliceIndex" [off, len, ix, past])
    let s := Call.stmt (.decl (.named "uint") x (some ix'))
    lead s sc ≤ lead e sc ∧ paid s sc ≤ paid e sc
  copy : ∀ sc t view v pre copy (T : RawTy) L j r s,
    inlineSliceOpen t view = .ok (v, pre) →
    ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy →
    s ∈ sliceCopyBody v T L j r copy →
    let e := Call.hoist (.call "#sliceCopy" [view])
    lead (.stmt s) sc ≤ lead e sc ∧ paid (.stmt s) sc ≤ paid e sc

/-- **The residual**: the bound at each rewritten call that is local to a successful raw opening. -/
def RewrittenPrelude (C : Contract) : Prop :=
  ∀ sc f rest t b i j v pre s, opensView f = true →
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre →
    LocalStmt b i j s → Rewritten s →
    WellFoundedRelation.rel (rank C (.stmt s) sc)
      (rank C (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest))) sc)

/-- The residual is necessary: it is part of the statement bound. -/
theorem rewrittenPrelude_of_bounds
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (rank C)) : RewrittenPrelude C :=
  fun sc _ rest _ _ _ _ _ _ s hf run mem _ _ => B.statement sc _ s (.prelude rest hf run mem)

/-- If a raw opening agrees with `inlineSliceOpenV2`, its prelude has no call statement. -/
theorem rewrittenPrelude_of_agrees (agrees : SliceRawOpenTransfer.RawOpenAgrees) :
    RewrittenPrelude C := by
  rintro sc f rest t b i j v pre s - run mem - ⟨e, as, rfl, -⟩
  have nodes := SliceRawOpenTransfer.leading_nodes sc
  have writes := SliceOpenBoundsV2.open_writes (SliceOpenBoundsV2.flat_count _) nodes.1
    (.inl nodes.2) (agrees t b i j v pre run) _ mem
  cases writes

/-- **The slice bounds at the reserved rank**, from the hypotheses in the header. -/
theorem bounds (within : ∀ e a, R e a → Within C e a) (requested : Requested C R)
    (reserved : Reserved R) (raw : RawBounds lead paid (refined C))
    (rewritten : RewrittenPrelude C) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (rank C) where
  request := requested.request
  statement sc e s h := by
    cases h with
    | held off len past x hr =>
      have low := reserved.held sc off len _ past x _ hr
      exact below low.1 low.2 (requested.held sc off len _ past x _ hr
        (SliceDecodeCosts.sliceIndex_held x (within _ _ hr)))
    | copy T L j r run hc mem =>
      have low := reserved.copy sc _ _ _ _ _ T L j r _ run hc mem
      exact below low.1 low.2 fun _ _ => copy_trailing T L j r run hc _ mem
    | prelude rest hf run mem =>
      rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
      · cases mem
      by_cases localCase : LocalStmt b i j s
      · by_cases call : Rewritten s
        · exact rewritten sc _ rest _ b i j _ _ s hf run mem localCase call
        · exact below (local_le localCase call _ rest) (local_le localCase call _ rest)
            (requested.localPrelude sc _ rest _ b i j _ _ s hf run mem localCase
              (SliceCodings.local_bounds C sc (fun _ => 0) _ rest localCase).2)
      · rcases raw sc _ rest _ b i j _ _ s hf run mem localCase with h | ⟨h, h'⟩ | ⟨h, h', h''⟩
        · exact rel_iff.mpr (.first (rel_iff.mpr (.first h)))
        · exact rel_iff.mpr (.first (rel_iff.mpr (.inr ⟨h, h'⟩)))
        · exact rel_iff.mpr (.inr ⟨Prod.ext h h', h''⟩)

/-! ## The field -/

variable [FreshNames] {k : DecodeKnot C}

/-- **The field `OpenRoutes.slices` at the reserved rank**, for every knot whose outputs `R`
admits. -/
theorem slices (members : ScopedEntryRoute.MemberScoped C R (rank C)) (out : OutputsWithin R k)
    (within : ∀ e a, R e a → Within C e a) (requested : Requested C R) (reserved : Reserved R)
    (raw : RawBounds lead paid (refined C)) (rewritten : RewrittenPrelude C) :
    ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
      SliceEntryBelow (weightedRank C (rank C)) (weightedRank C (rank C) (.hoist (.call f args)) sc)
        k f args sc st memo :=
  ScopedEntryRoute.sliceEntry_below NestedBuiltinLift.nested_trans members
    (bounds within requested reserved raw rewritten) out

/-- The statement of `slices` is the field. -/
example (routes : OpenRoutes C (rank C) k)
    (members : ScopedEntryRoute.MemberScoped C R (rank C)) (out : OutputsWithin R k)
    (within : ∀ e a, R e a → Within C e a) (requested : Requested C R) (reserved : Reserved R)
    (raw : RawBounds lead paid (refined C)) (rewritten : RewrittenPrelude C) :
    OpenRoutes C (rank C) k :=
  { routes with slices := slices members out within requested reserved raw rewritten }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed.copy_trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_trailing

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed.local_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms local_le

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed.rewritten_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewritten_rises

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed.rewrittenPrelude_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewrittenPrelude_of_bounds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed.rewrittenPrelude_of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewrittenPrelude_of_agrees

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed.slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices

end Solidity.ElabKnotLaws.RankClosed.BuiltinSlicesClosed
