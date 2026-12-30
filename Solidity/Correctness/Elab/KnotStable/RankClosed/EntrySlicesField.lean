import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinSlicesClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedOrdinaryOutside
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawBoundsReserved

/-!
# The slices field for arbitrary schemes, with a guard at the raw openings

`slices` proves the field `RankCompose.OpenRoutes.slices` at `rank A B q`: the components
`DispatchReserve.value` of any two schemes that may read the scope, then any last component `q`.
`BuiltinSlicesClosed.slices` is the case of the landed schemes and `refined C` (last example).

**The guard.** `SliceGenerated.prelude` admits every successful raw opening, and
`SliceRawBoundsReserved.not_rawBounds` speaks against a comparison at all of them. `Guarded` is
`SliceGenerated` with a guard on the scope, the name of the enclosing call and the view in its prelude
case. `sliceEntry_guarded` is the slice route in any transitive order from the bounds on `Guarded`: it
takes the guard at the production run of `sliceDecodeOpen` whose prelude statement is reached.

The hypotheses of `slices`, none of which is proved here:

* `ScopedEntryRoute.MemberScoped` and `OutputsWithin` for the output relation `R`, and `Within C` for
  each output;
* `Comparisons`: the slice requests; the first two components at the held index, in the copy loop and
  at the local prelude statements that are not `Rewritten`; all three at the remaining prelude
  statements. The prelude comparisons assume the guard;
* `RewrittenBounds`: the prelude statements that make a call through an expression.
  `rewritten_of_agrees` gives it from `SliceRawOpenTransfer.RawOpenAgrees`, as `slices_of_agrees` does;
* `Keeps C q`: below a hoist, `q` drops at a statement where `refined C` does;
* `Meets C k guard`: each reached opening of a raw view meets the guard. The field ranges over every
  scope, state and memo, so this does too: it is not limited to the openings of an accepted program.

`prelude_of_nodes` checks that the two groups of prelude comparisons follow from the landed results and
the hypotheses `RawOpenAgrees` and `Keeps C q`, at any charges that meet `NodeCharges`, where the guard is
`SliceRawBoundsReserved.Guard` at these charges.
`Solidity.Goals.elabKernelTotal` is not proved here.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntrySlicesField
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional RankCompose
open BuiltinSlicesClosed (Rewritten)
open DispatchReserve (Scheme scheme value)
open FreshCallValue (refined)
open RankPotential (Within)
open ScopedEntryRoute (MemberScoped ScopedBounds hoist_reached)
open SliceCodings (LocalStmt)
open SliceOpenBoundsV2 (NodeCharges)
open SliceRawBoundsReserved (Guard RawBoundsAt)
open SliceRawOpenTransfer (RawOpenAgrees)
open StatementLexLift (pair rel_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {A B : ElabScope → Scheme}
  {q : Call → ElabScope → Nat} {guard : ElabScope → String → RawExpr → Prop} {sc : ElabScope}

/-! ## The route -/

/-- **`SliceGenerated R` with a guard at the prelude**, on the scope, the name of the enclosing call and
the view. -/
inductive Guarded (guard : ElabScope → String → RawExpr → Prop) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) : RawExpr → RawStmt → Prop
  | held {ix ix' : RawExpr} (off len past : RawExpr) (x : String) (h : R ix ix') :
      Guarded guard R sc (.call "#sliceIndex" [off, len, ix, past])
        (.decl (.named "uint") x (some ix'))
  | prelude {f t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt} {s : RawStmt}
      (rest : List RawExpr) (hf : opensView f = true) (meets : guard sc f view)
      (h : inlineSliceOpen t view = .ok (v, pre)) (hs : s ∈ pre) :
      Guarded guard R sc (.call f (view :: rest)) s
  | copy {t : String} {view : RawExpr} {v : SliceView} {pre copy : List RawStmt} {s : RawStmt}
      (T : RawTy) (L j r : String) (h : inlineSliceOpen t view = .ok (v, pre))
      (hc : ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
        (.index (.name r) (.name j)) copy)
      (hs : s ∈ sliceCopyBody v T L j r copy) :
      Guarded guard R sc (.call "#sliceCopy" [view]) s

/-- **Each reached opening meets the guard**: a dedicated call opens a raw view with success, at some
scope, state and memo, and the knot reaches a statement of its prelude. -/
def Meets [FreshNames] (C : Contract) (k : DecodeKnot C)
    (guard : ElabScope → String → RawExpr → Prop) : Prop :=
  ∀ f b i j rest sc st memo opened st1 memo1 s st2 memo2, opensView f = true →
    Conversion.dedicated f (.call "#sliceRaw" [b, i, j] :: rest) = true →
    sliceDecodeOpen (.call "#sliceRaw" [b, i, j]) sc st memo = .ok ((opened, st1), memo1) →
    DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2 →
    guard sc f (.call "#sliceRaw" [b, i, j])

section Route
variable [FreshNames] {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- **`ScopedEntryRoute.sliceEntry_below` with the guarded statement bound.** The guard comes from the
run of `sliceDecodeOpen` and the reached statement of its prelude. -/
theorem sliceEntry_guarded (trans : Transitive α) (members : MemberScoped C R p)
    (E : ScopedBounds (fun _ => SliceRequest R) (Guarded guard R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (meets : Meets C k guard) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (selected : f ≠ "#array")
    (dedicated : Conversion.dedicated f args = true) :
    SliceEntryBelow (weightedRank C p) (weightedRank C p (.hoist (.call f args)) sc)
      k f args sc st memo := by
  have operand {f args a} (h : a ∈ args) {st memo} (site)
      (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :=
    hoist_reached trans members out (members.request sc (.call f args) a (.operand h)) st memo site
      reached
  have request {e a} (edge : SliceRequest R e a) {st memo} (site)
      (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :=
    hoist_reached trans members out (E.request sc e a edge) st memo site reached
  have opened {f view rest} (hf : opensView f = true)
      (shape : Conversion.dedicated f (view :: rest) = true) : SlicePreludeBelow (weightedRank C p)
      (weightedRank C p (.hoist (.call f (view :: rest))) sc) k view sc st memo := by
    intro o st1 m1 run s st2 m2 reached
    obtain ⟨_, ho⟩ := open_shape view _ _ _ _ _ _ run
    have mem := decodeStmt_mem reached
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ ho with ⟨_, none⟩ | ⟨b, i, j, rfl⟩
    · rw [none] at mem; cases mem
    · exact lowerV2_stmt (E.statement _ _ _ (.prelude rest hf
        (meets f b i j rest sc st memo o st1 m1 s st2 m2 hf shape run reached) ho mem))
  have resume {e view} {next : SliceView → RawExpr}
      (h : ∀ {t v pre}, inlineSliceOpen t view = .ok (v, pre) → SliceRequest R e (next v)) :
      SliceResumeBelow (weightedRank C p) (weightedRank C p (.hoist e) sc) k view next sc st memo :=
    fun _ _ _ run =>
      have ⟨_, _, ho⟩ := prefix_shape _ view _ _ _ _ _ _ run
      request (h ho)
  unfold SliceEntryBelow
  split
  · exact ⟨operand (by simp), fun _ _ _ hb _ _ _ cb => ⟨operand (by simp),
      fun _ _ _ hi _ _ _ ci _ _ _ _ => request (.shifted _
        (capture_held (out _ _ _ ⟨_, _, _, _, hb⟩) _ _ _ _ _ _ cb)
        (capture_held (out _ _ _ ⟨_, _, _, _, hi⟩) _ _ _ _ _ _ ci))⟩⟩
  · exact ⟨operand (by simp), fun _ _ _ _ run _ => lowerV2_stmt
        (E.statement _ _ _ (.held _ _ _ _ (out _ _ _ ⟨_, _, _, _, run⟩))),
      fun _ _ _ _ _ _ _ _ held => ⟨operand (by simp),
        fun _ _ _ _ _ _ _ _ => request (.offset _ _ _ _ (index_atom held))⟩⟩
  · exact ⟨opened rfl rfl, resume (.element _)⟩
  · exact ⟨opened rfl rfl, resume .length⟩
  · exact ⟨opened rfl rfl, resume (.decode _)⟩
  · refine ⟨opened rfl rfl, ?_⟩
    intro o Γ n m1 run _ _ _ _ _ L j r copy _ _ hc T s _ _ h
    obtain ⟨_, _, ho⟩ := prefix_shape _ _ _ _ _ _ _ _ run
    exact lowerV2_stmt (E.statement _ _ _ (.copy T L j r ho
      (elementCopy_shape _ _ _ _ _ _ _ _ _ _ hc) (decodeStmt_mem h)))
  · rename_i h₁ h₂ h₃ h₄ h₅ h₆
    unfold Conversion.dedicated at dedicated
    split at dedicated <;> first
      | exact h₁ _ _ _ rfl rfl
      | exact h₂ _ _ _ _ rfl rfl
      | exact h₃ _ _ rfl rfl
      | exact h₄ _ rfl rfl
      | exact h₅ _ _ rfl rfl
      | exact h₆ _ rfl rfl
      | exact selected rfl
      | cases dedicated

end Route

/-! ## The inputs -/

/-- **The rank**: the components of two schemes that may read the scope, before a last component. -/
abbrev rank (A B : ElabScope → Scheme) (q : Call → ElabScope → Nat) :
    Call → ElabScope → (Nat × Nat) × Nat := pair (pair (value A) (value B)) q

/-- The first component does not rise from `j` to `i`, nor the second where the first ties. -/
abbrev NoRise (A B : ElabScope → Scheme) (sc : ElabScope) (i j : Call) : Prop :=
  value A i sc ≤ value A j sc ∧ (value A i sc = value A j sc → value B i sc ≤ value B j sc)

/-- **The comparisons at the sites of the slice route.** `held` and `copy` have the form of
`BuiltinSlicesClosed.Reserved`, and `remaining` that of `SliceRawBoundsReserved.guarded_bounds`. -/
structure Comparisons (guard : ElabScope → String → RawExpr → Prop) (R : RawExpr → RawExpr → Prop)
    (A B : ElabScope → Scheme) (q : Call → ElabScope → Nat) : Prop where
  request : ∀ sc e a, SliceRequest R e a →
    WellFoundedRelation.rel (rank A B q (.hoist a) sc) (rank A B q (.hoist e) sc)
  held : ∀ sc off len ix past x ix', R ix ix' →
    NoRise A B sc (.stmt (.decl (.named "uint") x (some ix')))
      (.hoist (.call "#sliceIndex" [off, len, ix, past]))
  copy : ∀ sc t view v pre copy (T : RawTy) L j r s,
    inlineSliceOpen t view = .ok (v, pre) →
    ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy →
    s ∈ sliceCopyBody v T L j r copy →
    NoRise A B sc (.stmt s) (.hoist (.call "#sliceCopy" [view]))
  localPrelude : ∀ sc f rest t b i j v pre s, opensView f = true →
    guard sc f (.call "#sliceRaw" [b, i, j]) →
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre →
    LocalStmt b i j s → ¬ Rewritten s →
    NoRise A B sc (.stmt s) (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest)))
  remaining : RawBoundsAt inlineSliceOpen guard (value A) (value B) q

/-- `BuiltinSlicesClosed.RewrittenPrelude` at any potential, under the guard. -/
def RewrittenBounds {α : Type} [WellFoundedRelation α]
    (guard : ElabScope → String → RawExpr → Prop) (p : Call → ElabScope → α) : Prop :=
  ∀ sc f rest t b i j v pre s, opensView f = true → guard sc f (.call "#sliceRaw" [b, i, j]) →
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre →
    LocalStmt b i j s → Rewritten s →
    WellFoundedRelation.rel (p (.stmt s) sc)
      (p (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest))) sc)

/-- It holds, vacuously, where every successful raw opening agrees with `inlineSliceOpenV2`. -/
theorem rewritten_of_agrees {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (agrees : RawOpenAgrees) : RewrittenBounds guard p := by
  rintro sc f rest t b i j v pre s - - run mem - ⟨e, as, rfl, -, shape⟩
  have none := (SliceRawBoundsReserved.value_prelude (S := DispatchReserve.leading) (sc := sc)
    (agrees t b i j v pre run) mem).1
  rw [RawStmt.flatMapDeep_eq, shape] at none
  cases none

/-- **The transfer to the last component**: below a hoist, `q` drops at a statement where `refined C`
does. For `refined C` it is the identity. -/
def Keeps (C : Contract) (q : Call → ElabScope → Nat) : Prop :=
  ∀ sc s e, refined C (.stmt s) sc < refined C (.hoist e) sc → q (.stmt s) sc < q (.hoist e) sc

/-! ## The bounds and the field -/

private theorem below {i j : Call} (first : NoRise A B sc i j) (last : q i sc < q j sc) :
    WellFoundedRelation.rel (rank A B q i sc) (rank A B q j sc) := by
  refine rel_iff.mpr (.of_stays (NestedOrdinaryOutside.stays_pair_iff.mpr ?_) last)
  have := first.1; have := first.2
  unfold NestedOrdinaryOutside.NestedLow
  omega

/-- **The guarded slice bounds**, from the comparisons at their sites. -/
theorem bounds (within : ∀ e a, R e a → Within C e a) (low : Comparisons guard R A B q)
    (rewritten : RewrittenBounds guard (rank A B q)) (keep : Keeps C q) :
    ScopedBounds (fun _ => SliceRequest R) (Guarded guard R) (rank A B q) where
  request := low.request
  statement sc e s h := by
    cases h with
    | held off len past x hr =>
      exact below (low.held sc off len _ past x _ hr) (keep _ _ _
        (RefinedPotential.transfer_hoist (SliceDecodeCosts.sliceIndex_held x (within _ _ hr))))
    | copy T L j r run hc mem =>
      exact below (low.copy sc _ _ _ _ _ T L j r _ run hc mem)
        (keep _ _ _ (BuiltinSlicesClosed.copy_trailing T L j r run hc _ mem))
    | prelude rest hf meets run mem =>
      rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
      · cases mem
      by_cases localCase : LocalStmt b i j s
      · by_cases call : Rewritten s
        · exact rewritten sc _ rest _ b i j _ _ s hf meets run mem localCase call
        · exact below (low.localPrelude sc _ rest _ b i j _ _ s hf meets run mem localCase call)
            (keep _ _ _ (RefinedPotential.transfer_hoist
              (SliceCodings.local_bounds C sc (fun _ => 0) _ rest localCase).2))
      · rcases low.remaining sc _ rest _ b i j _ _ s hf meets run mem localCase with
          h | ⟨h, h'⟩ | ⟨h, h', h''⟩
        · exact rel_iff.mpr (.first (rel_iff.mpr (.first h)))
        · exact rel_iff.mpr (.first (rel_iff.mpr (.inr ⟨h, h'⟩)))
        · exact rel_iff.mpr (.inr ⟨Prod.ext h h', h''⟩)

section Field
variable [FreshNames] {k : DecodeKnot C}

/-- **The field `OpenRoutes.slices` at `rank A B q`**, for every knot whose outputs `R` admits and whose
reached openings meet the guard. -/
theorem slices (members : MemberScoped C R (rank A B q)) (out : OutputsWithin R k)
    (within : ∀ e a, R e a → Within C e a) (low : Comparisons guard R A B q)
    (rewritten : RewrittenBounds guard (rank A B q)) (keep : Keeps C q) (meets : Meets C k guard) :
    ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
      SliceEntryBelow (weightedRank C (rank A B q))
        (weightedRank C (rank A B q) (.hoist (.call f args)) sc) k f args sc st memo :=
  sliceEntry_guarded NestedBuiltinLift.nested_trans members (bounds within low rewritten keep) out meets

/-- **`slices` with the agreement of the two openers** in place of the bound at the rewritten calls. -/
theorem slices_of_agrees (members : MemberScoped C R (rank A B q)) (out : OutputsWithin R k)
    (within : ∀ e a, R e a → Within C e a) (low : Comparisons guard R A B q)
    (agrees : RawOpenAgrees) (keep : Keeps C q) (meets : Meets C k guard) :
    ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
      SliceEntryBelow (weightedRank C (rank A B q))
        (weightedRank C (rank A B q) (.hoist (.call f args)) sc) k f args sc st memo :=
  slices members out within low (rewritten_of_agrees agrees) keep meets

/-- The statement of `slices_of_agrees` is the field. -/
example (routes : OpenRoutes C (rank A B q) k) (members : MemberScoped C R (rank A B q))
    (out : OutputsWithin R k) (within : ∀ e a, R e a → Within C e a)
    (low : Comparisons guard R A B q) (agrees : RawOpenAgrees) (keep : Keeps C q)
    (meets : Meets C k guard) : OpenRoutes C (rank A B q) k :=
  { routes with slices := slices_of_agrees members out within low agrees keep meets }

/-- **The statement of `BuiltinSlicesClosed.slices` is an instance**, at the guard that always holds. -/
example (members : MemberScoped C R (BuiltinSlicesClosed.rank C)) (out : OutputsWithin R k)
    (within : ∀ e a, R e a → Within C e a) (requested : BuiltinSlicesClosed.Requested C R)
    (reserved : BuiltinSlicesClosed.Reserved R)
    (raw : SliceNested.RawBounds BuiltinSlicesClosed.lead BuiltinSlicesClosed.paid (refined C))
    (rewritten : BuiltinSlicesClosed.RewrittenPrelude C) :
    ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
      SliceEntryBelow (weightedRank C (BuiltinSlicesClosed.rank C))
        (weightedRank C (BuiltinSlicesClosed.rank C) (.hoist (.call f args)) sc)
        k f args sc st memo :=
  slices (guard := fun _ _ _ => True) members out within
    { request := requested, held := reserved.held, copy := reserved.copy
      localPrelude := fun _ f rest _ _ _ _ _ _ _ _ _ _ _ localCase plain =>
        ⟨BuiltinSlicesClosed.local_le localCase plain f rest,
          fun _ => BuiltinSlicesClosed.local_le localCase plain f rest⟩
      remaining := fun sc f rest t b i j v pre s hf _ => raw sc f rest t b i j v pre s hf }
    (fun sc f rest t b i j v pre s hf _ => rewritten sc f rest t b i j v pre s hf)
    (fun _ _ _ => id) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

end Field

/-- **The landed prelude results fit the two prelude fields** of `Comparisons`: at charges that meet
`NodeCharges`, with any heads, under `SliceRawBoundsReserved.Guard` and the agreement of the openers. -/
theorem prelude_of_nodes {a c ha hc : ElabScope → String → Nat}
    (first : ∀ sc, NodeCharges (a sc)) (second : ∀ sc, NodeCharges (c sc)) (agrees : RawOpenAgrees)
    (keep : Keeps C q) : let A := fun sc => scheme (a sc) (ha sc) .leading
    let B := fun sc => scheme (c sc) (hc sc) .payment
    (∀ sc f rest t b i j v pre s, Guard a c sc f (.call "#sliceRaw" [b, i, j]) →
      inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre →
      NoRise A B sc (.stmt s) (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest)))) ∧
    RawBoundsAt inlineSliceOpen (Guard a c) (value A) (value B) q := by
  refine ⟨fun sc f rest t b i j v pre s fit run mem => ?_, fun sc f rest t b i j v pre s hf fit run
    mem other => ?_⟩
  · have run := agrees t b i j v pre run
    exact ⟨Nat.le_trans (Nat.le_add_right _ _)
        (SliceRawBoundsReserved.earlier run mem rfl (first sc) (.inr fit.1)),
      fun _ => Nat.le_trans (Nat.le_add_right _ _)
        (SliceRawBoundsReserved.earlier run mem rfl (second sc) (.inr fit.1))⟩
  · exact (SliceRawBoundsReserved.guarded_bounds C first second sc f rest t b i j v pre s hf fit
      (agrees t b i j v pre run) mem other).imp_right (.imp_right fun h => ⟨h.1, h.2.1, keep _ _ _ h.2.2⟩)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlicesField.sliceEntry_guarded' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceEntry_guarded
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlicesField.rewritten_of_agrees' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewritten_of_agrees
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlicesField.bounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlicesField.slices' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlicesField.slices_of_agrees' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices_of_agrees
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySlicesField.prelude_of_nodes' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_of_nodes

end Solidity.ElabKnotLaws.RankClosed.EntrySlicesField
