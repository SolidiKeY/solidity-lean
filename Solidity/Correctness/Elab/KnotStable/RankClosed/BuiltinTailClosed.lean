import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Encodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailAlignedRoute

/-! # The call tail at three nested components, from one comparison per request

* `TailComparisons C R leading payment q`: at each request of `TailLexLift.TailRequest`, under the
  guards of its constructor, `pair (pair leading payment) q` drops strictly. `declaredResult` has the
  further premise `Aligned R args args'`. The conclusions are those of `TailPreparationAssembly`
  (`conversion`, `argument`, `lateCopy`, `valueResult`, `base`), of `TailDispatchAssembly`
  (`structCapture`, `structWrite`, `push`, `redirect`, `dispatchCapture`, `dispatchTree`) and of
  `TailDeclaredNested` (`declaredResult`).
* `TailComparisons.aligned`: they give `TailAlignedRoute.AlignedTailBounds`.
* `TailComparisons.tail`: with `OutputsWithin R` at the measured knot, they give the statement of
  `RankCompose.OpenRoutes.tail` there.
* `raisedTail`: the same at `raisedRank K C`, **the common rank**: `DispatchReserve.value` at the
  leading and payment schemes in the form `raised K`, then `FreshCallValue.refined C`. `K` is any set
  of names; the instance in use is `DispatchReserve.Callable`.
* `reservedTail`: the same at `reservedRank C`, with the form `held` in place of `raised K`.

The comparisons and `OutputsWithin R` are hypotheses, also at `raisedRank K C`: no field is proved
here for any rank, and `Solidity.Goals.elabKernelTotal` is not proved. Whether the comparisons hold at
`raisedRank K C` is not shown either.

**The comparisons fail at `reservedRank C` for some contracts** (`reserved_unmet`), whatever `R` is
and whatever follows the first two components. `held` leaves the head of `h()` free unless `h` is
`#callValue`, so where `h` is undeclared and the one candidate is a function named `#sliceCopy`, the
payment rises from zero to at least three in `dispatchTree`, and the leading count cannot drop from
zero. For such a contract `reservedTail` has no use. `aligned` and `tail` hold for any components. -/
namespace Solidity.ElabKnotLaws.RankClosed.BuiltinTailClosed
open Semantics ElabV2 ElabV3 ElabV3.StructLiterals CallArm ElabAgree ElabAgree.HoistCallTailDecreases
  ElabAgree.HoistConditional TailCodings TailLexLift TailAlignedRoute
open HoistBuiltinDecreases (OutputsWithin)
open HoistBuiltinDecreases.CallEntry (TailRoute)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {α β γ : Type}
  [WellFoundedRelation α] [WellFoundedRelation β] [WellFoundedRelation γ]
  {leading : Call → ElabScope → α} {payment : Call → ElabScope → β} {q : Call → ElabScope → γ}

/-- **The strict comparisons of the call tail** at `pair (pair leading payment) q`: one field per
constructor of `TailLexLift.TailRequest`, under its guards. Only `declaredResult` has one more,
`Aligned R args args'`. -/
structure TailComparisons (C : Contract) (R : RawExpr → RawExpr → Prop)
    (leading : Call → ElabScope → α) (payment : Call → ElabScope → β)
    (q : Call → ElabScope → γ) : Prop where
  conversion : ∀ {sc f a i}, Enters sc f [a] → (Conversion.select C sc f [a]).isSome = true →
    Requests C R a i → Lowers (pair (pair leading payment) q) sc f [a] i
  argument : ∀ {sc f args a i}, Dispatched C sc f args → f ≠ callValueName → a ∈ args →
    Requests C R a i → Lowers (pair (pair leading payment) q) sc f args i
  lateCopy : ∀ {sc f args} (T y x), Dispatched C sc f args → f ≠ callValueName →
    C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
    Lowers (pair (pair leading payment) q) sc f args (.stmt (.declMemory T y (some (.name x))))
  declaredResult : ∀ {sc f args args' res w resNew}, Dispatched C sc f args → f ≠ callValueName →
    sc.funs.any (·.1 == f) = true → Aligned R args args' → Prepared R args args' →
    args'.length ≤ args.length →
    (res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false) →
    Lowers (pair (pair leading payment) q) sc f args (.callRet f args' res w false false resNew false)
  valueResult : ∀ {sc f args h rest} (x w), ValueCall C sc f args h rest →
    Lowers (pair (pair leading payment) q) sc f args (.callRet f args (some x) w false false true false)
  structCapture : ∀ {sc f args m n} (y), Literal C sc f args →
    C.evalOrder.binaryLeftToRight = true → C.structName? f = some n →
    m ∈ (C.structFields f).zip args →
    Lowers (pair (pair leading payment) q) sc f args (.stmt (StructLiterals.capture n m y))
  structWrite : ∀ {sc f args values x s}, Literal C sc f args →
    (C.evalOrder.binaryLeftToRight = false ∧ values = args ∨
      C.evalOrder.binaryLeftToRight = true ∧ ∃ ys : List String, values = ys.map .name) →
    s ∈ writes C f values x → Lowers (pair (pair leading payment) q) sc f args (.stmt s)
  base : ∀ {sc b i}, Dispatched C sc callValueName [.field b "push"] → Requests C R b i →
    Lowers (pair (pair leading payment) q) sc callValueName [.field b "push"] i
  push : ∀ {sc b b'} (T x), Dispatched C sc callValueName [.field b "push"] → R b b' →
    Lowers (pair (pair leading payment) q) sc callValueName [.field b "push"]
      (.stmt (.declStoragePush T x b'))
  redirect : ∀ {sc d rest}, Dispatched C sc callValueName (.name d :: rest) →
    sc.funs.any (·.1 == d) = true →
    Lowers (pair (pair leading payment) q) sc callValueName (.name d :: rest) (.hoist (.call d rest))
  dispatchCapture : ∀ {sc f args h rest T y e s}, ValueCall C sc f args h rest →
    (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none] → Lowers (pair (pair leading payment) q) sc f args (.stmt s)
  dispatchTree : ∀ {sc f args h rest tag} {ys : List String} {cands} (dst),
    ValueCall C sc f args h rest → (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
    ys.length = rest.length → cands.length ≤ C.funs.length →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    Lowers (pair (pair leading payment) q) sc f args (.stmt (CallArm.memoryChain tag dst (ys.map .name)
      (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cands))

/-- **The comparisons give the aligned bounds of the call tail.** The premise `Placed` is used at
`declaredResult` alone. -/
theorem TailComparisons.aligned (b : TailComparisons C R leading payment q) :
    AlignedTailBounds C R (pair (pair leading payment) q) := by
  intro sc f args i r placed
  cases r with
  | conversion e s r => exact b.conversion e s r
  | argument d n m r => exact b.argument d n m r
  | lateCopy T y x d n o k => exact b.lateCopy T y x d n o k
  | declaredResult d n k p l s => exact b.declaredResult d n k placed p l s
  | valueResult x w v => exact b.valueResult x w v
  | structCapture y l o n m => exact b.structCapture y l o n m
  | structWrite l v m => exact b.structWrite l v m
  | base d r => exact b.base d r
  | push T x d r => exact b.push T x d r
  | redirect d k => exact b.redirect d k
  | dispatchCapture v e m => exact b.dispatchCapture v e m
  | dispatchTree dst v t n c k => exact b.dispatchTree dst v t n c k

section Route
variable [FreshNames]

/-- **The field `OpenRoutes.tail` at the measured knot**, from the comparisons and from
`OutputsWithin R` at that knot, for any three components. -/
theorem TailComparisons.tail [DecidableRel (WellFoundedRelation.rel (α := (α × β) × γ))]
    (b : TailComparisons C R leading payment q)
    (outputs : OutputsWithin R
      (knotWith (ElabV3.weightedRank C (pair (pair leading payment) q)) C)) :
    TailRoute C (pair (pair leading payment) q)
      (knotWith (ElabV3.weightedRank C (pair (pair leading payment) q)) C) :=
  alignedCallTailBelow b.aligned _ (HoistBuiltinDecreases.Encodings.outputs_obs outputs)

/-! ## At the common rank -/

/-- **The common rank**: the leading count and the loop payment that also charges a slice, each in the
form that charges every head at least its reserve, and the calls of the names in `K`; then the refined
potential. -/
noncomputable abbrev raisedRank (K : String → Prop) (C : Contract) :
    Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (DispatchReserve.value (DispatchReserve.raised K 1 LeadingCount.lead .leading))
    (DispatchReserve.value (DispatchReserve.raised K 3
      (fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call) .payment)))
    (FreshCallValue.refined C)

/-- **The field `OpenRoutes.tail` at the common rank and its measured knot**, for any `K`. -/
theorem raisedTail {K : String → Prop}
    (b : TailComparisons C R
      (DispatchReserve.value (DispatchReserve.raised K 1 LeadingCount.lead .leading))
      (DispatchReserve.value (DispatchReserve.raised K 3
        (fun _ => SlicePayment.sliced LoopPayment.hoistWeights.call) .payment))
      (FreshCallValue.refined C))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C (raisedRank K C)) C)) :
    TailRoute C (raisedRank K C) (knotWith (ElabV3.weightedRank C (raisedRank K C)) C) :=
  b.tail outputs

/-! ## At the form `held` -/

/-- **The rank at the form `held`**: the leading count and the loop payment that also charges a slice,
each with its reserve at `#callValue`, then the refined potential. -/
noncomputable abbrev reservedRank (C : Contract) : Call → ElabScope → (Nat × Nat) × Nat :=
  pair (pair (DispatchReserve.value DispatchReserve.leading)
    (DispatchReserve.value DispatchReserve.payment)) (FreshCallValue.refined C)

/-- **The field `OpenRoutes.tail` at the form `held` and its measured knot.** -/
theorem reservedTail
    (b : TailComparisons C R (DispatchReserve.value DispatchReserve.leading)
      (DispatchReserve.value DispatchReserve.payment) (FreshCallValue.refined C))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C (reservedRank C)) C)) :
    TailRoute C (reservedRank C) (knotWith (ElabV3.weightedRank C (reservedRank C)) C) :=
  b.tail outputs

/-- `reservedTail` has the type of the field. -/
example (routes : RankCompose.OpenRoutes C (reservedRank C)
      (knotWith (ElabV3.weightedRank C (reservedRank C)) C))
    (b : TailComparisons C R (DispatchReserve.value DispatchReserve.leading)
      (DispatchReserve.value DispatchReserve.payment) (FreshCallValue.refined C))
    (outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C (reservedRank C)) C)) :
    RankCompose.OpenRoutes C (reservedRank C)
      (knotWith (ElabV3.weightedRank C (reservedRank C)) C) :=
  { routes with tail := reservedTail b outputs }

/-- The charges of the payment component are those of `LoopPaymentV2`. -/
example : DispatchReserve.payment =
    DispatchReserve.held 3 (fun _ => LoopPaymentV2.charges) .payment := rfl
end Route

/-- **For some contract the comparisons fail at the reserved components**, at `dispatchTree`: its one
function is named `#sliceCopy`, and an undeclared `h()` is dispatched to it. The request is that of
`TailDispatchPayment.dispatchTree_raised`. -/
theorem reserved_unmet : ∃ C : Contract, ∀ (R : RawExpr → RawExpr → Prop) {γ : Type}
    [WellFoundedRelation γ] (q : Call → ElabScope → γ),
    ¬ TailComparisons C R (DispatchReserve.value DispatchReserve.leading)
      (DispatchReserve.value DispatchReserve.payment) q := by
  let funs : List (Name × FunDecl) := [("#sliceCopy", { params := [], body := [] })]
  refine ⟨{ vars := [], funs := funs }, fun R γ _ q b => ?_⟩
  have drop := b.dispatchTree (sc := { funs := funs }) (f := "h") (args := []) (ys := [])
    (cands := [("#sliceCopy", 1)]) "x"
    ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, .inr ⟨rfl, rfl, rfl⟩, fun _ h => by cases h; rfl⟩
    (.inl rfl) rfl (Nat.le_refl _) (by simp [funs])
  have free (r : Nat) (u : String → Nat) (none : u "h" = 0) :
      DispatchReserve.charge (· = callValueName) r u "h" = 0 := by
    rw [DispatchReserve.charge, if_neg (by decide), none]
  have leads : DispatchReserve.value DispatchReserve.leading (.hoist (.call "h" []))
      { funs := funs } = 0 := free 1 _ rfl
  have pays : DispatchReserve.value DispatchReserve.payment (.hoist (.call "h" []))
      { funs := funs } = 0 := free 3 _ rfl
  rcases Prod.lex_def.mp drop with drop | ⟨tie, _⟩
  · rcases Prod.lex_def.mp drop with drop | ⟨_, drop⟩
    · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq drop leads)
    · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq drop pays)
  · have none := (congrArg Prod.snd tie).trans pays
    have call := (DispatchReserve.weight_le.mp
      (Nat.le_of_eq (Nat.eq_zero_of_add_eq_zero_right none))).2.2
      [.assign (.name "x") (.call "#sliceCopy" [])] (by simp [CallArm.memoryChain, RawStmt.blocks])
      _ (.head _)
    have cost := (DispatchReserve.weight_le.mp call).1 (.call "#sliceCopy" [])
      (by simp [RawStmt.exprs])
    have charge : DispatchReserve.charge (· = callValueName) 3
        (SlicePayment.sliced LoopPayment.hoistWeights.call) "#sliceCopy" = 3 := by
      rw [DispatchReserve.charge, if_neg (by decide)]; rfl
    exact absurd (Nat.le_trans (Nat.le_of_eq charge.symm) cost) (by decide)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinTailClosed.TailComparisons.aligned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms TailComparisons.aligned
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinTailClosed.reservedTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reservedTail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinTailClosed.raisedTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raisedTail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.BuiltinTailClosed.reserved_unmet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_unmet
end Solidity.ElabKnotLaws.RankClosed.BuiltinTailClosed
