import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedBuiltinLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# Dedicated slice bounds at the nested rank

`bounds` supplies the dedicated argument of `ScopedEntryRoute.sliceEntry_below`.
The leading and payment components use scoped call charges. The output relation
must preserve those charges. The final component needs a strict comparison only
when both earlier components tie.

`local_payment` covers the local prelude shapes from `SliceCodings.LocalStmt`.
`RawBounds` asks for the remaining raw-prelude comparisons at the enclosing call,
under successful opening, membership, and `opensView`. `TieTransfers` states the
final-component obligations at the checked sites.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceNested
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional RankCompose StatementLexLift
open SliceCodings (Charges Counts LocalStmt LocalRoot Operand)
open SlicePayment (cost)
open OutputCodings (count)
open RankPotential (Within hoistCost)

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {leading payment q : Call → ElabScope → Nat} {w u : ElabScope → String → Nat}

/-- The order on the dedicated edges, with equality required at the first two
components before consulting the third. -/
private theorem nested_iff {i j : Call} {sc : ElabScope} :
    WellFoundedRelation.rel (pair (pair leading payment) q i sc)
      (pair (pair leading payment) q j sc) ↔
    leading i sc < leading j sc ∨
      (leading i sc = leading j sc ∧ payment i sc < payment j sc) ∨
      (leading i sc = leading j sc ∧ payment i sc = payment j sc ∧ q i sc < q j sc) := by
  rw [rel_iff]
  change ((WellFoundedRelation.rel (pair leading payment i sc) (pair leading payment j sc)) ∨
    ((leading i sc, payment i sc) = (leading j sc, payment j sc) ∧ q i sc < q j sc)) ↔ _
  rw [rel_iff]
  simp only [Falls, Prod.mk.injEq, or_assoc, and_assoc] <;> rfl

private theorem of_le {i j : Call} {sc : ElabScope}
    (first : leading i sc ≤ leading j sc)
    (second : leading i sc = leading j sc → payment i sc ≤ payment j sc)
    (last : leading i sc = leading j sc → payment i sc = payment j sc → q i sc < q j sc) :
    WellFoundedRelation.rel (pair (pair leading payment) q i sc)
      (pair (pair leading payment) q j sc) := by
  apply nested_iff.mpr
  rcases Nat.lt_or_eq_of_le first with drop | tie
  · exact .inl drop
  rcases Nat.lt_or_eq_of_le (second tie) with drop | tie'
  · exact .inr (.inl ⟨tie, drop⟩)
  · exact .inr (.inr ⟨tie, tie', last tie tie'⟩)

section Local
open SliceDecodeCosts ElabSliceOpen LoopCodings
variable {v : String → Nat} {b i j : RawExpr}

private theorem arg_payment {a : RawExpr} (h : Operand b i j a) :
    cost v a ≤ cost v (.call "#sliceRaw" [b, i, j]) := by
  cases h with
  | arg h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      simp only [cost, exprPotential, exprPotentials, SlicePayment.withCalls] <;> omega
  | field hb h =>
    subst b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      simp only [cost, exprPotential, exprPotentials, SlicePayment.withCalls] <;> omega
  | atom h =>
    rw [show cost v _ = 0 from boundAtom_potential_zero (SlicePayment.withCalls v) rfl rfl _ h]
    exact Nat.zero_le _

private theorem root_payment {a : RawExpr} (h : LocalRoot b i j a) :
    cost v a ≤ cost v (.call "#sliceRaw" [b, i, j]) := by
  cases h with
  | value hx => exact arg_payment hx
  | invalid => exact Nat.zero_le _
  | @add x y hx hy =>
    have add : cost v (sliceAdd x y) = max (cost v x) (cost v y) :=
      sliceAdd_potential_max (SlicePayment.withCalls v) rfl rfl x y
    rw [add]
    exact Nat.max_le.mpr ⟨arg_payment hx, arg_payment hy⟩
  | @len x y hx hy =>
    have sub : cost v (sliceSub x y) = max (cost v x) (cost v y) :=
      sliceSub_potential_max (SlicePayment.withCalls v) rfl rfl x y
    rw [sub]
    exact Nat.max_le.mpr ⟨arg_payment hx, arg_payment hy⟩
  | @order x y hx hy =>
    change 0 + max (cost v x) (cost v y) ≤ _
    rw [Nat.zero_add]
    exact Nat.max_le.mpr ⟨arg_payment hx, arg_payment hy⟩
  | @upper x y z hx hy hz =>
    change 0 + max (cost v x) (cost v (sliceSub y z)) ≤ _
    have sub : cost v (sliceSub y z) = max (cost v y) (cost v z) :=
      sliceSub_potential_max (SlicePayment.withCalls v) rfl rfl y z
    rw [Nat.zero_add, sub]
    exact Nat.max_le.mpr ⟨arg_payment hx, Nat.max_le.mpr ⟨arg_payment hy, arg_payment hz⟩⟩

/-- The checked local statements are blockless and contribute no source loop.
Each root is paid by the raw operand, hence by the enclosing call. -/
theorem local_payment {s : RawStmt} (h : LocalStmt b i j s) (f : String) (rest : List RawExpr) :
    SlicePayment.stmtCost v s ≤ cost v (.call f (.call "#sliceRaw" [b, i, j] :: rest)) := by
  have loops : ElabLoopMeasure.stmtCount s = 0 := by
    have blocks := h.1
    cases s <;> simp_all only [RawStmt.blocks, ElabLoopMeasure.stmtCount, List.cons_ne_nil]
  have roots : ∀ a ∈ s.exprs, a ∈ statementCallExprs s := by
    intro a ha
    unfold statementCallExprs
    split
    · exact .tail _ ha
    · exact ha
  have inner : peak (cost v) s ≤ cost v (.call "#sliceRaw" [b, i, j]) :=
    peak_le.mpr ⟨fun a ha => root_payment (h.2 a (roots a ha)), by simp [h.1]⟩
  apply Nat.le_trans (by simpa only [SlicePayment.stmtCost, loops, Nat.add_zero] using inner)
  change _ ≤ v f + max (cost v (.call "#sliceRaw" [b, i, j])) _
  omega

end Local

/-- Exact earlier-component and final-component comparisons at the raw opening
sites outside `LocalStmt`. These are the success and membership guards of
`SliceCodings.Remaining`, before deriving the internal callback path. -/
def RawBounds (leading payment q : Call → ElabScope → Nat) : Prop :=
  ∀ sc f rest t b i j v pre s, opensView f = true →
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre →
    ¬ LocalStmt b i j s →
    let e := Call.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest))
    leading (.stmt s) sc < leading e sc ∨
      (leading (.stmt s) sc = leading e sc ∧ payment (.stmt s) sc < payment e sc) ∨
      (leading (.stmt s) sc = leading e sc ∧ payment (.stmt s) sc = payment e sc ∧
        q (.stmt s) sc < q e sc)

/-- The checked sites at which the production components must transfer the
comparisons to `q`. Both ties are required at each site. -/
structure TieTransfers (C : Contract) (R : RawExpr → RawExpr → Prop)
    (leading payment q : Call → ElabScope → Nat) : Prop where
  request : ∀ sc e a, SliceRequest R e a → hoistCost C a < hoistCost C e →
    leading (.hoist a) sc = leading (.hoist e) sc →
    payment (.hoist a) sc = payment (.hoist e) sc →
    q (.hoist a) sc < q (.hoist e) sc
  held : ∀ sc off len ix past x ix', R ix ix' →
    let e := RawExpr.call "#sliceIndex" [off, len, ix, past]
    let s := RawStmt.decl (.named "uint") x (some ix')
    RankPotential.stmtCost C sc s < hoistCost C e →
    leading (.stmt s) sc = leading (.hoist e) sc →
    payment (.stmt s) sc = payment (.hoist e) sc →
    q (.stmt s) sc < q (.hoist e) sc
  copy : ∀ sc t view v pre copy (T : RawTy) L j r s,
    inlineSliceOpen t view = .ok (v, pre) →
    ElementCopy (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) copy →
    s ∈ sliceCopyBody v T L j r copy →
    leading (.stmt s) sc = leading (.hoist (.call "#sliceCopy" [view])) sc →
    payment (.stmt s) sc = payment (.hoist (.call "#sliceCopy" [view])) sc →
    q (.stmt s) sc < q (.hoist (.call "#sliceCopy" [view])) sc
  localPrelude : ∀ sc f rest t b i j v pre s, opensView f = true →
    inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre →
    LocalStmt b i j s →
    let e := RawExpr.call f (.call "#sliceRaw" [b, i, j] :: rest)
    RankPotential.stmtCost C sc s < hoistCost C e →
    leading (.stmt s) sc = leading (.hoist e) sc →
    payment (.stmt s) sc = payment (.hoist e) sc →
    q (.stmt s) sc < q (.hoist e) sc

/-- The measured payment of a hoist and of a statement in one scope. -/
structure Payments (u : ElabScope → String → Nat) (payment : Call → ElabScope → Nat) : Prop where
  hoist : ∀ e sc, payment (.hoist e) sc = cost (u sc) e
  stmt : ∀ s sc, payment (.stmt s) sc = SlicePayment.stmtCost (u sc) s

/-- Lift the landed count and payment comparisons at the actual charged
expressions, with the original opening guard and tail throughout. -/
theorem bounds (counts : Counts w leading)
    (paid : Payments u payment)
    (leadCharges : ∀ sc, Charges (w sc)) (payCharges : ∀ sc, Charges (u sc))
    (copies : ∀ sc, 2 ≤ u sc "#sliceCopy")
    (keepCount : ∀ sc e a, R e a → count (w sc) a ≤ count (w sc) e)
    (keepPayment : ∀ sc e a, R e a → cost (u sc) a ≤ cost (u sc) e)
    (within : ∀ e a, R e a → Within C e a)
    (transfer : TieTransfers C R leading payment q) (raw : RawBounds leading payment q) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (pair (pair leading payment) q) := by
  have opening (sc : ElabScope) (f : String) (rest : List RawExpr) {t b i j v pre s}
      (hf : opensView f = true)
      (run : inlineSliceOpen t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) (mem : s ∈ pre) :
      WellFoundedRelation.rel (pair (pair leading payment) q (.stmt s) sc)
        (pair (pair leading payment) q (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest))) sc) := by
    by_cases localCase : LocalStmt b i j s
    · obtain ⟨lead, last⟩ := SliceCodings.local_bounds C sc (w sc) f rest localCase
      refine of_le ?_ (fun _ => ?_) (transfer.localPrelude sc f rest t b i j v pre s hf run mem
        localCase last)
      · rw [counts.hoist, counts.stmt]
        apply Nat.le_trans lead
        change _ ≤ w sc f + max (count (w sc) (.call "#sliceRaw" [b, i, j])) _
        omega
      · rw [paid.stmt, paid.hoist]
        exact local_payment localCase f rest
    · exact nested_iff.mpr (raw sc f rest t b i j v pre s hf run mem localCase)
  refine ⟨?_, ?_⟩
  · intro sc e a h
    refine of_le ?_ (fun _ => ?_) (transfer.request sc e a h (SliceCodings.request_strict within h))
    · rw [counts.hoist, counts.hoist]
      exact SliceCodings.request_count (leadCharges sc) (keepCount sc) h
    · rw [paid.hoist, paid.hoist]
      exact SlicePayment.request_cost (payCharges sc) (keepPayment sc) h
  · intro sc e s h
    have countBound := SliceCodings.statement_count_or_raw (keepCount sc) h
    cases h with
    | @held ix ix' off len past x hr =>
      refine of_le ?_ (fun _ => ?_) (transfer.held sc off len ix past x ix' hr
        (SliceDecodeCosts.sliceIndex_held x (within _ _ hr)))
      · rw [counts.stmt, counts.hoist]
        have hv := keepCount sc _ _ hr
        change max (max (count (w sc) ix') 0) 0 ≤ w sc "#sliceIndex" +
          max (count (w sc) off) (max (count (w sc) len) (max (count (w sc) ix) _))
        omega
      · rw [paid.stmt, paid.hoist]
        have hv := keepPayment sc _ _ hr
        change max (cost (u sc) ix') 0 + 0 ≤ u sc "#sliceIndex" +
          max (cost (u sc) off) (max (cost (u sc) len) (max (cost (u sc) ix) _))
        omega
    | @copy t view v pre copy s T L j r run hc mem =>
      rcases countBound with low | ⟨f, t', b, i, k, v', pre', rest, shape, rawRun, rawMem⟩
      · refine of_le (by simpa only [counts.stmt, counts.hoist] using low) (fun _ => ?_)
          (transfer.copy sc t view v pre copy T L j r s run hc mem)
        rw [paid.stmt, paid.hoist]
        have pay := SlicePayment.copyBody_cost (u := u sc) run T L j r hc s mem
        have credit := copies sc
        change SlicePayment.stmtCost (u sc) s ≤ u sc "#sliceCopy" + max (cost (u sc) view) 0
        omega
      · cases shape
        exact opening sc "#sliceCopy" [] rfl rawRun rawMem
    | @prelude f t view v pre s rest hf run mem =>
      rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
      · cases mem
      · exact opening sc f rest hf run mem

/-- The guarded raw comparison and the tie transfers are necessary for the
bounds, even before choosing the scoped charge models. -/
theorem residuals_of_bounds
    (B : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (pair (pair leading payment) q)) :
    TieTransfers C R leading payment q ∧ RawBounds leading payment q := by
  have tied {i e sc} (h : WellFoundedRelation.rel (pair (pair leading payment) q i sc)
      (pair (pair leading payment) q (.hoist e) sc))
      (first : leading i sc = leading (.hoist e) sc)
      (second : payment i sc = payment (.hoist e) sc) : q i sc < q (.hoist e) sc := by
    simpa only [first, second, Nat.lt_irrefl, eq_self, false_or, true_and] using nested_iff.mp h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro sc e a h _
    exact tied (B.request sc e a h)
  · intro sc off len ix past x ix' h
    dsimp only
    intro _
    exact tied (B.statement sc _ _ (.held off len past x h))
  · intro sc t view v pre copy T L j r s run hc mem
    exact tied (B.statement sc _ _ (.copy T L j r run hc mem))
  · intro sc f rest t b i j v pre s hf run mem _
    dsimp only
    intro _
    exact tied (B.statement sc _ _ (.prelude rest hf run mem))
  · intro sc f rest t b i j v pre s hf run mem _
    exact nested_iff.mp (B.statement sc _ _ (.prelude rest hf run mem))

/-- The dedicated bounds fit the scoped production entry without changing its
structural premise. The route consumer supplies all three arguments. -/
example [FreshNames] {k : DecodeKnot C}
    (structural : ScopedEntryRoute.MemberScoped C R (pair (pair leading payment) q))
    (dedicated : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (pair (pair leading payment) q))
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (selected : f ≠ "#array")
    (slice : Conversion.dedicated f args = true) :
    SliceEntryBelow (ElabV3.weightedRank C (pair (pair leading payment) q))
      (ElabV3.weightedRank C (pair (pair leading payment) q) (.hoist (.call f args)) sc)
      k f args sc st memo :=
  ScopedEntryRoute.sliceEntry_below NestedBuiltinLift.nested_trans structural dedicated out
    f args sc st memo selected slice

section Reserve
open OutputCodings (CodingsWithin codingCost codings callWeights coders)
open LoopPayment (OutputsKeep hoistWeights)

private def sourceOperand : RawExpr := .call "#sliceAt" []
private def byteIndex : RawExpr := .call "#bytesIndex" [sourceOperand, .num 0, .num 1]
private def shifted (a : RawExpr) : RawExpr :=
  .binop .mod (.binop .shr a (.binop .mulW (.num 8) (.binop .subW (.num 0) (.name "i"))))
    (.num 256)

private def oneOutput (v e a : RawExpr) : Prop := e = sourceOperand ∧ a = v

private theorem shifted_edge (v : RawExpr) : SliceRequest (oneOutput v) byteIndex (shifted v) :=
  .shifted 1 (.inl ⟨rfl, rfl⟩) (.inr ⟨"i", rfl⟩)

/-- The landed output restrictions do not transfer the shifted byte-index
comparison to the leading charges that reserve for `ecrecover`. -/
theorem reserved_count_rises :
    ∃ (R : RawExpr → RawExpr → Prop) (e a : RawExpr),
      (∀ b v, R b v → CodingsWithin b v ∧ Within (default : Contract) b v) ∧
      OutputsKeep R ∧ SliceRequest R e a ∧
      let u := BuiltinCodings.reserve (codingCost { funs := [] })
      count u e < count u a := by
  let v := RawExpr.call "ecrecover" []
  refine ⟨oneOutput v, byteIndex, shifted v, ?_, ?_, shifted_edge v, by decide⟩
  · rintro b a ⟨rfl, rfl⟩
    refine ⟨fun sc => ?_, by unfold Within; decide⟩
    have free : coders.contains "ecrecover" = false := by decide
    change codingCost sc "ecrecover" ≤ codingCost sc "#sliceAt"
    exact (show codingCost sc "ecrecover" = 0 by
      unfold codingCost
      rw [free] <;> rfl) ▸ Nat.zero_le _
  · rintro b a ⟨rfl, rfl⟩
    exact Nat.le_refl 0

/-- Raising the payment at `#slice` can also invalidate the same transfer,
even where the leading count (including its reserve) ties. -/
theorem reserved_payment_rises :
    ∃ (R : RawExpr → RawExpr → Prop) (e a : RawExpr),
      (∀ b v, R b v → CodingsWithin b v ∧ Within (default : Contract) b v) ∧
      OutputsKeep R ∧ SliceRequest R e a ∧
      let u := BuiltinCodings.reserve (codingCost { funs := [] })
      count u a = count u e ∧
        cost (SlicePayment.sliced hoistWeights.call) e <
          cost (SlicePayment.sliced hoistWeights.call) a := by
  let v := RawExpr.call "#slice" []
  refine ⟨oneOutput v, byteIndex, shifted v, ?_, ?_, shifted_edge v, by decide⟩
  · rintro b a ⟨rfl, rfl⟩
    refine ⟨fun sc => ?_, by unfold Within; decide⟩
    have free : coders.contains "#slice" = false := by decide
    change codingCost sc "#slice" ≤ codingCost sc "#sliceAt"
    exact (show codingCost sc "#slice" = 0 by
      unfold codingCost
      rw [free] <;> rfl) ▸ Nat.zero_le _
  · rintro b a ⟨rfl, rfl⟩
    exact Nat.le_refl 0

end Reserve

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceNested.local_payment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms local_payment

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceNested.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceNested.residuals_of_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms residuals_of_bounds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceNested.reserved_count_rises' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_count_rises

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceNested.reserved_payment_rises' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms reserved_payment_rises

end Solidity.ElabKnotLaws.RankClosed.SliceNested
