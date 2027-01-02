import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLevelHoist
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTurnRoutes
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailEntryAnyRank

/-!
# The level of a dispatch tree through a written name

The tests use the original reader's tag, and the candidates receive the prepared names.
Their maximum determines when the landed refined drop transfers to the call-tail charge.
The earlier floored charges are compared at the same reader and parent by
`earlier_floored_iff`. On an earlier tie, `written_edges` transfers the refined
drop where the level stays. At the request in `fails_at_bool8` the earlier
components tie, the level rises, and the final charge increases.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer
open Semantics ElabV2 ElabV3 ElabAgree HoistCallTailDecreases CallArm CallTrailing
open TailDispatchAssembly (tree)
open TailLexLift (TailRequest)
open TailCodings (Declared)
open TryPushCodings (Written)
open FreshCallValue (refined)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f dst : String} {args rest : List RawExpr} {h tag : RawExpr}
  {ys : List String} {cands : List (String × Nat)}
  {t : Call → ElabScope → Nat}

/-- Use the landed arithmetic and tree bounds without widening their original interfaces. -/
local elab "borrow " m:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit (id.getId.appendAfter "'") (Lean.mkPrivateNameCore
      (`Solidity.Correctness.Elab.KnotStable.RankClosed ++ m.getId)
      (`Solidity.ElabKnotLaws.RankClosed ++ m.getId ++ id.getId))) ++ s.openDecls }
borrow EntryLevelHoist mem_le names_tally panic_le revert_le
borrow EntryTailDispatch chain_weighs world
borrow EntryTail callee_operand
borrow CallTrailing tower_high

private theorem names : DispatchNames (ys.map RawExpr.name) := fun _ he => by
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
  exact ⟨y, rfl⟩

private theorem fail_level {M n : Nat} :
    CallTrailing.level C M (.stmt (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert)) ≤ n := by
  split
  · exact panic_le'
  · exact revert_le'

/-- The level is bounded exactly when the test, if present, and every candidate are bounded. -/
theorem level_le_iff {M n : Nat} :
    CallTrailing.level C M (tree sc tag dst ys cands) ≤ n ↔
      (cands ≠ [] → 2 * tally C M tag ≤ n) ∧
        ∀ c ∈ cands, 2 * count c.1 ys.length ≤ n := by
  refine ⟨?_, ?_⟩
  · induction cands with
    | nil => simp
    | cons c cs ih =>
      intro low
      have test := (statement_level (C := C) (M := M)
        (.ite (.binop .eqB tag (.num c.2))
          [.assign (.name dst) (.call c.1 (ys.map RawExpr.name))]
          [CallArm.memoryChain tag dst (ys.map RawExpr.name)
            (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) cs]))
      have bound := Nat.le_trans (test.1 _ (.head _)) low
      have arm := test.2 _ (.head _) _ (.head _)
      have call := (statement_level (C := C) (M := M) (.assign (.name dst)
        (.call c.1 (ys.map RawExpr.name)))).1 _ (.tail _ (.head _))
      have here := Nat.le_trans call (Nat.le_trans arm low)
      have later := ih (Nat.le_trans (test.2 _ (.tail _ (.head _)) _ (.head _)) low)
      simp only [tally, Nat.max_zero] at bound
      simp only [tally, names_tally' (names (ys := ys)), List.length_map, Nat.add_zero] at here
      exact ⟨fun _ => bound, List.forall_mem_cons.mpr ⟨here, later.2⟩⟩
  · rintro ⟨test, arms⟩
    cases cands with
    | nil => exact fail_level
    | cons c cs =>
      apply EntryLevelHoist.chain_le (test (List.cons_ne_nil _ _)) fail_level
      intro g hg
      simpa only [names_tally' (names (ys := ys)), List.length_map, Nat.add_zero] using arms g hg

/-- At the parent of a written call the tag is covered. Every candidate must fit the
largest operand tally, including candidates whose names carry earlier charges. -/
theorem level_stays_iff (written : Written f) (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ z, tag = .name z) :
    CallTrailing.level C (params sc) (tree sc tag dst ys cands) ≤ CallTrailing.level C (params sc) (.hoist (.call f args)) ↔
      ∀ c ∈ cands, count c.1 ys.length ≤ tallies C (params sc) args := by
  have tagLow : tally C (params sc) tag ≤ tallies C (params sc) args := by
    rcases callee_operand' v ht with hm | ⟨z, rfl⟩
    · exact mem_le' hm
    · exact Nat.zero_le _
  have parent : CallTrailing.level C (params sc) (.hoist (.call f args)) = 2 * tallies C (params sc) args := by
    simp only [CallTrailing.level, tally, count, if_pos written, Nat.zero_add]
  rw [parent, level_le_iff]
  constructor
  · intro low c hc
    have := low.2 c hc
    omega
  · intro arms
    exact ⟨fun _ => Nat.mul_le_mul_left 2 tagLow, fun c hc => Nat.mul_le_mul_left 2 (arms c hc)⟩

private theorem last_rises {i j : Call} (base : Follows C t)
    (rise : CallTrailing.level C (params sc) j < CallTrailing.level C (params sc) i)
    (covers : refined C j sc ≤ grown C (CallTrailing.level C (params sc) j) (refined C i sc)) :
    last C t j sc < last C t i sc := by
  let k := CallTrailing.level C (params sc) j
  let n := refined C i sc
  let g := grown C k n
  have tall := base j (.hoist (tower g)) sc { funs := [] } (by
    rw [tower_high']
    change refined C j sc ≤ g at covers
    omega)
  have paid := charge_mono base (Nat.le_refl k) covers
  have low := charge_mono base (Nat.succ_le_of_lt rise) (Nat.le_refl n)
  change charge C t (k + 1) n ≤ charge C t (CallTrailing.level C (params sc) i) n at low
  change charge C t k (refined C j sc) ≤ charge C t k g at paid
  change t (.hoist (tower g)) { funs := [] } + charge C t k g ≤
    charge C t (CallTrailing.level C (params sc) i) n at low
  unfold last
  change t j sc + charge C t k (refined C j sc) < t i sc + charge C t (CallTrailing.level C (params sc) i) n
  omega

section Charges
open EntryTailDispatch (Covers comp weigh weigh_le owed due dues leading calls loops)

/-- The floor absorbs each declared candidate's charge, and the failure literal is free.
The tag contributes only when there is a test. -/
theorem floored_tree {G : ElabScope → RawExpr → Nat} (cover : Covers (G sc) 1 sc)
    (known : ∀ c ∈ cands, Declared sc c.1) :
    comp G 1 (tree sc tag dst ys cands) sc = (if cands = [] then 0 else G sc tag) - 1 := by
  let fail := if sc.selfFrame || sc.retainFailureData then panicRevert else .revert
  have stop : fail = .revert ∨ fail = panicRevert := by dsimp [fail]; split <;> simp
  change weigh (G sc) (CallArm.memoryChain tag dst (ys.map RawExpr.name) fail cands) - 1 = _
  cases cands with
  | nil =>
    have zero := chain_weighs' (tag := .num 0) (dst := dst) (cands := []) cover (names (ys := ys))
      (n := 1) (cover.toConditions.node_le rfl nofun) (Nat.le_refl _) known stop
    simp only [CallArm.memoryChain, List.foldr_nil] at zero ⊢
    change weigh (G sc) fail - 1 = 0
    omega
  | cons c cs =>
    simp only [List.cons_ne_nil, if_false]
    have low := chain_weighs' (tag := tag) (dst := dst) cover (names (ys := ys))
      (n := max (G sc tag) 1) (Nat.le_max_left _ _) (Nat.le_max_right _ _) known stop
    have high := (weigh_le.mp (Nat.le_refl (weigh (G sc)
      (CallArm.memoryChain tag dst (ys.map RawExpr.name) fail (c :: cs))))).1
      (.binop .eqB tag (.num c.2)) (.head _)
    have mem := cover.toConditions.mem (e := .binop .eqB tag (.num c.2)) (a := tag) (.head _)
    have := Nat.le_trans mem high
    omega

/-- At the original written parent only the operands contribute to either floored charge. -/
theorem floored_parent {D : ElabScope → String → Prop} {u : ElabScope → String → Nat} (written : Written f) :
    comp (fun sc => due (D sc) (u sc)) 1 (.hoist (.call f args)) sc = dues (D sc) (u sc) args - 1 := by
  simp only [comp, due, owed, if_pos written]

/-- With free calls, the tree pays only for powers in its tag when there is a test.
Both forms of the failure leaf and every candidate have zero charge here. -/
theorem loops_tree :
    loops (tree sc tag dst ys cands) sc = if cands = [] then 0 else OutputsPayment.powers tag := by
  have stop : (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) =
      .revert ∨ (if sc.selfFrame || sc.retainFailureData then panicRevert else .revert) = panicRevert := by
    split <;> simp
  have low {n : Nat} :=
    DeclaredCallValueRemainingPaymentCharges.memoryChain_le_iff (tag := tag) (dst := dst)
      (sc := sc) (cands := cands) (u := fun _ => 0) (n := n) (names (ys := ys)) stop
  have bounds {n : Nat} : loops (tree sc tag dst ys cands) sc ≤ n ↔
      (if cands = [] then 0 else OutputsPayment.powers tag) ≤ n := by
    rw [low]
    change ((cands ≠ [] → OutputsPayment.powers tag ≤ n) ∧ _ ∧ _) ↔ _
    by_cases empty : cands = [] <;> simp [empty]
  exact Nat.le_antisymm (bounds.mpr (Nat.le_refl _)) (bounds.mp (Nat.le_refl _))

/-- The earlier components of the floored call-tail rank. -/
noncomputable abbrev earlier : Call → ElabScope → Nat × Nat × Nat :=
  TailLexLift.pair leading (TailLexLift.pair calls loops)

/-- The exact earlier strict comparison at the tree, in its original reader. -/
theorem earlier_lt_iff :
    WellFoundedRelation.rel (earlier (tree sc tag dst ys cands) sc) (earlier (.hoist (.call f args)) sc) ↔
      leading (tree sc tag dst ys cands) sc < leading (.hoist (.call f args)) sc ∨
      leading (tree sc tag dst ys cands) sc = leading (.hoist (.call f args)) sc ∧
        (calls (tree sc tag dst ys cands) sc < calls (.hoist (.call f args)) sc ∨
         calls (tree sc tag dst ys cands) sc = calls (.hoist (.call f args)) sc ∧
           loops (tree sc tag dst ys cands) sc < loops (.hoist (.call f args)) sc) := by
  change Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)
    (earlier (tree sc tag dst ys cands) sc) (earlier (.hoist (.call f args)) sc) ↔ _
  simp only [Prod.lex_def, earlier, TailLexLift.pair]
  rfl

/-- A floored component drops exactly when the parent's operands exceed the floor
and the charge of the tag if tested. Declared candidates are covered by the floor. -/
theorem floored_drop_iff {D : ElabScope → String → Prop} {u : ElabScope → String → Nat} (written : Written f)
    (cover : Covers (due (D sc) (u sc)) 1 sc) (known : ∀ c ∈ cands, Declared sc c.1) :
    comp (fun sc => due (D sc) (u sc)) 1 (tree sc tag dst ys cands) sc <
      comp (fun sc => due (D sc) (u sc)) 1 (.hoist (.call f args)) sc ↔
      1 < dues (D sc) (u sc) args ∧ (cands ≠ [] → due (D sc) (u sc) tag < dues (D sc) (u sc) args) := by
  rw [floored_tree cover known, floored_parent written]
  by_cases empty : cands = []
  · simp only [empty, if_true, Nat.zero_sub, ne_eq, not_true_eq_false, false_implies, and_true]
    omega
  · rw [if_neg empty]
    have test : (cands ≠ [] → due (D sc) (u sc) tag < dues (D sc) (u sc) args) ↔ _ :=
      ⟨fun h => h empty, fun h _ => h⟩
    rw [test]
    omega

/-- All three earlier components stay below or equal to those of the original parent.
The tree constructor uses no comparison of hoisted outputs. -/
theorem earlier_stays (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ z, tag = .name z) (len : ys.length = rest.length)
    (size : cands.length ≤ C.funs.length) (known : ∀ c ∈ cands, Declared sc c.1) :
    leading (tree sc tag dst ys cands) sc ≤ leading (.hoist (.call f args)) sc ∧
    calls (tree sc tag dst ys cands) sc ≤ calls (.hoist (.call f args)) sc ∧
    loops (tree sc tag dst ys cands) sc ≤ loops (.hoist (.call f args)) sc := by
  have r : TailRequest C (fun _ _ => False) sc f args (tree sc tag dst ys cands) :=
    .dispatchTree dst v ht len size known
  exact ⟨EntryTailDispatch.comp_stays EntryTailDispatch.leading_covers (fun _ _ h => h.elim) r,
    EntryTailDispatch.comp_stays EntryTailDispatch.calls_covers (fun _ _ h => h.elim) r,
    EntryTailDispatch.loops_stays (fun _ _ h => h.elim) r⟩

/-- On a written dispatch either floored operand gap or a strict power drop pays
before the last component. The componentwise upper bounds make this test exact. -/
theorem earlier_floored_iff (written : Written f) (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ z, tag = .name z) (len : ys.length = rest.length)
    (size : cands.length ≤ C.funs.length) (known : ∀ c ∈ cands, Declared sc c.1) :
    let l := EntryTailDispatch.coders sc
    let u := DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)
    let D := EntryTailDispatch.Spared sc
    WellFoundedRelation.rel (earlier (tree sc tag dst ys cands) sc) (earlier (.hoist (.call f args)) sc) ↔
      (1 < dues (fun _ => False) l args ∧ (cands ≠ [] → due (fun _ => False) l tag < dues (fun _ => False) l args)) ∨
      (1 < dues D u args ∧ (cands ≠ [] → due D u tag < dues D u args)) ∨
      (if cands = [] then 0 else OutputsPayment.powers tag) < OutputsPayment.powers (.call f args) := by
  dsimp only
  have stay := earlier_stays (dst := dst) (ys := ys) v ht len size known
  have lead := floored_drop_iff (D := fun _ _ => False) (u := EntryTailDispatch.coders)
    (dst := dst) (ys := ys) (args := args) written EntryTailDispatch.leading_covers known (tag := tag)
  have pay := floored_drop_iff (D := EntryTailDispatch.Spared)
    (u := fun _ => DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call))
    (dst := dst) (ys := ys) (args := args) written EntryTailDispatch.calls_covers known (tag := tag)
  rw [← lead, ← pay, ← loops_tree (sc := sc) (dst := dst) (ys := ys), earlier_lt_iff]
  have parentPower : loops (.hoist (.call f args)) sc = OutputsPayment.powers (.call f args) := rfl
  rw [← parentPower]
  change _ ↔ leading (tree sc tag dst ys cands) sc < leading (.hoist (.call f args)) sc ∨
    calls (tree sc tag dst ys cands) sc < calls (.hoist (.call f args)) sc ∨
    loops (tree sc tag dst ys cands) sc < loops (.hoist (.call f args)) sc
  omega
end Charges

section Transfer
open EntryTurnRoutes (quiet_rank quiet_hoist tail_quiet)
open EntryTupleLast (rank)
variable {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
local infix:50 " ≺ " => WellFoundedRelation.rel

/-- The exact comparison with any earlier rank. The turn is quiet at both sites. -/
theorem rank_iff (r : TailRequest C R sc f args (tree sc tag dst ys cands)) :
    Lowers (rank d (last C t)) sc f args (tree sc tag dst ys cands) ↔
      d (tree sc tag dst ys cands) sc ≺ d (.hoist (.call f args)) sc ∨
      d (tree sc tag dst ys cands) sc = d (.hoist (.call f args)) sc ∧
        last C t (tree sc tag dst ys cands) sc < last C t (.hoist (.call f args)) sc :=
  (quiet_rank (tail_quiet r) quiet_hoist).trans Prod.lex_def

/-- If the raised level's added charge covers the parent's refined value,
the earlier component must drop strictly. -/
theorem rank_iff_of_covered_rise (base : Follows C t)
    (r : TailRequest C R sc f args (tree sc tag dst ys cands))
    (rise : CallTrailing.level C (params sc) (.hoist (.call f args)) < CallTrailing.level C (params sc) (tree sc tag dst ys cands))
    (cover : refined C (.hoist (.call f args)) sc ≤
      grown C (CallTrailing.level C (params sc) (.hoist (.call f args))) (refined C (tree sc tag dst ys cands) sc)) :
    Lowers (rank d (last C t)) sc f args (tree sc tag dst ys cands) ↔
      d (tree sc tag dst ys cands) sc ≺ d (.hoist (.call f args)) sc := by
  rw [rank_iff r]
  exact ⟨fun low => low.elim id fun ⟨_, low⟩ =>
    (Nat.not_lt_of_ge (Nat.le_of_lt (last_rises base rise cover)) low).elim, Or.inl⟩

/-- A written tree drops on an earlier strict comparison, or on an earlier tie with
its candidates within the level budget of the original operands. -/
theorem written_tree (base : Follows C t) (out : Outputs C R sc)
    (written : Written f) (v : ValueCall C sc f args h rest)
    (ht : tag = h ∨ tag ∈ rest ∨ ∃ z, tag = .name z) (len : ys.length = rest.length)
    (size : cands.length ≤ C.funs.length) (known : ∀ c ∈ cands, Declared sc c.1)
    (low : d (tree sc tag dst ys cands) sc ≺ d (.hoist (.call f args)) sc ∨
      d (tree sc tag dst ys cands) sc = d (.hoist (.call f args)) sc ∧
        ∀ c ∈ cands, count c.1 ys.length ≤ tallies C (params sc) args) :
    Lowers (rank d (last C t)) sc f args (tree sc tag dst ys cands) := by
  have r : TailRequest C R sc f args (tree sc tag dst ys cands) := .dispatchTree dst v ht len size known
  refine (rank_iff r).mpr (low.imp_right fun ⟨eq, arms⟩ => ⟨eq, ?_⟩)
  have cost : refined C (tree sc tag dst ys cands) sc < refined C (.hoist (.call f args)) sc :=
    TailLexLift.boundsV2_iff_requests.mp
      (TailLexLift.boundsV2_mono out.within (RefinedPotential.refined_tailBoundsV2 C)) _ _ _ _ r
  exact transfer base (base _ _ _ _ cost) (Nat.le_of_lt cost) ((level_stays_iff written v ht).mpr arms)

/-- The written subfamily of the direct branch of `TailEntryAnyRank.entry_split`.
The assembly can combine it with its separate comparison for non-written names. -/
theorem written_edges (base : Follows C t) (out : ∀ sc, Outputs C R sc)
    (compare : ∀ sc f args h rest tag dst ys cands, Written f →
      ValueCall C sc f args h rest → (tag = h ∨ tag ∈ rest ∨ ∃ z, tag = .name z) →
      ys.length = rest.length → cands.length ≤ C.funs.length → (∀ c ∈ cands, Declared sc c.1) →
      d (tree sc tag dst ys cands) sc ≺ d (.hoist (.call f args)) sc ∨
      d (tree sc tag dst ys cands) sc = d (.hoist (.call f args)) sc ∧
        ∀ c ∈ cands, count c.1 ys.length ≤ tallies C (params sc) args) :
    TailEntryAnyRank.Drops (TailEntryAnyRank.TailEdge C R
      (fun sc f args i => Written f ∧ EntryTail.OpenTree C sc f args i)) (rank d (last C t)) := by
  intro sc i e edge
  cases edge with
  | mk r placed mem =>
    obtain ⟨written, _, h, rest, tag, dst, ys, cands, v, ht, len, size, known, rfl⟩ := mem
    exact written_tree base (out sc) written v ht len size known
      (compare sc _ _ h rest tag dst ys cands written v ht len size known)
end Transfer

section Witness
open EntryTailDispatch (leading calls loops)
open EntryTupleLast (rank)
private abbrev witnessScope : ElabScope := { funs := world'.funs }
private abbrev witnessTree := tree witnessScope (.name "bool8") "x" [] [(callValueName, 1)]
private theorem witness_written : Written "bool8" := .type .bool 8

private theorem witness_value : ValueCall world' witnessScope "bool8" [] (.name "bool8") [] := by
  have earlier : Conversion.earlierBuiltin "bool8" = false := by decide
  have cast : castTy? "bool8" = none := by
    have first {s : String} (hs : 0 < s.endPos.byteIdx) (ne : "bool8".get 0 ≠ s.get 0) :=
      HoistConditional.prefix_first_ne_export "bool8" s hs ne
    unfold castTy? narrowTy?
    rw [first (by decide) (by decide), first (by decide) (by decide)]; rfl
  refine ⟨⟨⟨rfl, rfl, by rw [earlier, Bool.and_false]⟩, ?_, by decide⟩,
    .inr ⟨by decide, rfl, rfl⟩, ?_⟩
  · simp only [Conversion.select, earlier, cast]
    decide
  · rintro _ ⟨⟩
    decide

/-- At `bool8()` with the declared `#callValue` candidate, the full request is admitted.
The three floored components tie, the level rises, and the last component cannot pay. -/
theorem fails_at_bool8 (base : Follows world' t) :
    TailRequest world' R witnessScope "bool8" [] witnessTree ∧
    EntryTail.OpenTree world' witnessScope "bool8" [] witnessTree ∧
    earlier witnessTree witnessScope = earlier (.hoist (.call "bool8" [])) witnessScope ∧
    CallTrailing.level world' (params witnessScope) (.hoist (.call "bool8" [])) <
      CallTrailing.level world' (params witnessScope) witnessTree ∧
    ¬ Lowers (rank earlier (last world' t)) witnessScope "bool8" [] witnessTree := by
  have known : ∀ c ∈ [(callValueName, 1)], Declared witnessScope c.1 := by decide
  have r : TailRequest world' R witnessScope "bool8" [] witnessTree :=
    .dispatchTree "x" witness_value (.inl rfl) rfl (Nat.le_refl _) known
  have lev : CallTrailing.level world' (params witnessScope) (.hoist (.call "bool8" [])) = 0 := by
    simp only [CallTrailing.level, tally, count, if_pos witness_written, tallies]
  have rise : CallTrailing.level world' (params witnessScope) (.hoist (.call "bool8" [])) <
      CallTrailing.level world' (params witnessScope) witnessTree := by
    apply Nat.lt_of_not_ge
    intro low
    have hc := (level_stays_iff (dst := "x") (ys := []) (cands := [(callValueName, 1)])
      witness_written witness_value (.inl rfl)).mp low _ (.head _)
    simp only [count_self, List.length_nil, tallies] at hc
    omega
  have covers : refined world' (.hoist (.call "bool8" [])) witnessScope ≤
      grown world' (CallTrailing.level world' (params witnessScope) (.hoist (.call "bool8" [])))
        (refined world' witnessTree witnessScope) := by
    rw [lev]
    have small : refined world' (.hoist (.call "bool8" [])) witnessScope ≤ 1000 := by decide
    unfold grown
    have mul := Nat.le_mul_of_pos_left (2112 * (refined world' witnessTree witnessScope + 18))
      (show 0 < 3 * RankPotential.unit world' + 28 + 0 by omega)
    omega
  have stays := earlier_stays (dst := "x") (ys := []) witness_value (.inl rfl) rfl (Nat.le_refl _) known
  have leadZero : leading (.hoist (.call "bool8" [])) witnessScope = 0 := by
    change EntryTailDispatch.owed (fun _ => False) (EntryTailDispatch.coders witnessScope) "bool8" 0 - 1 = 0
    rw [EntryTailDispatch.owed, if_pos witness_written]
  have callZero : calls (.hoist (.call "bool8" [])) witnessScope = 0 := by
    change EntryTailDispatch.owed (EntryTailDispatch.Spared witnessScope)
      (DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)) "bool8" 0 - 1 = 0
    rw [EntryTailDispatch.owed, if_pos witness_written]
  have leadTie := Nat.le_antisymm stays.1 (leadZero ▸ Nat.zero_le _)
  have callTie := Nat.le_antisymm stays.2.1 (callZero ▸ Nat.zero_le _)
  have loopTie := Nat.le_antisymm stays.2.2 (show _ ≤ loops (.hoist (.call "bool8" [])) witnessScope from Nat.zero_le _)
  have tie : earlier witnessTree witnessScope = earlier (.hoist (.call "bool8" [])) witnessScope :=
    Prod.ext leadTie (Prod.ext callTie loopTie)
  refine ⟨r, ⟨.inl witness_written, _, _, _, _, _, _, witness_value, .inl rfl, rfl, Nat.le_refl _, known, rfl⟩,
    tie, rise, fun low => ?_⟩
  have strict := (rank_iff_of_covered_rise base r rise covers).mp low
  rw [tie] at strict
  exact Stratified.irrefl _ strict
end Witness

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.level_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms level_le_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.level_stays_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms level_stays_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.floored_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms floored_tree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.loops_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loops_tree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.earlier_floored_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms earlier_floored_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.rank_iff_of_covered_rise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rank_iff_of_covered_rise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.written_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms written_tree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.written_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms written_edges
/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer.fails_at_bool8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fails_at_bool8

end Solidity.ElabKnotLaws.RankClosed.TailDispatchLevelTransfer
