import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementStructural
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-! The depth component at the successful rewrite edge of an unchecked statement. -/

namespace Solidity.ElabKnotLaws.RankClosed.EntryLastUnchecked

open Semantics ElabV2 ElabAgree
open RankPotential (bind_ok)
open EntryLastComponent
open LoopCodings (most most_le)
open RaisedStatementStructural (Unchecks KeepsRoots uncheck_roots)
open StatementLexLift (Stays)

attribute [local irreducible] RawExpr.uncheck depth depths

-- Read the two existing private interfaces without changing their owning modules.
run_cmd do
  let source := `Solidity.Correctness.Elab.KnotStable.RankClosed
  let owner := `Solidity.ElabKnotLaws.RankClosed
  let imports := [(`LoopPreparationPeak, [`mapMFuel_keep, `mapM_args]),
    (`EntryLastComponent, [`constructors, `args_le])]
  let declarations := imports.flatMap fun (mod, names) => names.map fun name =>
    Lean.OpenDecl.explicit name (Lean.mkPrivateNameCore (source ++ mod) (owner ++ mod ++ name))
  Lean.Elab.Command.modifyScope fun scope => { scope with openDecls := declarations ++ scope.openDecls }

private theorem mapped_depths {F : RawExpr → Except String RawExpr} {as bs : List RawExpr}
    {B : Nat} (keep : ∀ a b, F a = .ok b → enc B (depth b) ≤ enc B (depth a))
    (run : as.mapM F = .ok bs) : enc B (depths bs) ≤ enc B (depths as) :=
  args_le (mapM_args (fun a _ b => keep a b) run)

private theorem folded_depth {a b : RawExpr} {B : Nat} (run : a.foldConst = .ok b) :
    enc B (depth b) ≤ enc B (depth a) := by
  rcases ElabHoist.foldConst_same_or_lit a b run with rfl | literal
  · exact Nat.le_refl _
  · unfold RawExpr.isLit at literal
    split at literal <;> first | (simp only [depth, enc_zero, Nat.zero_le]; done) | cases literal

/-- The arithmetic rewrite never adds expression depth, including under encoders. -/
theorem uncheck_depth {a b : RawExpr} (run : a.uncheck = .ok b) : Le (depth b) (depth a) := by
  refine le_iff.2 fun B => ?_
  unfold RawExpr.uncheck at run
  refine mapMFuel_keep constructors (fun a b stepRun => ?_) _ a b run
  obtain ⟨mid, fold, stepRun⟩ := bind_ok stepRun
  refine Nat.le_trans (show enc B (depth b) ≤ enc B (depth mid) from ?_) (folded_depth fold)
  cases mid <;> simp only [] at stepRun <;> cases stepRun
  case binop.refl op a b =>
    cases op <;> simp only [depth, step_eq, id] <;> first | exact Nat.le_refl _ | exact enc_up (Nat.le_refl _)
  all_goals first | exact Nat.le_refl _ | (simp only [depth]; exact Nat.le_refl _)

private theorem enc_depths (B : Nat) (as : List RawExpr) :
    enc B (depths as) = most (fun e => enc B (depth e)) as := by
  induction as <;> simp only [depths, most, enc_zero, enc_sup, *]

private theorem asks_mapped {s t : RawStmt} {B : Nat}
    (run : s.mapExprsM RawExpr.uncheck = .ok t) :
    enc B (depths (asks t)) ≤ enc B (depths (asks s)) := by
  have ordinary (hs : asks s = s.exprs) (ht : asks t = t.exprs) :
      enc B (depths (asks t)) ≤ enc B (depths (asks s)) := by
    rw [hs, ht]
    exact depths_le.2 fun e he => by
      obtain ⟨a, ha, rfl | rewritten⟩ := RawStmt.mapExprsM_origin _ s t run e he
      · exact depth_mem ha
      · exact Nat.le_trans (le_iff.1 (uncheck_depth rewritten) B) (depth_mem ha)
  cases s
  case call e as =>
    obtain ⟨e', he, run⟩ := bind_ok run
    obtain ⟨as', ha, run⟩ := bind_ok run
    cases run
    have own := le_iff.1 (uncheck_depth he) B
    have args := mapped_depths (fun _ _ h => le_iff.1 (uncheck_depth h) B) ha
    simp only [asks, depths, depth, sup_zero]
    apply toll_mono
    simp only [enc_sup]
    omega
  all_goals
    apply ordinary rfl
    simp only [RawStmt.mapExprsM] at run
    (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)) <;>
      cases run <;> rfl

private theorem mapped_asks_bound {B n : Nat} {s t : RawStmt}
    (run : s.mapExprsM RawExpr.uncheck = .ok t)
    (low : ∀ e ∈ asks s, enc B (depth e) ≤ n) : ∀ e ∈ asks t, enc B (depth e) ≤ n :=
  depths_le.1 (Nat.le_trans (asks_mapped run) (depths_le.2 low))

private theorem mapped_args_bound {B n : Nat} {as bs : List RawExpr}
    (run : as.mapM RawExpr.uncheck = .ok bs)
    (low : ∀ e ∈ as, enc B (depth e) ≤ n) : ∀ e ∈ bs, enc B (depth e) ≤ n :=
  depths_le.1 (Nat.le_trans (mapped_depths (fun _ _ h => le_iff.1 (uncheck_depth h) B) run)
    (depths_le.2 low))

private theorem mapped_option_bound {B n : Nat} {a b : Option RawExpr}
    (run : a.mapM RawExpr.uncheck = .ok b)
    (low : ∀ e ∈ a.toList, enc B (depth e) ≤ n) : ∀ e ∈ b.toList, enc B (depth e) ≤ n := by
  have mapped : (RawStmt.ret a).mapExprsM RawExpr.uncheck = .ok (.ret b) := by
    simp only [RawStmt.mapExprsM, run]
    rfl
  exact mapped_asks_bound mapped low

/-- The expressions requested by a rewritten statement have bounded depth. -/
private theorem asks_keep (B : Nat) : KeepsRoots (fun e => enc B (depth e)) asks := by
  intro s t run
  rw [most_le]
  have low := most_le.1 (Nat.le_refl (most (fun e => enc B (depth e)) (asks s)))
  unfold Unchecks at run
  rw [uncheckStmts.eq_def] at run
  cases s <;> try cases ‹OFMode›
  all_goals first
    | (cases run; done)
    | (obtain ⟨_, own, run⟩ := bind_ok run
       obtain ⟨_, _, result⟩ := bind_ok run
       cases result
       exact mapped_asks_bound own low)
    | (try simp only [pure_bind] at run
       repeat' obtain ⟨_, _, run⟩ := bind_ok run
       cases run
       simp only [asks, RawStmt.exprs, List.forall_mem_append, List.forall_mem_cons,
         List.not_mem_nil, false_implies, implies_true, and_true] at low ⊢
       all_goals first
         | exact low
         | (have numeral (v : Nat) : enc B (depth (.num v)) = 0 := by rw [depth, enc_zero]
            have rewritten {a b : RawExpr} (h : a.uncheck = .ok b) :=
              le_iff.1 (uncheck_depth h) B
            grind [mapped_args_bound, mapped_option_bound]))

private def loopInvariants : RawStmt → List RawExpr
  | .loop a .. | .whileLoop a .. | .doWhile a .. | .forLoop a .. => [.tuple a.inv]
  | _ => []

private def invariantCount : RawExpr → Nat
  | .tuple as => as.length
  | _ => 0

private theorem loop_invariants_keep : KeepsRoots invariantCount loopInvariants := by
  intro s t run
  unfold Unchecks at run
  rw [uncheckStmts.eq_def] at run
  cases s <;> try cases ‹OFMode›
  all_goals first
    | (cases run; done)
    | (obtain ⟨_, own, run⟩ := bind_ok run
       obtain ⟨_, _, result⟩ := bind_ok run
       cases result
       simp only [RawStmt.mapExprsM] at own
       repeat' obtain ⟨_, _, own⟩ := bind_ok own
       cases own
       exact Nat.le_refl _)
    | (try simp only [pure_bind] at run
       repeat' obtain ⟨_, _, run⟩ := bind_ok run
       cases run
       exact Nat.le_refl _)

private theorem deep_bound {g : RawExpr → Nat} {roots : RawStmt → List RawExpr}
    (keeps : KeepsRoots g roots) {ss out : List RawStmt} (run : uncheckStmts ss = .ok out)
    {t : RawStmt} (mem : t ∈ out) :
    most g (t.flatMapDeep roots) ≤ most g ((RawStmt.unchecked ss).flatMapDeep roots) :=
  uncheck_roots keeps run (fun s hs => most_le.2 fun r hr => by
    apply most_le.1 (Nat.le_refl (most g ((RawStmt.unchecked ss).flatMapDeep roots))) r
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨ss, .head _, List.mem_flatMap.2 ⟨s, hs, hr⟩⟩)) t mem

/-- The requested expressions of the emitted child, including those in its nested blocks. -/
theorem unchecked_deep {ss out : List RawStmt} (run : uncheckStmts ss = .ok out)
    {t : RawStmt} (mem : t ∈ out) : Le (deep t) (deep (.unchecked ss)) := by
  refine le_iff.2 fun B => ?_
  simp only [deep, enc_depths]
  exact deep_bound (asks_keep B) run mem

/-- The maximum number of joined invariants does not rise. The rewrite retains each loop specification. -/
theorem unchecked_joined {ss out : List RawStmt} (run : uncheckStmts ss = .ok out)
    {t : RawStmt} (mem : t ∈ out) : joined t ≤ joined (.unchecked ss) :=
  deep_bound loop_invariants_keep run mem

/-- The last component does not rise at any emitted child of the unchecked rewrite. -/
theorem unchecked_level {ss out : List RawStmt} (run : uncheckStmts ss = .ok out)
    {t : RawStmt} (mem : t ∈ out) : Le (EntryLastComponent.level (.stmt t)) (EntryLastComponent.level (.stmt (.unchecked ss))) := by
  have low := unchecked_deep run mem
  have joins := unchecked_joined run mem
  simp only [EntryLastComponent.level, show word (.unchecked ss) = false from rfl,
    show quiet (.unchecked ss) = false from rfl, Bool.false_eq_true, if_false]
  by_cases hw : word t = true
  · rw [if_pos hw]
    unfold Le raise
    omega
  · rw [if_neg hw]
    by_cases hq : quiet t = true
    · rw [if_pos hq]
      unfold Le raise at *
      omega
    · rw [if_neg hq]
      unfold Le raise at *
      omega

/-- The comparison for StatementFinalCore. At the same successful rewrite and membership,
this transfer uses `Stays` for the earlier components and a strict drop of the base. -/
theorem unchecked_keeps {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    {q : Call → ElabScope → Nat} {ss out : List RawStmt} {t : RawStmt} {sc : ElabScope}
    (run : uncheckStmts ss = .ok out) (mem : t ∈ out)
    (stay : Stays d (.stmt t) {sc with unchecked := true, top := false} (d (.stmt (.unchecked ss)) sc))
    (drop : q (.stmt t) {sc with unchecked := true, top := false} < q (.stmt (.unchecked ss)) sc) :
    WellFoundedRelation.rel
      (closing d q (.stmt t) {sc with unchecked := true, top := false})
      (closing d q (.stmt (.unchecked ss)) sc) :=
  keeps stay (unchecked_level run mem) drop

open StatementAnyRank (NestedEdge Holds)

variable [FreshNames] {C : Contract}

/-- The depth comparison at the actual unchecked edge, with the readers fixed by the edge. -/
theorem edge_level {i : Call} {s : RawStmt} {sc sc' : ElabScope}
    (edge : NestedEdge C .unchecked i sc' s sc) : Le (EntryLastComponent.level i) (EntryLastComponent.level (.stmt s)) := by
  cases edge with
  | unchecked run mem => exact unchecked_level run mem

/-- An instance using the raised structural pair and the reason trailing base. -/
theorem raised_trailing (K : String → Prop) :
    Holds (NestedEdge C .unchecked)
      (closing (StatementLexLift.pair (DispatchReserve.value (RaisedStatementStructural.lead K))
        (DispatchReserve.value (RaisedStatementStructural.paid K))) (ReasonTrailing.trailing C)) := by
  intro i sc' s sc edge
  cases edge with
  | unchecked run mem =>
    exact unchecked_keeps run mem
      ((RaisedStatementStructural.raised_rank K).unchecked _ _ _ run _ mem)
      ((ReasonTrailing.trailing_scopeBounds C).1.unchecked _ _ _ run _ mem)

section Checks

private def power : RawExpr := .binop .pow (.name "x") (.name "y")
private def spec : RawLoopSpec := { inv := [power, .bool true], dec := some power }
private def invocation : RawStmt := .call (.field (.name "f") "address") [power]
private def update : RawStmt := .incDec .postInc (.name "x")
private def attempt : RawStmt :=
  .tryCall (.name "r") "f" [power] [] [invocation] [] (some "code") []
    [.forLoop spec [update] (some power) [update] [invocation]]

#guard uncheckStmts [attempt] matches
  .ok [.tryCall _ _ [.binop .powW ..] _ [.call _ [.binop .powW ..]] [] _ []
    [.forLoop { inv := [.binop .pow .., .bool true], dec := some (.binop .pow ..), .. }
      [.opAssign .addW _ (.num 1)] (some (.binop .powW ..)) [.opAssign .addW _ (.num 1)]
      [.call _ [.binop .powW ..]]]]

#guard EntryLastComponent.level (.stmt invocation) == (2, 1)
#guard joined attempt == 2
#guard EntryLastComponent.level (.stmt (.unchecked [update])) == (0, 1)
#guard EntryLastComponent.level (.stmt (.opAssign .addW (.name "x") (.num 1))) == (0, 1)

end Checks

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastUnchecked.uncheck_depth' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms uncheck_depth
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastUnchecked.edge_level' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms edge_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastUnchecked.unchecked_keeps' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryLastUnchecked.raised_trailing' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_trailing

end Solidity.ElabKnotLaws.RankClosed.EntryLastUnchecked
