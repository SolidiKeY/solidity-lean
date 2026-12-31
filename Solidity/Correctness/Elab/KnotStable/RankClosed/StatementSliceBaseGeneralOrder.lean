import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-! The selected decrease for the slice-base memory declaration, in the order of
`AnyHoistV2`. The base is hoisted before preprocessing. Only a synthesized
dynamic memory array enters the resolved declaration, which runs its own
preprocessing, hoisting and final binding at the original reader. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementSliceBaseGeneralOrder

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open AnyHoistV2 (WithinV2 low_hoistsV2)
open StatementCasesV2 (Always)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

private abbrev measured (C : Contract) (p : Call → ElabScope → α) :=
  knotWith (ElabV3.weightedRank C p) C

private abbrev sliceStmt (x : String) (e : RawExpr) : RawStmt :=
  .declMemory (.named "#sliceBase") x (some e)

/-- The reader guard for preserving the outer call of a memory initializer. -/
def keepsCall (sc : ElabScope) (f : String) : Bool :=
  (sc.funs.find? (·.1 == f)).any (fun (_, d) => !d.retStorage)

/-- The expression passed to the ordinary hoister by memory-declaration preparation,
when the declaration does not prepare a retained call's arguments. -/
def initializerHoist (sc : ElabScope) : RawExpr → Option RawExpr
  | .newArr _ n => some n
  | .call f args => if keepsCall sc f then none else some (.call f args)
  | r => some r

/-- Comparisons for the initializer's reached preparation and final-binding routes,
at the reader of the slice-base statement. -/
structure InitializerComparisons (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope) (r : RawExpr) : Prop where
  hoist : ∀ a, initializerHoist sc r = some a → ∀ i, Requests C R a i →
    WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)
  argument : ∀ f args, r = .call f args → keepsCall sc f = true →
    ∀ a ∈ args, ∀ i, Requests C R a i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)
  lateCopy : ∀ f args, r = .call f args → keepsCall sc f = true →
    C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) →
    ∀ T y z, WellFoundedRelation.rel (p (.stmt (.declMemory T y (some (.name z)))) sc) (p (.stmt s) sc)
  result : ∀ f args, Left R r (.call f args) →
    CallBelow C sc f args (fun i =>
      (i = .callRet f args none 256 false false false false ∨ ∃ t, i = .stmt t) →
      WellFoundedRelation.rel (p i sc) (p (.stmt s) sc))

/-- The comparisons for `#sliceBase`. The inner comparisons are needed at
the type resolved by synthesis, after the base hoist and declaration preprocessing. -/
structure SliceBaseComparisons (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) : Prop where
  base : ∀ x e sc i, Requests C R e i →
    WellFoundedRelation.rel (p i sc) (p (.stmt (sliceStmt x e)) sc)
  initializer : ∀ x e sc (Γ : ECtx) v, R e v → ∀ E
    (path : MPath C Γ.toNCtx.ctx (.ref (.array E))),
    synth C Γ.toNCtx v = .ok (.mpath (.ref (.array E)) path) → ∀ r,
    Prepared C sc Γ (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some v))
      (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some r)) →
    InitializerComparisons C R p (sliceStmt x e) sc r

private theorem memoryArguments (out : WithinV2 C R p) {s sc r}
    (cmp : InitializerComparisons C R p s sc r)
    (f : String) (args : List RawExpr) (form : r = .call f args) (keep : keepsCall sc f = true)
    (st memo) :
    Below C (measured C p) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo := by
  obtain ⟨sites, trace, all⟩ := HoistCallTailDecreases.arguments_coveredV2
    (k := measured C p) (sc := sc) (P := Under C p s sc)
    (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha st memo => (HoistCallTailDecreases.hoist_covered
      (fun e sc st m v st' m' run => out e sc v ⟨st, m, st', m', run⟩) a sc st memo).mono
      fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by
        cases same
        exact ReceiverPushDecreasesV2.underV2_request request (cmp.argument f args form keep a ha i request))
    (fun order declared T y z _ _ => Prod.Lex.right _ (cmp.lateCopy f args form keep order declared T y z))
  exact ⟨sites, .ofV1 trace, all⟩

private theorem memoryFinal {s sc r} (cmp : InitializerComparisons C R p s sc r)
    (T : RawTy) (x : String) (v : RawExpr) (left : Left R r v) (st memo) :
    Below C (measured C p) (Under C p s sc)
      (fun K => (callBodyRec C K).elabStmt1 (.declMemory T x (some v))) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases v <;> try exact .const _ _ _ _
  case call f args =>
    unfold elabStmt1With
    refine .bind (.const _ _ _ _) fun t _ _ _ => ?_
    cases t with
    | prim => exact .const _ _ _ _
    | ref T =>
      have call := cmp.result f args left
      refine .bind (elabMemCall_below f args T _ sc _ _
        (fun _ _ => Prod.Lex.right _ (call.result none 256 (.inl rfl))) ?_) fun _ _ _ _ =>
          .const _ _ _ _
      intro h rest callee ty st memo
      exact dispatch_below h ty rest sc st memo
        (fun T y e t he ht _ _ => Prod.Lex.right _ (call.capture h rest callee T y e t he ht (.inr ⟨t, rfl⟩)))
        (fun tag dst fail ys cands ht len count declared failure _ _ =>
          Prod.Lex.right _ (call.tree h rest callee tag dst fail ys cands ht len count declared failure
            (.inr ⟨_, rfl⟩)))

private theorem memoryMap (K : DecodeKnot C)
    (T : RawTy) (x : String) (r : RawExpr) :
    (do
      let v ← ((RawStmt.declMemory T x (some r)).mapExprsM fun e => do
        let q ← (callBodyRec C K).hoist e
        modify (· ++ q.1)
        pure q.2 : StateT (SProg C) ElabM RawStmt).run []
      pure (v.2, v.1)) =
    ((callBodyRec C K).hoist r >>= fun v => pure ([] ++ v.1, .declMemory T x (some v.2))) := by
  funext sc st memo
  simp only [RawStmt.mapExprsM, Option.mapM, StateT.run, StateT.bind, StateT.lift, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.pure, bind, pure, liftM, monadLift, MonadLift.monadLift,
    Functor.map, StateT.map]
  cases h : (callBodyRec C K).hoist r sc st memo <;>
    simp only [ReaderT.bind, ReaderT.pure, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, StateT.modifyGet, h]

private theorem memoryPrepare (out : WithinV2 C R p) {s sc r}
    (cmp : InitializerComparisons C R p s sc r) (T : RawTy) (x : String)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P v st memo, Left R r v →
      Below C (measured C p) (Under C p s sc) (fun K => G K (P, .declMemory T x (some v))) sc st memo) :
    Below C (measured C p) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistStmt (.declMemory T x (some r)) >>= G K) sc st memo := by
  have outputs e scope st m v st' m' run := out e scope v ⟨st, m, st', m', run⟩
  have whole (reach : initializerHoist sc r = some r) (st memo) :
      Below C (measured C p) (Under C p s sc)
        (fun K => (callBodyRec C K).hoist r >>= fun v =>
          G K ([] ++ v.1, .declMemory T x (some v.2))) sc st memo := by
    refine .bind (low_hoistsV2 out (cmp.hoist r reach) st memo) fun v st' m' run => ?_
    apply tail
    cases form : settled r with
    | false => exact .inl ⟨form, outputs r sc st memo v st' m' run⟩
    | true => exact .inr (.inl (hoist_settled _ r form _ _ _ _ _ _ run))
  simp only [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  cases r <;> dsimp only
  all_goals try
    (simp only [pure_bind, memoryMap, bind_assoc]; exact whole rfl _ _)
  case newArr T' n =>
    simp only [bind_assoc, pure_bind]
    exact .bind (low_hoistsV2 out (cmp.hoist n rfl) _ _) fun v _ _ _ =>
      tail v.1 (.newArr T' v.2) _ _ (.inr (.inl rfl))
  case call f args =>
    simp only [bind_assoc]
    refine .known (F := read) rfl ?_
    refine choose_bind (fun keep => ?_) fun skip => ?_
    · simp only [bind_assoc, pure_bind]
      refine .bind (memoryArguments out cmp f args rfl keep _ _) fun v st' m' run => ?_
      exact tail v.1 (.call f v.2) st' m' (.inr (.inr ⟨f, args, v.2, rfl, rfl,
        HoistCallTailDecreases.prepared_of_outputs (outputs := outputs) _ f args _ _ _ _ _ _ run,
        prepared_count _ _ f args _ _ _ _ _ _ run⟩))
    · simp only [pure_bind, memoryMap, bind_assoc]
      exact whole (by simp [initializerHoist, keepsCall, skip]) _ _

private theorem bytesMemory {Γ : ECtx} {T : RawTy} {x : String} {r : RawExpr} {s' : RawStmt}
    (h : bytesStmt C Γ (.declMemory T x (some r)) = .ok s') :
    ∃ r', s' = .declMemory T x (some r') := by
  obtain ⟨_, step, rest⟩ := bind_ok h
  obtain ⟨_, outer, eq⟩ := bind_ok step
  obtain ⟨_, _, eq'⟩ := bind_ok outer
  cases eq'; cases eq; cases rest
  exact ⟨_, rfl⟩

private theorem resolvedMemory (out : WithinV2 C R p) {s sc}
    (T : RawTy) (x : String) (v : RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (cmp : ∀ r, Prepared C sc st.1 (.declMemory (.array T) x (some v)) (.declMemory (.array T) x (some r)) →
      InitializerComparisons C R p s sc r) :
    Below C (measured C p) (Under C p s sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.declMemory (.array T) x (some v))) sc st memo := by
  unfold elabStmtPWith
  repeat' first
    | (recorded_pass fact
       obtain ⟨_, eq⟩ := bytesMemory fact; cases eq)
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    have low := cmp _ own_recorded
    refine memoryPrepare out low _ _ _ _ _ fun P v st memo left => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (memoryFinal low _ _ v left _ _) fun _ _ _ _ => ?_
    repeat' first | exact .const _ _ _ _ | refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_

/-- The `StatementFamilies.sliceBase` field, for every scope, state and memo. -/
theorem sliceBase (out : WithinV2 C R p) (cmp : SliceBaseComparisons C R p) :
    ∀ x e, Always C p (.declMemory (.named "#sliceBase") x (some e)) := by
  intro x e sc st memo
  change Below C (measured C p) (Under C p (sliceStmt x e) sc)
    (fun K => knotF C K (.stmt (sliceStmt x e))) sc st memo
  simp only [StmtConditional.statementEntry_eq, sliceStmt, elabStmtPClosedWith_sliceBase,
    sliceBasePrefix, bind_assoc, pure_bind]
  refine .bind (low_hoistsV2 out (cmp.base x e sc) st memo) fun ⟨P, v⟩ st' m' run => ?_
  have related := out e sc (P, v) ⟨st, memo, st', m', run⟩
  refine .known (F := ctx) rfl ?_
  unfold sliceBaseContinue
  refine .bind (.const _ _ _ _) fun t _ _ lifted => ?_
  obtain ⟨synthesized, same⟩ := lift_ok lifted
  cases same
  cases t with
  | path _ _ => exact .const _ _ _ _
  | val _ _ => exact .const _ _ _ _
  | mpath T path =>
    cases T with
    | prim _ => exact .const _ _ _ _
    | ref T =>
      cases T with
      | struct _ => exact .const _ _ _ _
      | fixed _ _ => exact .const _ _ _ _
      | mapping _ _ => exact .const _ _ _ _
      | array E =>
        simp only [rawTyW_array]
        exact .bind (resolvedMemory out _ x v _ _ (cmp.initializer x e sc _ v related E path synthesized))
          fun _ _ _ _ => .const _ _ _ _

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementSliceBaseGeneralOrder.sliceBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceBase

end Solidity.ElabKnotLaws.RankClosed.StatementSliceBaseGeneralOrder
