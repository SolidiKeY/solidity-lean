import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-! Selected-site decreases for initialized memory declarations outside the
`#sliceBase` rewrite. The certificate follows size-expression hoisting, retained
call preparation and result binding, and ordinary memory right-hand sides,
under the hoist output and callback comparison premises. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementMemoryInitGeneralOrder
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.HoistCallTailDecreases (Requests)
open AnyHoistV2 (WithinV2 low_hoistsV2)

variable {C : Contract} [FreshNames]

/-- The prepared call is retained for result binding when it names a declared
function whose declaration has `retStorage = false`. -/
def retainsCall (sc : ElabScope) (f : String) : Bool :=
  (sc.funs.find? (·.1 == f)).any (fun (_, d) => !d.retStorage)

/-- When preparation hoists the whole initializer. -/
def hoistsWhole (sc : ElabScope) : RawExpr → Prop
  | .newArr .. => False
  | .call f _ => retainsCall sc f = false
  | _ => True

/-- Comparisons for the requests of the prepared initializer, at its reader. -/
structure InitializerBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (sc : ElabScope) (r : RawExpr) (P : Call → Prop) : Prop where
  size : ∀ U n, r = .newArr U n → ∀ i, Requests C R n i → P i
  whole : hoistsWhole sc r → ∀ i, Requests C R r i → P i
  argument : ∀ f args, r = .call f args → retainsCall sc f = true →
    ∀ a ∈ args, ∀ i, Requests C R a i → P i
  lateCopy : ∀ f args, r = .call f args → retainsCall sc f = true →
    C.evalOrder.binaryLeftToRight = true → (f = "constructor" ∨ sc.funs.any (·.1 == f) = true) →
    ∀ T y z, P (.stmt (.declMemory T y (some (.name z))))

/-- The memory specialization of `CallBelow`, including its dispatch statements
and the result request with an empty slot and width 256. -/
abbrev MemoryCallBounds (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr)
    (P : Call → Prop) : Prop :=
  CallBelow C sc f args fun i =>
    match i with
    | .callRet _ _ res w .. => res = none → w = 256 → P i
    | _ => P i

omit [FreshNames] in
private theorem map_memory_result (f : RawExpr → Except String RawExpr)
    {T : RawTy} {x : String} {e : RawExpr} {s : RawStmt}
    (h : (RawStmt.declMemory T x (some e)).mapExprsM f = .ok s) :
    ∃ r, s = .declMemory T x (some r) := by
  cases run : f e <;> simp [RawStmt.mapExprsM, Option.mapM, run, Functor.map, bind, pure,
    Except.map, Except.bind, Except.pure] at h
  exact ⟨_, h.symm⟩

private theorem bytes_memory {Γ : ECtx} {T : RawTy} {x : String} {e : RawExpr} {s : RawStmt}
    (h : bytesStmt C Γ (.declMemory T x (some e)) = .ok s) :
    ∃ e', s = .declMemory T x (some e') := by
  obtain ⟨_, step, rest⟩ := bind_ok h
  obtain ⟨_, outer, eq⟩ := bind_ok step
  obtain ⟨_, _, eq'⟩ := bind_ok outer
  cases eq'; cases eq; cases rest
  exact ⟨_, rfl⟩

private theorem memory_final {k : DecodeKnot C} {B : DecodeSite → Prop} (T : RawTy)
    (x : String) (e : RawExpr) (sc st memo)
    (called : ∀ f as, e = .call f as →
      MemoryCallBounds C sc f as fun i => ∀ st memo, B ⟨i, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.declMemory T x (some e))) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases e <;> try exact .const _ _ _ _
  rename_i f as
  unfold elabStmt1With
  refine .bind (.const _ _ _ _) fun t _ _ _ => ?_
  split
  · have h := called f as rfl
    refine .bind (elabMemCall_below f as _ _ sc _ _ (h.result none 256 rfl rfl) ?_)
      fun _ _ _ _ => .const _ _ _ _
    exact fun c rest callee ty st memo =>
      dispatch_below c ty rest sc st memo (h.capture c rest callee) (h.tree c rest callee)
  · exact .const _ _ _ _

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {R : RawExpr → RawExpr → Prop}

private theorem memory_args (out : WithinV2 C R p) {s : RawStmt} {sc : ElabScope}
    (f : String) (args : List RawExpr) (st memo)
    (low : ∀ a ∈ args, ∀ i, Requests C R a i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc))
    (late : C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      ∀ T y z, WellFoundedRelation.rel (p (.stmt (.declMemory T y (some (.name z)))) sc) (p (.stmt s) sc)) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo := by
  obtain ⟨sites, trace, all⟩ := HoistCallTailDecreases.arguments_coveredV2 (P := Under C p s sc)
    (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha st memo => (HoistCallTailDecreases.hoist_covered
      (fun e sc st m o st' m' run => out e sc o ⟨st, m, st', m', run⟩) a sc st memo).mono
      fun _ ⟨same, req⟩ => by
        cases same; exact ReceiverPushDecreasesV2.underV2_request req (low a ha _ req))
    (fun on known T y z _ _ => Prod.Lex.right _ (late on known T y z))
  exact ⟨sites, .ofV1 trace, all⟩

private theorem map_memory (K : DecodeKnot C) (T : RawTy) (x : String) (e : RawExpr) :
    (do
      let (s, P) ← (RawStmt.mapExprsM (fun a => do
        let (Q, a) ← (callBodyRec C K).hoist a
        modify (· ++ Q)
        pure a) (.declMemory T x (some e)) : StateT (SProg C) ElabM RawStmt).run []
      pure (P, s)) =
      ((callBodyRec C K).hoist e >>= fun v => pure (v.1, .declMemory T x (some v.2))) := by
  funext sc st memo
  simp only [RawStmt.mapExprsM, Option.mapM, Functor.map, StateT.map, StateT.run, StateT.bind, StateT.lift, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, bind, pure, liftM, monadLift, MonadLift.monadLift]
  cases h : (callBodyRec C K).hoist e sc st memo <;>
    simp only [ReaderT.bind, ReaderT.pure, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, List.nil_append, h]

private theorem memory_prepare_eq (K : DecodeKnot C) (T : RawTy) (x : String) (r : RawExpr) :
    (callBodyRec C K).hoistStmt (.declMemory T x (some r)) =
      (match r with
      | .newArr U n => do
        let v ← (callBodyRec C K).hoist n
        pure (v.1, .declMemory T x (some (.newArr U v.2)))
      | .call f args => do
        let sc ← read
        if retainsCall sc f then
          let v ← (callBodyRec C K).hoistCallArgs f args
          pure (v.1, .declMemory T x (some (.call f v.2)))
        else
          let v ← (callBodyRec C K).hoist (.call f args)
          pure (v.1, .declMemory T x (some v.2))
      | _ => do
        let v ← (callBodyRec C K).hoist r
        pure (v.1, .declMemory T x (some v.2))) := by
  rw [StmtConditional.statementPrepare_eq]
  cases r
  case newArr => rfl
  case call =>
    simp only [hoistStmtWith, retainsCall, map_memory, pure_bind]
  all_goals simp only [hoistStmtWith, map_memory, pure_bind]

private theorem whole_below (out : WithinV2 C R p) {s r} {sc : ElabScope}
    (T : RawTy) (x : String) (small : ∀ i, Requests C R r i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc))
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P v st memo, Left R r v → Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => G K (P, .declMemory T x (some v))) sc st memo) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) (fun K => (callBodyRec C K).hoist r >>= fun v =>
      G K (v.1, .declMemory T x (some v.2))) sc st memo := by
  refine .bind (low_hoistsV2 out small st memo) fun v _ _ run => tail _ _ _ _ ?_
  cases form : settled r with
  | false => exact .inl ⟨form, out r sc v ⟨_, _, _, _, run⟩⟩
  | true => exact .inr (.inl (hoist_settled (knotWith (ElabV3.weightedRank C p) C) r form _ _ _ _ _ _ run))

private theorem prepare_below (out : WithinV2 C R p) {s r} {sc : ElabScope}
    (T : RawTy) (x : String) (bounds : InitializerBounds C R sc r fun i => WellFoundedRelation.rel (p i sc) (p (.stmt s) sc))
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P v st memo, Left R r v → Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => G K (P, .declMemory T x (some v))) sc st memo) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistStmt (.declMemory T x (some r)) >>= G K) sc st memo := by
  simp only [memory_prepare_eq]
  cases r
  case newArr T' n =>
    simp only [bind_assoc, pure_bind]
    exact .bind (low_hoistsV2 out (bounds.size T' n rfl) st memo)
      fun _ _ _ _ => tail _ _ _ _ (.inr (.inl rfl))
  case call f args =>
    simp only [bind_assoc]
    refine .bind (.const _ _ _ _) fun sc' _ _ same => ?_
    cases same
    refine choose_bind (fun retained => ?_) (fun notRetained => ?_)
    · simp only [bind_assoc, pure_bind]
      refine .bind (memory_args out f args _ _ (bounds.argument f args rfl retained)
        (bounds.lateCopy f args rfl retained)) fun v _ _ run => ?_
      exact tail _ _ _ _ (.inr (.inr ⟨f, args, v.2, rfl, rfl,
        HoistCallTailDecreases.prepared_of_outputs
        (fun a sc st memo v st' memo' run => out a sc v ⟨st, memo, st', memo', run⟩) _ f args _ _ _ _ _ _ run,
        HoistCallTailDecreases.prepared_length _ _ f args _ _ _ _ _ _ run⟩))
    · simp only [bind_assoc, pure_bind]
      exact whole_below out T x (bounds.whole (Bool.eq_false_iff.mpr notRetained)) G _ _ tail
  all_goals
    simp only [bind_assoc, pure_bind]
    exact whole_below out T x (bounds.whole trivial) G _ _ tail

omit [FreshNames] in
private theorem lifted_pass {k : DecodeKnot C} {B : DecodeSite → Prop} {β γ : Type}
    {sc st memo} (pass : Except String β) (G : DecodeKnot C → β → ElabM γ)
    (tail : ∀ v, pass = .ok v → ∀ memo', Below C k B (fun K => G K v) sc st memo') :
    Below C k B (fun K => ElabM.lift pass >>= G K) sc st memo := by
  refine .bind (.const _ _ _ _) fun v st' memo' run => ?_
  obtain ⟨step, same⟩ := lift_ok run
  cases same
  exact tail v step memo'

private theorem memory_below {k : DecodeKnot C} {B : DecodeSite → Prop} {V : RawExpr → RawExpr → Prop}
    (T : RawTy) (x : String) (e : RawExpr) (guard : T ≠ .named "#sliceBase") (sc st memo)
    (prepare : ∀ r, Prepared C sc st.1 (.declMemory T x (some e)) (.declMemory T x (some r)) →
      ∀ (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) st memo,
      (∀ P v st memo, V r v → Below C k B (fun K => G K (P, .declMemory T x (some v))) sc st memo) →
        Below C k B (fun K => (callBodyRec C K).hoistStmt (.declMemory T x (some r)) >>= G K) sc st memo)
    (called : ∀ r, Prepared C sc st.1 (.declMemory T x (some e)) (.declMemory T x (some r)) →
      ∀ f as, V r (.call f as) → MemoryCallBounds C sc f as fun i => ∀ st memo, B ⟨i, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.declMemory T x (some e)))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback C _ sc _
    (fun y v eq => guard (RawStmt.declMemory.inj eq).1) rfl _ _) ?_
  unfold elabStmtPWith
  dsimp -zeta only
  split
  · rename_i eq
    first | exact (guard eq).elim | exact (guard (RawStmt.declMemory.inj eq).1).elim
  simp (config := { zeta := false }) only [pure_bind]
  refine Below.known (F := read) (v := sc) (st' := st) (memo' := memo) rfl ?_
  refine lifted_pass ((RawStmt.declMemory T x (some e)).mapExprsM (RawExpr.orderNamed sc.funs)) _
    fun orderedStmt ordered nextMemo => ?_
  obtain ⟨e₁, eq⟩ := map_memory_result (T := T) (x := x) (e := e) (s := orderedStmt)
    (RawExpr.orderNamed sc.funs) ordered
  cases eq
  refine Below.known (F := read) (v := sc) (st' := st) rfl ?_
  refine Below.known (F := ctx) (v := st.1) (st' := st) rfl ?_
  refine lifted_pass ((RawStmt.declMemory T x (some e₁)).mapExprsM (fnPure C st.1)) _
    fun typedStmt functions _ => ?_
  obtain ⟨e₂, eq⟩ := map_memory_result (T := T) (x := x) (e := e₁) (s := typedStmt)
    (fnPure C st.1) functions
  cases eq
  refine Below.known (F := ctx) (v := st.1) (st' := st) rfl ?_
  refine lifted_pass (bytesStmt C st.1 (.declMemory T x (some e₂))) _
    fun bytesStmt' bytes _ => ?_
  obtain ⟨e₃, eq⟩ := bytes_memory (T := T) (x := x) (e := e₂) (s := bytesStmt') bytes
  cases eq
  simp only [ite_self, Bool.false_eq_true, if_false]
  refine Below.known (F := read) (v := sc) (st' := st) rfl ?_
  refine Below.known (F := ctx) (v := st.1) (st' := st) rfl ?_
  refine Below.ite (fun _ => ?_) (fun _ => ?_)
  rotate_left
  refine lifted_pass (elabTyW C T) _ fun ty _ _ => ?_
  refine lifted_pass (shapeCheck C st.1 ty.2 e₃) _ fun _ _ _ => ?_
  all_goals
    refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
    keep_check_loop run
    refine Below.known (F := read) (v := sc) (st' := st) rfl ?_
    refine Below.known (F := ctx) (v := st.1) (st' := st) rfl ?_
    refine lifted_pass ((RawStmt.declMemory T x (some e₃)).mapExprsM (narrowPure C sc.unchecked st.1)) _
      fun narrowedStmt narrowed _ => ?_
    obtain ⟨r, eq⟩ := map_memory_result (T := T) (x := x) (e := e₃) (s := narrowedStmt)
      (narrowPure C sc.unchecked st.1) narrowed
    cases eq
    have prep : Prepared C sc st.1 (.declMemory T x (some e)) (.declMemory T x (some r)) :=
      ⟨_, _, _, ordered, functions, bytes, narrowed⟩
    refine prepare r prep _ _ _ fun P v st memo left => ?_
    dsimp -zeta only
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
    refine .bind (memory_final T x v sc _ _ (fun f as eq => called r prep f as (eq ▸ left)))
      fun _ _ _ _ => .const _ _ _ _

/-- Initializers at the original statement reader. Array sizes use the operand
request, retained calls use production's argument schedule, and result binding
uses the actual remaining call, including dispatch captures and its test chain. -/
theorem declMemoryInit (out : WithinV2 C R p) (T : RawTy) (x : String) (e : RawExpr)
    (guard : T ≠ .named "#sliceBase") (sc st memo)
    (low : ∀ Γ r, Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
      InitializerBounds C R sc r fun i => WellFoundedRelation.rel (p i sc) (p (.stmt (.declMemory T x (some e))) sc))
    (called : ∀ Γ r, Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)) →
      ∀ f as, Left R r (.call f as) →
        MemoryCallBounds C sc f as fun i => WellFoundedRelation.rel (p i sc) (p (.stmt (.declMemory T x (some e))) sc)) :
    StmtSelectedDecreasesAt C p (.declMemory T x (some e)) sc st memo := by
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.declMemory T x (some e)) sc)
    (fun K => knotF C K (.stmt (.declMemory T x (some e)))) sc st memo
  refine memory_below (V := Left R) T x e guard sc st memo
    (fun r prep => prepare_below out T x (low _ r prep)) fun r prep f as left => ?_
  have h := called _ r prep f as left
  exact ⟨fun res w empty wide _ _ => Prod.Lex.right _ (h.result res w empty wide),
    fun c rest callee T y a q ha hq _ _ => Prod.Lex.right _ (h.capture c rest callee T y a q ha hq),
    fun c rest callee tag dst fail ys cands ht len bound declared one _ _ =>
      Prod.Lex.right _ (h.tree c rest callee tag dst fail ys cands ht len bound declared one)⟩

#print axioms declMemoryInit

end Solidity.ElabKnotLaws.RankClosed.StatementMemoryInitGeneralOrder
