import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Condition
import Solidity.Correctness.Elab.StmtClosureFallback

/-! Statements of one own expression: production's pure preprocessing, then the
expression's hoists, then the statement's own callbacks. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence

/-- `s'` is the outcome of the pure preprocessing of `s` at the typing context `Γ`. -/
def Prepared [FreshNames] (C : Contract) (sc : ElabScope) (Γ : ECtx) (s s' : RawStmt) : Prop :=
  ∃ s₁ s₂ s₃, s.mapExprsM (RawExpr.orderNamed sc.funs) = .ok s₁ ∧
    s₁.mapExprsM (fnPure C Γ) = .ok s₂ ∧ bytesStmt C Γ s₂ = .ok s₃ ∧
    s₃.mapExprsM (narrowPure C sc.unchecked Γ) = .ok s'

theorem bind_ok {β γ : Type} {x : Except String β} {f : β → Except String γ} {v : γ}
    (h : x >>= f = .ok v) : ∃ w, x = .ok w ∧ f w = .ok v := by
  cases x with
  | error => cases h
  | ok w => exact ⟨w, rfl, h⟩

theorem lift_ok {β : Type} {x : Except String β} {sc : ElabScope} {st st' : ECtx × Nat}
    {memo memo' : CallMemo} {v : β} (h : ElabM.lift x sc st memo = .ok ((v, st'), memo')) :
    x = .ok v ∧ st' = st := by
  cases x with
  | error => cases h
  | ok => cases h; exact ⟨rfl, rfl⟩

/-- A stage of checks only: a run leaves the state as it was. -/
def Keeps {β : Type} (F : ElabM β) : Prop :=
  ∀ sc st memo v st' memo', F sc st memo = .ok ((v, st'), memo') → st' = st

theorem keeps_bind {β γ : Type} {F : ElabM β} {G : β → ElabM γ} (first : Keeps F)
    (next : ∀ v, Keeps (G v)) : Keeps (F >>= G) := fun sc st memo v st' memo' run => by
  obtain ⟨⟨⟨w, st₁⟩, memo₁⟩, one, rest⟩ := bind_ok (x := F sc st memo) run
  exact (next w _ _ _ _ _ _ rest).trans (first _ _ _ _ _ _ one)

theorem keeps_pure {β : Type} (v : β) : Keeps (pure v) :=
  fun _ _ _ _ _ _ run => by cases run; rfl

theorem keeps_throw {β : Type} (e : String) : Keeps (throw e : ElabM β) :=
  fun _ _ _ _ _ _ run => by cases run

theorem keeps_loop {α β : Type} (f : α → β → ElabM (ForInStep β)) (h : ∀ a b, Keeps (f a b))
    (xs : List α) (b : β) : Keeps (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact keeps_pure b
  | cons a xs ih =>
    rw [List.forIn_cons]
    exact keeps_bind (h a b) fun | .done v => keeps_pure v | .yield v => ih v

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- One recorded rewriting pass. -/
scoped macro "recorded_pass " fact:ident : tactic => `(tactic|
  (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
   obtain ⟨$fact, same⟩ := lift_ok run; cases same; clear run))

/-- Recover the unchanged elaboration state after validating a statement's arguments. -/
scoped macro "keep_check_loop " run:ident : tactic => `(tactic|
  (have same := keeps_loop _ (fun _ _ => by
     try dsimp only
     split <;> first
       | exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
       | exact keeps_bind (keeps_pure _) fun _ => keeps_pure _) _ _ _ _ _ _ _ _ $run
   cases same; clear $run))

/-- One stage of production that reads no callback: its value is known, or it is
a rewriting pass of a statement of one expression, whose outcome is recorded. -/
scoped macro "own_stage" : tactic => `(tactic|
  first
  | refine Below.known rfl ?_
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     first
     | cases run
     | (obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
        obtain ⟨_, outer, eq⟩ := bind_ok fact
        obtain ⟨_, _, eq'⟩ := bind_ok outer; cases eq'; cases eq)
     | (obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
        obtain ⟨_, _, eq⟩ := bind_ok fact; cases eq)
     | keep_check_loop run))

/-- The production stages up to the statement's own hoists. -/
scoped macro "own_preprocess" : tactic => `(tactic|
  (refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
   unfold elabStmtPWith
   repeat' first
     | own_stage
     | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))))

/-- Hoisting one own expression keeps the statement's constructor. -/
theorem own_hoist (w : RawExpr → RawStmt) (c : RawExpr)
    (shape : ∀ (K : DecodeKnot C) (c : RawExpr), (callBodyRec C K).hoistStmt (w c) =
      (callBodyRec C K).hoist c >>= fun v => pure ([] ++ v.1, w v.2))
    {sc} (h : Hoists k B sc c) (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (tail : ∀ P c' st memo, Below C k B (fun K => G K (P, w c')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (w c) >>= G K) sc st memo := by
  simp only [shape, bind_assoc, pure_bind]
  exact .bind (h st memo) fun v st memo _ => tail _ v.2 st memo

/-- `own_hoist` where the expressions are `quiet`. -/
theorem hoist_own (w : RawExpr → RawStmt) (c : RawExpr)
    (shape : ∀ (K : DecodeKnot C) (c : RawExpr), (callBodyRec C K).hoistStmt (w c) =
      (callBodyRec C K).hoist c >>= fun v => pure ([] ++ v.1, w v.2))
    (hq : quiet c = true) (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (sc st memo)
    (h : ∀ r ∈ requests C c, ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (tail : ∀ P c' st memo, Below C k B (fun K => G K (P, w c')) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).hoistStmt (w c) >>= G K) sc st memo :=
  own_hoist w c shape (quiet_hoists ⟨hq, h⟩) G st memo tail

omit [FreshNames] in
/-- The hoisting traversal of a statement of one expression is that expression's hoist. -/
theorem mapped_hoist (hoist : RawExpr → ElabM (SProg C × RawExpr)) (w : RawExpr → RawStmt) (r : RawExpr)
    (one : ∀ f : RawExpr → StateT (SProg C) ElabM RawExpr, (w r).mapExprsM f = w <$> f r) :
    ((w r).mapExprsM fun e => do
      let (Q, e) ← hoist e
      modify (· ++ Q)
      pure e : StateT (SProg C) ElabM RawStmt).run [] = hoist r >>= fun v => pure (w v.2, [] ++ v.1) := by
  rw [one]
  funext sc st memo
  simp only [StateT.run, StateT.bind, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.pure, StateT.map, Functor.map, bind, pure, liftM, monadLift, MonadLift.monadLift]
  cases h : hoist r sc st memo <;>
    simp only [ReaderT.bind, ReaderT.pure, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, h]

scoped macro "own_shape " w:term:max : tactic => `(tactic|
  (intro K c
   rw [StmtConditional.statementPrepare_eq]
   unfold hoistStmtWith
   dsimp only
   simp only [mapped_hoist (callBodyRec _ K).hoist $w c (by intro f; simp [RawStmt.mapExprsM]),
     bind_assoc, pure_bind]))

/-- What follows the own hoists: the statement's final arm, then no callback. -/
scoped macro "own_finish" : tactic => `(tactic|
  (intro P c' st memo
   own_stage
   own_stage
   refine Below.bind (Below.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
     fun _ _ _ _ => by (repeat own_stage); exact Below.const _ _ _ _))

/-- The recorded passes are one outcome of the pure preprocessing. -/
scoped macro "own_recorded" : term => `(⟨_, _, _, by assumption, by assumption, by assumption, by assumption⟩)

/-- The own hoists at the recorded outcome, up to the statement's final arm. -/
scoped macro "own_hoists " w:term:max " by " own:ident : tactic => `(tactic|
  (refine own_hoist $w _ (by own_shape $w) ($own _ own_recorded) _ _ _ ?_
   own_finish))

/-- The final arm of a conditional: its two scopes. -/
theorem arm_below (c : RawExpr) (t els : List RawStmt) (sc st memo)
    (body : ∀ s, s ∈ t ∨ s ∈ els → ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => elabStmt1With C (callBodyRec C K) (.ite c t els)) sc st memo := by
  refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine .bind (scope_below _ t sc _ _ fun s m => body s (.inl m)) fun _ _ _ _ => ?_
  exact .bind (scope_below _ els sc _ _ fun s m => body s (.inr m)) fun _ _ _ _ => .const _ _ _ _

/-- `if (c) t else e` first hoists the condition, including any generated statement
callbacks covered by `Hoists`, then elaborates the two branches' statements. -/
theorem ite_hoists (c : RawExpr) (t e : List RawStmt) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.ite c t e) (.ite c' t e) → Hoists k B sc c')
    (body : ∀ s, s ∈ t ∨ s ∈ e → ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.ite c t e))) sc st memo := by
  own_preprocess
  all_goals
    own_hoists (.ite · t e) by own
    exact arm_below _ t e _ _ _ body

/-- `ite_hoists` where the expressions are `quiet`. -/
theorem ite_below (c : RawExpr) (t e : List RawStmt) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.ite c t e) (.ite c' t e) → quiet c' = true ∧
      ∀ r ∈ requests C c', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩)
    (body : ∀ s, s ∈ t ∨ s ∈ e → ∀ st memo, B ⟨.stmt s, {sc with top := false}, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.ite c t e))) sc st memo :=
  ite_hoists c t e sc st memo (fun _ h => quiet_hoists (own _ h)) body

/-- `require(c);` takes its callbacks from hoisting the condition. For
`require(flag = true)` with a mutable local `flag`, `Hoists` covers the generated
assignment even though the condition contributes no ordinary call requests. -/
theorem require_hoists (c : RawExpr) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.require c) (.require c') → Hoists k B sc c') :
    Below C k B (fun K => knotF C K (.stmt (.require c))) sc st memo := by
  own_preprocess
  all_goals
    own_hoists .require by own
    exact .const _ _ _ _

/-- `require_hoists` where the expressions are `quiet`. -/
theorem require_below (c : RawExpr) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.require c) (.require c') → quiet c' = true ∧
      ∀ r ∈ requests C c', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.require c))) sc st memo :=
  require_hoists c sc st memo (fun _ h => quiet_hoists (own _ h))

/-- `assert(c);` takes its callbacks from hoisting the condition. `Hoists` covers
any generated statement callbacks within that hoist. -/
theorem assert_hoists (c : RawExpr) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.assert c) (.assert c') → Hoists k B sc c') :
    Below C k B (fun K => knotF C K (.stmt (.assert c))) sc st memo := by
  own_preprocess
  all_goals
    own_hoists .assert by own
    exact .const _ _ _ _

/-- `assert_hoists` where the expressions are `quiet`. -/
theorem assert_below (c : RawExpr) (sc st memo)
    (own : ∀ c', Prepared C sc st.1 (.assert c) (.assert c') → quiet c' = true ∧
      ∀ r ∈ requests C c', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.assert c))) sc st memo :=
  assert_hoists c sc st memo (fun _ h => quiet_hoists (own _ h))

end Solidity.ElabAgree.StmtDecreases
