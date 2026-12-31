import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own

/-! Declarations without an initializer, declarations bound to a push, and
`++`/`--` statements: at most one hoisted place, then a callback-free arm. -/

namespace Solidity.ElabAgree.StmtDecreases

open ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

omit [FreshNames] in
theorem keeps_lift {β : Type} (x : Except String β) : Keeps (ElabM.lift x) :=
  fun _ _ _ _ _ _ run => (lift_ok run).2

omit [FreshNames] in
theorem keeps_use {β : Type} {F : ElabM β} {sc st memo v st' memo'}
    (run : F sc st memo = .ok ((v, st'), memo')) (keep : Keeps F) : st' = st :=
  keep _ _ _ _ _ _ run

/-- As `own_stage`, also past composed checks. -/
scoped macro "check_stage" : tactic => `(tactic|
  first
  | own_stage
  | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
     refine have same := keeps_use run ?_; ?_
     focus
       repeat' first
         | exact keeps_lift _
         | exact keeps_pure _
         | exact keeps_throw _
         | refine keeps_bind ?_ fun _ => ?_
       done
     cases same; clear run))

/-- The passes on a statement of two expressions. -/
scoped macro "pair_stages" : tactic => `(tactic|
  (repeat' first
     | refine Below.known rfl ?_
     | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
        obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run
        first
        | (obtain ⟨_, outer, eq⟩ := bind_ok fact
           obtain ⟨_, _, outer⟩ := bind_ok outer
           obtain ⟨_, _, outer⟩ := bind_ok outer; cases outer
           first | cases eq | (obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq))
        | (obtain ⟨_, _, eq⟩ := bind_ok fact
           obtain ⟨_, _, eq⟩ := bind_ok eq; cases eq))
     | check_stage
     | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))))

/-- The production stages up to the hoists of a statement of two expressions;
each rewriting pass is recorded, as `own_preprocess` records one expression's. -/
scoped macro "pair_preprocess" : tactic => `(tactic|
  (refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
   unfold elabStmtPWith
   pair_stages))

theorem bytes_decl {Γ : ECtx} {T : RawTy} {x : String} {s' : RawStmt}
    (h : bytesStmt C Γ (.decl T x none) = .ok s') : s' = .decl T x none := by
  cases T <;> (cases h; rfl)

/-- A declaration without an initializer: nothing to hoist, no callback. -/
scoped macro "bare_statement" : tactic => `(tactic|
  (refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
   unfold elabStmtPWith
   repeat' first
     | refine Below.known rfl ?_
     | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
        obtain ⟨fact, same⟩ := lift_ok run
        cases same; clear run
        first | cases bytes_decl fact | cases fact
        try clear fact)
     | check_stage
     | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
   all_goals first
     | exact Below.const _ _ _ _
     | (refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
          fun _ _ _ _ => .const _ _ _ _
        exact .const _ _ _ _)
     | skip
   all_goals
     refine .bind (.transfer (fun K => by
       rw [StmtConditional.statementPrepare_eq]; unfold hoistStmtWith; rfl) (.const (pure ([], _)) _ _ _))
       fun _ _ _ run => ?_
     cases run
     repeat check_stage
     refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
       fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => .const _ _ _ _
     exact .const _ _ _ _))

/-- `T x;`: no callback. -/
theorem decl_below (T : RawTy) (x : String) (sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (.decl T x none))) sc st memo := by
  bare_statement

/-- `T storage x;`: no callback. -/
theorem declStorage_below (T : RawTy) (x : String) (sc st memo) :
    Below C k B (fun K => knotF C K (.stmt (.declStorage T x none))) sc st memo := by
  bare_statement

/-- `incDec_below` for any hoist of the expression. -/
theorem incDec_hoists (op : IncDec) (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.incDec op e) (.incDec op e') → Hoists k B sc e') :
    Below C k B (fun K => knotF C K (.stmt (.incDec op e))) sc st memo := by
  own_preprocess
  all_goals
    own_hoists (.incDec op) by own
    exact .const _ _ _ _

/-- `e++;` and `e--;`: the place's requests only. -/
theorem incDec_below (op : IncDec) (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.incDec op e) (.incDec op e') → quiet e' = true ∧
      ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.incDec op e))) sc st memo :=
  incDec_hoists op e sc st memo (fun _ h => quiet_hoists (own _ h))

/-- `declPush_below` for any hoist of the expression. -/
theorem declPush_hoists (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.declPush T x e) (.declPush T x e') → Hoists k B sc e') :
    Below C k B (fun K => knotF C K (.stmt (.declPush T x e))) sc st memo := by
  own_preprocess
  all_goals
    own_hoists (.declPush T x) by own
    exact .const _ _ _ _

/-- `T x = e.push();` at a value element: the array's requests only. -/
theorem declPush_below (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.declPush T x e) (.declPush T x e') → quiet e' = true ∧
      ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.declPush T x e))) sc st memo :=
  declPush_hoists T x e sc st memo (fun _ h => quiet_hoists (own _ h))

/-- `declStoragePush_below` for any hoist of the expression. -/
theorem declStoragePush_hoists (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.declStoragePush T x e) (.declStoragePush T x e') → Hoists k B sc e') :
    Below C k B (fun K => knotF C K (.stmt (.declStoragePush T x e))) sc st memo := by
  refine .transfer (fun K => elabStmtPClosedWith_fallback C _ _ _ (by simp) rfl _ _) ?_
  unfold elabStmtPWith
  repeat' first
    | check_stage
    | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
  all_goals
    own_hoists (.declStoragePush T x) by own
    exact .const _ _ _ _

/-- `T storage x = e.push();`: the array's requests only. -/
theorem declStoragePush_below (T : RawTy) (x : String) (e : RawExpr) (sc st memo)
    (own : ∀ e', Prepared C sc st.1 (.declStoragePush T x e) (.declStoragePush T x e') → quiet e' = true ∧
      ∀ r ∈ requests C e', ∀ st memo, B ⟨.hoist r, sc, st, memo⟩) :
    Below C k B (fun K => knotF C K (.stmt (.declStoragePush T x e))) sc st memo :=
  declStoragePush_hoists T x e sc st memo (fun _ h => quiet_hoists (own _ h))

end Solidity.ElabAgree.StmtDecreases
