import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Assign

/-! `f(as);` as a statement, through a name or a function value. A prepared argument list is
bounded in its elements and its length, not position by position. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open HoistCallTailDecreases (Requests)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- A builtin called as a statement: only evaluated. -/
def evaluated (C : Contract) (f : String) : Bool :=
  (byteBuiltin f || f == "erc7201" || f.startsWith "#slice") && (lookupBy f C.funs).isNone

/-- External function values in a call's arguments, and in the value called. -/
def fnCall (C : Contract) (Γ : ECtx) (f : String) (as : List RawExpr) : Except String (List RawExpr) :=
  if f == callValueName then do
    match ← fnPure C Γ (.call f as) with
    | .call _ as' => pure as'
    | _ => pure as
  else as.mapM (fnPure C Γ)

/-- The arguments left of `f(as);` after the pure preprocessing. -/
def ArgsPrepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (f : String) (as as' : List RawExpr) : Prop :=
  ∃ as₁ as₂ as₃, as.mapM (RawExpr.orderNamed sc.funs) = .ok as₁ ∧ fnCall C Γ f as₁ = .ok as₂ ∧
    as₂.mapM (bytesPure C Γ) = .ok as₃ ∧ as₃.mapM (narrowPure C sc.unchecked Γ) = .ok as'

omit [FreshNames] in
/-- A pass that leaves the callee's name works on the arguments. -/
theorem named_pass {g : RawExpr → Except String RawExpr} {f : String} {as : List RawExpr} {s : RawStmt}
    (name : g (.name f) = .ok (.name f)) (h : (RawStmt.call (.name f) as).mapExprsM g = .ok s) :
    ∃ as', s = .call (.name f) as' ∧ as.mapM g = .ok as' := by
  obtain ⟨_, same, h⟩ := bind_ok h
  obtain ⟨_, args, h⟩ := bind_ok h
  cases name.symm.trans same; cases h
  exact ⟨_, rfl, args⟩

omit [FreshNames] in
theorem order_name {funs : List (Name × FunDecl)} {f : String} :
    RawExpr.orderNamed funs (.name f) = .ok (.name f) := by
  obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.name f).fuel = n + 1 :=
    ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
  unfold RawExpr.orderNamed RawExpr.mapM
  rw [fuel, RawExpr.mapMFuel_succ]
  rfl

theorem named_bytes {Γ : ECtx} {f : String} {as : List RawExpr} {s : RawStmt}
    (h : bytesStmt C Γ (.call (.name f) as) = .ok s) :
    ∃ as', s = .call (.name f) as' ∧ as.mapM (bytesPure C Γ) = .ok as' := by
  obtain ⟨_, step, h⟩ := bind_ok h
  obtain ⟨_, rfl, args⟩ := named_pass ((bytesPure_other C Γ).2.1 f) step
  cases h
  exact ⟨_, rfl, args⟩

/-- A call of `constructor` deploys. -/
theorem ctor_arm (rc : ElabRec C) (as : List RawExpr) :
    elabStmt1With C rc (.call (.name "constructor") as) = rc.elabCtor as := rfl

/-- Any other name is called for no result. -/
theorem name_arm (rc : ElabRec C) (f : String) (as : List RawExpr) (h : f ≠ "constructor") :
    elabStmt1With C rc (.call (.name f) as) = rc.elabCall f as none := by
  -- the matcher is a test of the name; its splitter would try every statement
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, arm, value) := (← goal.getType).eq? | Lean.throwError "an equation is expected"
    let step (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
      Lean.Meta.whnfCore ((← Lean.Meta.delta? e).getD e).headBeta
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq (← Lean.Meta.mkEq (← step (← step arm)) value)]
  exact dif_neg h

/-- The final arm of `f(as);`: the callee's result, or the constructor's. -/
theorem named_final (f : String) (as : List RawExpr) (sc st memo)
    (called : f ≠ "constructor" → ∀ st memo, B ⟨.callRet f as none 256 false false false false, sc, st, memo⟩)
    (ctor : f = "constructor" → sc.top = true → ∀ st memo, B ⟨.callRet f as none 256 true true false false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.call (.name f) as)) sc st memo := by
  by_cases named : f = "constructor"
  · subst named
    refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq, ctor_arm]) ?_
    refine .bind (.const _ _ _ _) fun sc' _ _ here => ?_
    cases here
    refine .ite (fun top => .known rfl ?_) fun _ => .refused _ _ _ _ _
    exact .bind (.call (.callRet _ _ none 256 true true false false) sc _ _ (ctor rfl top _ _)) fun _ _ _ _ => .const _ _ _ _
  · refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq, name_arm _ _ _ named]) ?_
    exact elabCall_below _ _ _ _ _ _ _ _ (called named _ _)

/-- An evaluation left with nothing to evaluate. -/
theorem empty_final (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.eval [])) sc st memo :=
  .transfer (fun K => by rw [StmtConditional.statementFinal_eq]; rfl) (.const (pure []) _ _ _)

section Potential
variable {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

omit [FreshNames] in
/-- `addmod(a, b, c)` requests what its operands do. -/
theorem modular_requests {op a b c i} (m : Requests C R (.modular op a b c) i) : ∃ e ∈ [a, b, c], Requests C R e i := by
  cases m with
  | operand here m => exact ⟨_, here, m⟩
  | generated m => cases m

/-- Hoisting `f(as);`: a builtin's value is evaluated and dropped, any other call's
arguments are prepared. -/
theorem named_prepare (out : Within C R p) {s : RawStmt} (f : String) (as : List RawExpr) {sc}
    (low : ∀ i, Reaches C R (.call f as) i → p i sc < p (.stmt s) sc)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C)) (st memo)
    (dropped : ∀ P st memo, Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) (fun K => G K (P, .eval [])) sc st memo)
    (tail : ∀ P as' st memo, HoistCallTailDecreases.Prepared R as as' → as'.length ≤ as.length →
      Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc) (fun K => G K (P, .call (.name f) as')) sc st memo) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistStmt (.call (.name f) as) >>= G K) sc st memo := by
  have args (st memo) : Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => (callBodyRec C K).hoistCallArgs f as >>= fun u => G K (u.1, .call (.name f) u.2)) sc st memo :=
    .bind (args_low out f as (fun i m => low i (.inr ⟨f, as, rfl, m⟩)) _ _) fun _ _ _ run => tail _ _ _ _
      (HoistCallTailDecreases.prepared_of_outputs (outputs_of out) _ f as _ _ _ _ _ _ run)
      (prepared_count _ _ f as _ _ _ _ _ _ run)
  simp only [StmtConditional.statementPrepare_eq]
  unfold hoistStmtWith
  dsimp only
  simp only [bind_assoc]
  refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
  refine choose_bind (fun _ => ?_) fun _ => ?_
  · simp only [pure_bind]
    refine choose_bind (fun _ => ?_) fun _ => ?_
    · simp only [bind_assoc, pure_bind]
      exact .bind (low_hoists out (fun i m => low i (.inl m)) _ _) fun _ _ _ _ =>
        .bind (.const _ _ _ _) fun _ _ _ _ => dropped _ _ _
    · cases found : ModOp.ofName? f <;> dsimp only
      · simp only [bind_assoc, pure_bind]
        exact args _ _
      · split
        · simp only [bind_assoc, pure_bind]
          exact .bind (low_hoists out (fun i m => low i (.inr ⟨f, _, rfl, .inl (modular_requests m)⟩)) _ _) fun _ _ _ _ =>
            .bind (.const _ _ _ _) fun _ _ _ _ => dropped _ _ _
        · exact .refused _ _ _ _ _
  · simp only [bind_assoc, pure_bind]
    exact args _ _

/-- What `f(as);` requests, at its prepared arguments. The call's own hoist is among `args`
for a builtin's name declared in the contract but not in the scope. -/
structure CallStmtBelow (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (f : String)
    (as : List RawExpr) (P : Call → Prop) : Prop where
  args : ∀ i, Reaches C R (.call f as) i → P i
  result : f ≠ "constructor" → ∀ as', HoistCallTailDecreases.Prepared R as as' → as'.length ≤ as.length →
    P (.callRet f as' none 256 false false false false)
  ctor : f = "constructor" → sc.top = true → ∀ as', HoistCallTailDecreases.Prepared R as as' → as'.length ≤ as.length →
    P (.callRet f as' none 256 true true false false)

omit [FreshNames] in
/-- Where deployment is allowed, a constructor's result has the statement's scope rank. -/
theorem under_ctor {s : RawStmt} {sc : ElabScope} {f as res w new self st memo} (top : sc.top = true)
    (h : p (.callRet f as res w true true new self) sc < p (.stmt s) sc) :
    Under C p s sc ⟨.callRet f as res w true true new self, sc, st, memo⟩ := by
  have level : sc.callRank C true = sc.callRank C := by simp [ElabScope.callRank, top]
  change Prod.Lex _ _ (sc.callRank C true, _) _
  rw [level]
  exact Prod.Lex.right _ h

/-- The passes after the arguments' function values, the preparation and the final arm. -/
local macro "call_tail " out:ident own:ident f:ident pass₁:ident fn:ident : tactic => `(tactic|
  (repeat refine Below.known rfl ?_
   refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
   obtain ⟨third, same⟩ := lift_ok run; cases same; clear run
   obtain ⟨as₃, eq, pass₃⟩ := named_bytes third; cases eq
   refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
   cases here
   refine (fun tail => .ite (fun _ => tail) fun _ => .known rfl tail) ?_
   repeat' first
     | refine Below.known rfl ?_
     | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
   refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
   cases keeps_loop _ (fun _ _ => by
     dsimp only
     split
     · exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
     · exact keeps_bind (keeps_pure _) fun _ => keeps_pure _) _ _ _ _ _ _ _ _ run
   clear run
   repeat refine Below.known rfl ?_
   refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
   obtain ⟨fourth, same⟩ := lift_ok run; cases same; clear run
   obtain ⟨as₄, eq, pass₄⟩ := named_pass ((narrowPure_other C _ _).2.1 _) fourth; cases eq
   have own := $own as₄ ⟨_, _, _, $pass₁, $fn, pass₃, pass₄⟩
   refine named_prepare $out $f as₄ own.args _ _ _ (fun _ _ _ => ?_) fun _ as' _ _ prep len => ?_
   · refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
     exact .bind (empty_final _ _ _) fun _ _ _ _ => .const _ _ _ _
   · refine .bind (.const _ _ _ _) fun _ _ _ _ => .bind (.const _ _ _ _) fun _ _ _ _ => ?_
     refine .bind (named_final $f as' _ _ _ (fun plain _ _ => Prod.Lex.right _ (own.result plain as' prep len))
       fun ctor top _ _ => under_ctor top (own.ctor ctor top as' prep len)) fun _ _ _ _ => .const _ _ _ _))

/-- `f(as);` by name, below any statement `s`. -/
theorem named_below (out : Within C R p) (s : RawStmt) (f : String) (as : List RawExpr) (sc st memo)
    (called : evaluated C f = false) (name : (f == callValueName) = false)
    (own : ∀ as', ArgsPrepared C sc st.1 f as as' → CallStmtBelow C R sc f as' fun i => p i sc < p (.stmt s) sc) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.call (.name f) as)) sc st memo := by
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s₁ _ _ run => ?_
  obtain ⟨first, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨as₁, eq, pass₁⟩ := named_pass order_name first; cases eq
  repeat refine Below.known rfl ?_
  dsimp -zeta -zetaHave -iota only
  split
  · cases ‹RawStmt.call (.name _) _ = RawStmt.call (.field _ _) _›
  case h_3 => exact (‹∀ (g : String) (l : List RawExpr), RawStmt.call (.name f) as₁ = .call (.name g) l → False› _ _ rfl).elim
  cases ‹RawStmt.call (.name _) _ = RawStmt.call (.name _) _›
  unfold evaluated at called
  rw [if_neg (by rw [called]; exact Bool.false_ne_true)]
  refine .ite (fun test => absurd test (by rw [name]; exact Bool.false_ne_true)) fun _ => ?_
  refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
  cases here
  refine .bind (.const _ _ _ _) fun _ _ _ run => ?_
  obtain ⟨second, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨as₂, eq, pass₂⟩ := named_pass ((fnPure_other C _).2.1 _) second; cases eq
  have fn : fnCall C st.1 f as₁ = .ok as₂ := (if_neg (by rw [name]; exact Bool.false_ne_true)).trans pass₂
  call_tail out own f pass₁ fn

/-- The same for a function value, called through `callValueName`. -/
theorem value_below (out : Within C R p) (s : RawStmt) (f : String) (as : List RawExpr) (sc st memo)
    (called : evaluated C f = false) (value : (f == callValueName) = true)
    (own : ∀ as', ArgsPrepared C sc st.1 f as as' → CallStmtBelow C R sc f as' fun i => p i sc < p (.stmt s) sc) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.call (.name f) as)) sc st memo := by
  unfold elabStmtPWith
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s₁ _ _ run => ?_
  obtain ⟨first, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨as₁, eq, pass₁⟩ := named_pass order_name first; cases eq
  repeat refine Below.known rfl ?_
  dsimp -zeta -zetaHave -iota only
  split
  · cases ‹RawStmt.call (.name _) _ = RawStmt.call (.field _ _) _›
  case h_3 => exact (‹∀ (g : String) (l : List RawExpr), RawStmt.call (.name f) as₁ = .call (.name g) l → False› _ _ rfl).elim
  cases ‹RawStmt.call (.name _) _ = RawStmt.call (.name _) _›
  unfold evaluated at called
  rw [if_neg (by rw [called]; exact Bool.false_ne_true)]
  refine .ite (fun _ => ?_) fun test => absurd value test
  refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
  cases here
  refine .bind (.const _ _ _ _) fun v _ _ run => ?_
  obtain ⟨second, same⟩ := lift_ok run; cases same; clear run
  split
  · rename_i _ as₂
    have fn : fnCall C st.1 f as₁ = .ok as₂ := by unfold fnCall; rw [if_pos value, second]; rfl
    call_tail out own f pass₁ fn
  · rename_i other
    have fn : fnCall C st.1 f as₁ = .ok as₁ := by
      unfold fnCall; rw [if_pos value, second]
      cases v <;> first | rfl | exact (other _ _ rfl).elim
    call_tail out own f pass₁ fn

/-- A value called through `callValueName`: no name, no receiver's own member and no
builtin's. -/
def functionValue : RawExpr → Bool
  | .name _ => false
  | .field (.name n) m => !(["push", "pop", "transfer"].contains m) && !builtinMember n m
  | .field _ m => !(["push", "pop", "transfer"].contains m)
  | _ => true

omit [FreshNames] in
/-- Two stages known by computation. -/
theorem known_step {α α' β : Type} {A : ElabM α} {B : ElabM α'} {F : α → ElabM β} {G : α' → ElabM β} {sc st memo a b st₁ st₂ m₁ m₂}
    (left : A sc st memo = .ok ((a, st₁), m₁)) (right : B sc st memo = .ok ((b, st₂), m₂))
    (h : F a sc st₁ m₁ = G b sc st₂ m₂) : (A >>= F) sc st memo = (B >>= G) sc st memo := by
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, left, right]
  exact h

omit [FreshNames] in
/-- Two pure stages that fail alike, and agree after their outcomes. -/
theorem lift_step {α β : Type} {A B : Except String α} {F G : α → ElabM β} {sc st memo}
    (bad : ∀ e, A = .error e → B = .error e) (good : ∀ a, A = .ok a → ∃ b, B = .ok b ∧ F a sc st memo = G b sc st memo) :
    (ElabM.lift A >>= F) sc st memo = (ElabM.lift B >>= G) sc st memo := by
  cases A with
  | error e => rw [bad e rfl]; rfl
  | ok a => obtain ⟨b, rfl, eq⟩ := good a rfl; exact eq

omit [FreshNames] in
/-- The name function values are called through is no builtin's. -/
theorem value_called : evaluated C callValueName = false := by
  unfold evaluated
  have a : byteBuiltin callValueName = false := by
    simp [byteBuiltin, encodeBuiltin, isHashName, HashKind.ofName?, callValueName]
  have b : callValueName.startsWith "#slice" = false :=
    (Correctness.Lowering.Total.FunctionTypeParserLaws.Str.startsWith_mk callValueName.data "#slice".data).trans (by decide)
  rw [a, b]
  rfl

/-- Two statements differ in production's two rewritings only: compare those. -/
scoped macro "same_rewriting" : tactic => `(tactic|
  (run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, l, r) := (← Lean.instantiateMVars (← goal.getType)).eq? | Lean.throwError "an equation is expected"
    -- the two rewritings of the statement, and the rest of production
    let parts (e : Lean.Expr) : Lean.MetaM (Lean.Expr × Lean.Expr) := do
      let e := e.headBeta
      let .letE _ _ v body _ := e.getAppFn | Lean.throwError "a rewriting is expected"
      let .letE x T w rest _ := body.instantiate1 v | Lean.throwError "a rewriting is expected"
      return (w, .lam x T (Lean.mkAppN rest e.getAppArgs) .default)
    let (a, rest) ← parts l
    let (b, _) ← parts r
    let same ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq a b)
    goal.assign (← Lean.Meta.mkExpectedTypeHint (← Lean.Meta.mkCongrArg rest same) (← goal.getType))
    Lean.Elab.Tactic.replaceMainGoal [same.mvarId!]))

/-- Calling a value runs as calling it through `callValueName`. -/
theorem value_same (rc : ElabRec C) (sc : ElabScope) (w : RawExpr) (as : List RawExpr)
    (value : ∀ w', w.orderNamed sc.funs = .ok w' → functionValue w' = true) :
    Agree sc (elabStmtPWith C rc (.call w as)) (elabStmtPWith C rc (.call (.name callValueName) (w :: as))) := by
  intro st memo
  have one : (RawStmt.call w as).mapExprsM (RawExpr.orderNamed sc.funs) = (do
      let w ← w.orderNamed sc.funs; let as ← as.mapM (RawExpr.orderNamed sc.funs); pure (.call w as)) := rfl
  have two : (RawStmt.call (.name callValueName) (w :: as)).mapExprsM (RawExpr.orderNamed sc.funs) = (do
      let w ← w.orderNamed sc.funs; let as ← as.mapM (RawExpr.orderNamed sc.funs)
      pure (.call (.name callValueName) (w :: as))) := by
    simp only [RawStmt.mapExprsM, order_name, List.mapM_cons, bind_assoc, pure_bind]; rfl
  unfold elabStmtPWith
  repeat refine known_step rfl rfl ?_
  refine lift_step (fun e h => ?_) fun s₁ h => ?_
  · rw [one] at h; rw [two]
    generalize w.orderNamed sc.funs = first at h ⊢
    generalize as.mapM (RawExpr.orderNamed sc.funs) = rest at h ⊢
    cases first <;> cases rest <;> cases h <;> rfl
  · rw [one] at h
    obtain ⟨w₁, hw, h⟩ := bind_ok h
    obtain ⟨as₁, has, h⟩ := bind_ok h
    cases h
    refine ⟨.call (.name callValueName) (w₁ :: as₁), by rw [two, hw, has]; rfl, ?_⟩
    have value := value w₁ hw
    repeat refine known_step rfl rfl ?_
    same_rewriting
    have plain := value_called (C := C)
    unfold evaluated at plain
    clear hw has one two
    cases w₁ with
    | name => cases value
    | field e m =>
      cases e with
      | name n =>
        simp only [functionValue, Bool.and_eq_true, Bool.not_eq_true'] at value
        simp only [plain, value.1, value.2, Bool.false_eq_true, ↓reduceIte]
      | _ =>
        simp only [functionValue, Bool.not_eq_true'] at value
        simp only [plain, value, Bool.false_eq_true, ↓reduceIte]
    | _ => simp only [plain, Bool.false_eq_true, ↓reduceIte]

/-- **`f(as);`** by name, a constructor's deployment included; a builtin only evaluated is
excluded. The callee's result is requested at the prepared arguments. The name may be
`callValueName` itself. -/
theorem anyNamedCall (out : Within C R p) (f : String) (as : List RawExpr) (sc st memo)
    (called : evaluated C f = false)
    (low : ∀ Γ as', ArgsPrepared C sc Γ f as as' →
      CallStmtBelow C R sc f as' fun i => p i sc < p (.stmt (.call (.name f) as)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.call (.name f) as) sc st memo := by
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.call (.name f) as) sc)
    (fun K => knotF C K (.stmt (.call (.name f) as))) sc st memo
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  cases name : f == callValueName
  · exact named_below out _ f as sc st memo called name fun as' prep => low _ as' prep
  · exact value_below out _ f as sc st memo called name fun as' prep => low _ as' prep

/-- **`e(as);`** where `e` is a `functionValue`: no name, no `push`, `pop` or `transfer` of a
receiver, and no builtin member such as `abi.encode`. Its external members are read first. It is called through `callValueName`, with `e` the first argument. -/
theorem anyValueCall (out : Within C R p) (e : RawExpr) (as : List RawExpr) (sc st memo)
    (value : ∀ e', e.orderNamed sc.funs = .ok e' → functionValue e' = true)
    (low : ∀ Γ as', ArgsPrepared C sc Γ callValueName (e :: as) as' →
      CallStmtBelow C R sc callValueName as' fun i => p i sc < p (.stmt (.call e as)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.call e as) sc st memo := by
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p (.call e as) sc)
    (fun K => knotF C K (.stmt (.call e as))) sc st memo
  refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
  exact .transfer (fun K => value_same _ sc e as value _ _)
    (value_below out _ callValueName (e :: as) sc st memo value_called (beq_self_eq_true _) fun as' prep => low _ as' prep)
end Potential

end Solidity.ElabAgree.StmtDecreases
