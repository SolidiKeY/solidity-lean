import Solidity.Syntax.Elab.UncheckedNegationProducerV2
import Solidity.Syntax.Elab.UncheckedNegationComputationV2

/-!
# PN3 additive public entry

The rank-independent functional above frozen `Stmt`, with explicit recursive
callbacks, and the public names over a supplied recursive triple (`statement`,
`record`, `scope`) with premise-free unchecked-negation receipts. This is not
yet a recursive public entry: no fixed-point triple is constructed here, and
the module is not a certificate for `elabKernelTotal`.
-/
namespace Solidity.UncheckedPublicEntryV2

variable [FreshNames]

/-- The three recursive inputs, without an admission condition or measure cut. -/
structure Callbacks (C : Contract) where
  hoistCall : RawExpr → ElabM (SProg C × RawExpr)
  statement : RawStmt → ElabM (SProg C)
  callRet : String → List RawExpr → Option (Var × PrimTy) → Nat →
    Bool → Bool → Bool → Bool →
    ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy))

/-- Every helper is assembled around the same recursive inputs. -/
def callbacks (C : Contract) (k : Callbacks C) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C
      (hoistWithCallbacks C k.hoistCall k.statement k.callRet) k.statement k.callRet)
    (panicProducerWithCallbacks C k.statement k.callRet)

/-- Guarded producer installed with the closed direct self callback. -/
def statementWith (C : Contract) (k : Callbacks C) : RawStmt → ElabM (SProg C) :=
  UncheckedNegationProducerV2.statementRaw C
    { callbacks C k with elabStmtP := elabStmtPClosedWith C (callbacks C k) }

/-- The raw producer ignores every recursive callback, including on errors. -/
theorem producer_callback_independent (C : Contract) (rc other : ElabRec C)
    (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.produceRaw C rc n d a =
      UncheckedNegationProducerV2.produceRaw C other n d a := by
  have plain (r : String) : elabStmt1With C rc (.assign (.name d) (.name r)) =
      elabStmt1With C other (.assign (.name d) (.name r)) := by unfold elabStmt1With; rfl
  have failed {α β : Type} (e : String) (f : α → ElabM β) :
      (throw e >>= f) = (throw e : ElabM β) := rfl
  unfold UncheckedNegationProducerV2.produceRaw
  apply congrArg (UncheckedNegationProducerV2.reserved C d a)
  apply congrArg (fun f => UncheckedNegationProducerV2.uintCaptureRaw C a >>= f)
  funext first; rcases first with ⟨P,u⟩
  dsimp only
  unfold castCapture
  split
  · rename_i p width hcast
    simp only [bind_assoc]
    apply congrArg (fun f => ctx >>= f)
    funext Γ
    split
    · simp only [bind_assoc, pure_bind, UncheckedNegationProducerV2.assignCapturedRaw,
        UncheckedNegationProducerV2.assignRaw, UncheckedNegationComputationV2.assignCapturedRaw,
        UncheckedNegationComputationV2.assignRaw, plain]
    · rename_i q sourceWidth htype hlit
      by_cases same : (q == p && decide (sourceWidth ≤ width)) = true
      all_goals by_cases signed : (p == PrimTy.int) = true
      all_goals simp only [*, Bool.false_eq_true, ite_true, ite_false, bind_assoc, pure_bind, UncheckedNegationProducerV2.assignCapturedRaw,
        UncheckedNegationProducerV2.assignRaw, UncheckedNegationComputationV2.assignCapturedRaw,
        UncheckedNegationComputationV2.assignRaw]
    · by_cases wide : 256 ≤ width
      all_goals by_cases signed : (p == PrimTy.int) = true
      all_goals simp only [*, Bool.false_eq_true, ite_true, ite_false, bind_assoc, pure_bind, UncheckedNegationProducerV2.assignCapturedRaw,
        UncheckedNegationProducerV2.assignRaw, UncheckedNegationComputationV2.assignCapturedRaw,
        UncheckedNegationComputationV2.assignRaw]
  · simp only [failed]

/-- The guarded hook leaves direct statement-self recursion untouched. This
commutation is a proof about the internal hook, not an unguarded installation. -/
private theorem hook_self_update (C : Contract) (rc : ElabRec C)
    (f : RawStmt → ElabM (SProg C)) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.withRawHook C {rc with elabStmtP := f} n d a =
      {UncheckedNegationProducerV2.withRawHook C rc n d a with elabStmtP := f} := by
  unfold UncheckedNegationProducerV2.withRawHook
  first
  | rw [producer_callback_independent C {rc with elabStmtP := f} rc n d a]
  | unfold UncheckedNegationComputationV2.withRawHook
    have independent : UncheckedNegationComputationV2.produceRaw C
        {rc with elabStmtP := f} n d a =
        UncheckedNegationComputationV2.produceRaw C rc n d a := by
      change UncheckedNegationProducerV2.produceRaw C {rc with elabStmtP := f} n d a =
        UncheckedNegationProducerV2.produceRaw C rc n d a
      exact producer_callback_independent C {rc with elabStmtP := f} rc n d a
    rw [independent]

/-- The guarded endpoint observes precisely the same three direct slice
continuations as the frozen statement body. -/
private theorem raw_self_congr (C : Contract) (rc : ElabRec C)
    (f g : RawStmt → ElabM (SProg C))
    (ha : ∀ T x e, f (.declMemory (.array T) x (some e)) = g (.declMemory (.array T) x (some e)))
    (ht : ∀ ts args, f (.tupleAssign ts (.call "abi.decode" args)) = g (.tupleAssign ts (.call "abi.decode" args)))
    (hd : ∀ ts args, f (.tupleDecl ts (.call "abi.decode" args)) = g (.tupleDecl ts (.call "abi.decode" args))) :
    UncheckedNegationProducerV2.statementRaw C {rc with elabStmtP := f} =
      UncheckedNegationProducerV2.statementRaw C {rc with elabStmtP := g} := by
  have body (r : ElabRec C) := elabStmtPWith_self_congr C r f g ha ht hd
  funext s sc st memo
  rcases st with ⟨Γ,n⟩
  simp only [UncheckedNegationProducerV2.statementRaw_dispatch, hook_self_update, body]

/-- The installed guarded functional has its own closed direct self callback;
this equation does not assume any equality of the supplied recursive inputs. -/
theorem statementWith_closed_self (C : Contract) (k : Callbacks C) :
    statementWith C k = UncheckedNegationProducerV2.statementRaw C
      {callbacks C k with elabStmtP := statementWith C k} := by
  change UncheckedNegationProducerV2.statementRaw C
    {callbacks C k with elabStmtP := elabStmtPClosedWith C (callbacks C k)} = _
  apply raw_self_congr
  all_goals intros
  all_goals funext sc st memo
  all_goals rcases st with ⟨Γ,n⟩
  all_goals rw [statementWith, UncheckedNegationProducerV2.statementRaw_dispatch]
  all_goals rw [← elabStmtPClosedWith_eq]

/-- One complete application of the three-entry functional. Closing its
recursive inputs remains a separate obligation. -/
def step (C : Contract) (k : Callbacks C) : Callbacks C where
  hoistCall := hoistWith C (callbacks C k)
  statement := statementWith C k
  callRet := fun f args res w t c rn sf =>
    elabCallRetWith C (callbacks C k) f args res w t c rn sf

/-- Complete dispatch: every unmatched whole action is the frozen two-step
closure, with all state and errors retained. The selected arm is exactly the
guarded producer's hook; this equation does not install an unguarded hook. -/
theorem statementWith_dispatch (C : Contract) (k : Callbacks C) (origin : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    let rc := callbacks C k
    let closed := {rc with elabStmtP := elabStmtPClosedWith C rc}
    statementWith C k origin sc (Γ,n) memo =
      (match origin with
      | .assign (.name d) (.unop .neg (.name a)) =>
        match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
        | some (.val .int w _), some (.val .int _ _) =>
          if sc.unchecked then elabStmtPWith C
            (UncheckedNegationProducerV2.withRawHook C closed w d a) origin
          else elabStmtPClosedWith C rc origin
        | _, _ => elabStmtPClosedWith C rc origin
      | _ => elabStmtPClosedWith C rc origin) sc (Γ,n) memo := by
  dsimp only
  rw [statementWith, UncheckedNegationProducerV2.statementRaw_dispatch]
  rw [← elabStmtPClosedWith_eq C (callbacks C k)]
  rfl

/-- Checked mode preserves every whole closed statement action, including
all failures and the complete returned state, for arbitrary source syntax. -/
theorem statementWith_checked (C : Contract) (k : Callbacks C) (s : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo)
    (checked : sc.unchecked = false) :
    statementWith C k s sc (Γ,n) memo =
      elabStmtPClosedWith C (callbacks C k) s sc (Γ,n) memo := by
  rw [statementWith, UncheckedNegationProducerV2.statementRaw_dispatch]
  simp only [checked, Bool.false_eq_true, if_false, ← elabStmtPClosedWith_eq]
  split
  · rename_i origin d a
    cases ha : Semantics.lookupBy a Γ with
    | none => rfl
    | some ty =>
      cases ty <;> try rfl
      rename_i p width shape
      cases p <;> try rfl
      cases hd : Semantics.lookupBy d Γ with
      | none => rfl
      | some ty =>
        cases ty <;> try rfl
        rename_i p width shape
        cases p <;> rfl
  · rfl

/-- The unmodified arm's two applications and closed self equation coincide. -/
theorem closure (C : Contract) (k : Callbacks C) :
    elabStmtPWith C { callbacks C k with
      elabStmtP := elabStmtPWith C (callbacks C k) } =
    elabStmtPWith C { callbacks C k with
      elabStmtP := elabStmtPClosedWith C (callbacks C k) } :=
  elabStmtPClosedWith_eq C (callbacks C k)

/-- Caller-written conversions preserve the whole closed action, hence all
reader, context, counter, memo and error behavior. -/
theorem statementWith_cast (C : Contract) (k : Callbacks C)
    (l : RawExpr) (f : String) (args : List RawExpr) :
    statementWith C k (.assign l (.call f args)) =
      elabStmtPClosedWith C (callbacks C k) (.assign l (.call f args)) := by
  rw [statementWith, UncheckedNegationProducerV2.statementRaw_cast]
  exact (congrFun (elabStmtPClosedWith_eq C (callbacks C k)) _).symm

/-- Branch, scope and statement-list callbacks are all the supplied callback. -/
theorem callback_routes (C : Contract) (k : Callbacks C) :
    (callbacks C k).elabStmtP = k.statement ∧
    (callbacks C k).elabStmtsP = elabStmtsPWith C k.statement ∧
    (callbacks C k).elabBranch = elabBranchWith C k.statement ∧
    (callbacks C k).elabScope = elabScopeWith C (elabBranchWith C k.statement) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The panic producer routes call returns, lists, scopes and external
branches through the same supplied callbacks. -/
theorem panic_routes (C : Contract) (k : Callbacks C) :
    let pr := panicProducerWithCallbacks C k.statement k.callRet
    @PanicProducerRec.elabCallRet C pr = k.callRet ∧
    pr.elabStmtsP = elabStmtsPWith C k.statement ∧
    pr.elabScope = elabScopeWith C (elabBranchWith C k.statement) ∧
    pr.extDispatch = extDispatchWith C (elabBranchWith C k.statement) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The actual closed primitive unchecked arm performs preprocessing before
calling the supplied branch. No successful callback result is assumed. -/
theorem unchecked_arm (C : Contract) (k : Callbacks C) (ss : List RawStmt) :
    (callbacks C k).elabStmt1 (.unchecked ss) =
      withReader (fun sc => { sc with unchecked := true }) (do
        let prepared ← ElabM.lift (uncheckStmts ss)
        elabBranchWith C k.statement prepared) := rfl

/-- The guarded closed statement entry actually reaches the unchecked arm;
none of the statement preprocessing prefix is assumed away. -/
theorem statementWith_unchecked (C : Contract) (k : Callbacks C) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    statementWith C k (.unchecked ss) sc (Γ,n) memo =
      (callbacks C k).elabStmt1 (.unchecked ss) sc (Γ,n) memo := by
  rw [statementWith, UncheckedNegationProducerV2.statementRaw_dispatch]
  have hmap {m : Type → Type} [Monad m] (f : RawExpr → m RawExpr) :
      RawStmt.mapExprsM f (.unchecked ss) = pure (.unchecked ss) := rfl
  have hbytes (Γ : ECtx) : bytesStmt C Γ (.unchecked ss) = pure (.unchecked ss) := rfl
  have lift_pure {β : Type} (x : β) : ElabM.lift (pure x) = (pure x : ElabM β) := rfl
  have hh : (callbacks C k).hoistStmt (.unchecked ss) = pure ([], .unchecked ss) := rfl
  simp only [elabStmtPWith, hmap, lift_pure, beq_iff_eq, pure_bind, Option.isNone_iff_eq_none,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_true, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne, ne_eq, Prod.forall, bind_pure, List.append_nil, Int.add_emod_right, Int.dvd_refl,
    Int.emod_emod_of_dvd, List.nil_append, List.cons_append, bind_pure_comp, map_pure,
    List.forIn_nil, ite_self, List.forIn_cons, ↓reduceIte, bind_assoc, RawStmt.exprs,
    List.forIn_map, Bool.false_eq_true, hbytes, hh]
  rfl

/-- Complete execution of the actual unchecked arm, including preprocessing
failure, branch failure, context restoration, counter and memo. -/
theorem unchecked_run (C : Contract) (k : Callbacks C) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (callbacks C k).elabStmt1 (.unchecked ss) sc (Γ,n) memo = (do
      let prepared ← uncheckStmts ss
      let ((out, finalState), finalMemo) ←
        elabStmtsPWith C k.statement prepared
          { sc with unchecked := true, top := false } (Γ,n) memo
      pure ((out, (Γ, finalState.2)), finalMemo)) := by
  rw [unchecked_arm]
  cases h : uncheckStmts ss <;> rfl

/-- Actual scope placement around the supplied callback, retaining the entire
result state; chain failures remain errors rather than an assumed equation. -/
theorem scope_run (C : Contract) (k : Callbacks C) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    (callbacks C k).elabScope Γ.toNCtx ss sc (Γ,n) memo = (do
      let ((out, finalState), finalMemo) ←
        elabStmtsPWith C k.statement ss { sc with top := false } (Γ,n) memo
      let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out
      pure ((program, (Γ, finalState.2)), finalMemo)) := by
  change (elabBranchWith C k.statement ss sc (Γ,n) memo >>= fun ((out, st), m) =>
    ElabM.lift (SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out) sc st m) = _
  change ((do
    let ((out, st), m) ← elabStmtsPWith C k.statement ss { sc with top := false } (Γ,n) memo
    pure ((out, (Γ, st.2)), m)) >>= fun ((out, st), m) =>
      ElabM.lift (SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out) sc st m) = _
  simp only [bind_assoc, pure_bind]
  congr 1
  funext result
  rcases result with ⟨⟨out, st⟩, m⟩
  cases SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out <;> rfl

/-- A real unchecked negation child reaches the guarded producer through one
application of the callback functional. No supplied callback result is assumed;
closing the unrestricted recursive triple remains a separate obligation. -/
theorem unchecked_negation (C : Contract) (k : Callbacks C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    statementWith C (step C k) (.unchecked [.assign (.name d) (.unop .neg (.name a))])
      sc (Γ,counter) memo =
    UncheckedNegationProducerV2.uncheckedScope
      (UncheckedNegationProducerV2.produceRaw C (callbacks C k) n d a)
      sc (Γ,counter) memo := by
  rw [statementWith_unchecked, unchecked_run]
  have prep : uncheckStmts [.assign (.name d) (.unop .neg (.name a))] =
      .ok [.assign (.name d) (.unop .neg (.name a))] := by
    simp only [uncheckStmts, RawStmt.mapExprsM, RawExpr.uncheck,
      RawExpr.mapM, RawExpr.fuel, RawExpr.mapMSlack]
    rw [show 4294967296 + (1 + strFuel d) = (4294967296 + strFuel d) + 1 by omega,
      show 4294967296 + (2 + (1 + strFuel a)) =
        ((4294967296 + strFuel a) + 1) + 1 + 1 by omega]
    simp [RawExpr.mapMFuel, RawExpr.foldConst, RawExpr.constRat?]
    rfl
  rw [prep, UncheckedNegationProducerV2.uncheckedScope_run]
  have child : (step C k).statement (.assign (.name d) (.unop .neg (.name a)))
      {sc with unchecked := true, top := false} (Γ,counter) memo =
      UncheckedNegationProducerV2.produceRaw C (callbacks C k) n d a
        {sc with unchecked := true, top := false} (Γ,counter) memo := by
    dsimp only [step]
    rw [statementWith, UncheckedNegationProducerV2.statementRaw_run C _ Γ d a m n counter
      rd ra _ memo rfl hd ha, producer_callback_independent C _ (callbacks C k)]
  have singleton (s : RawStmt) :
      elabStmtsPWith C (step C k).statement [s] = (step C k).statement s := by
    simp [elabStmtsPWith]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [singleton, child]

/-- Actual scope placement of the unchecked child is the published raw
producer placement with branch context restoration. This is a finite functional
receipt, not an assertion that the unrestricted public knot is closed. -/
theorem unchecked_negation_placed (C : Contract) (k : Callbacks C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    (callbacks C (step C (step C k))).elabScope Γ.toNCtx
      [.unchecked [.assign (.name d) (.unop .neg (.name a))]] sc (Γ,counter) memo = (do
      let ((program, st), mm) ← UncheckedNegationProducerV2.placedRaw C (callbacks C k)
        n d a {sc with unchecked := true, top := false} Γ counter memo
      pure ((program, (Γ,st.2)),mm)) := by
  rw [scope_run]
  have singleton (s : RawStmt) :
      elabStmtsPWith C (step C (step C k)).statement [s] = statementWith C (step C k) s := by
    simp [elabStmtsPWith, step]
  rw [singleton, unchecked_negation C k Γ d a m n counter rd ra _ memo hd ha,
    UncheckedNegationProducerV2.uncheckedScope_run]
  simp only [UncheckedNegationProducerV2.placedRaw, bind_assoc, pure_bind]

/-! ## Public installation

The public names over a supplied recursive triple `k`: two `step`s, so the
first two levels of branch, scope and statement-list callbacks are the guarded
v2 functional; below them the callbacks are `k`'s own. Every equation here
holds for each `k` without a premise. `installed` identifies the names with the
entries of a fixed-point triple (`step C k = k`), at which every level is v2.
No such triple is constructed here: that is the unconditional
modified-callback closure, a separate obligation, as is `elabKernelTotal`. -/

/-- The callbacks of the public record: one `step` over the triple. -/
def entry (C : Contract) (k : Callbacks C) : Callbacks C := step C k

/-- Public v2 statement entry. -/
def statement (C : Contract) (k : Callbacks C) : RawStmt → ElabM (SProg C) :=
  statementWith C (entry C k)

/-- Public v2 helper record; its statement callback is `statement`. -/
def record (C : Contract) (k : Callbacks C) : ElabRec C := callbacks C (step C (entry C k))

/-- Public v2 statement list. -/
def statements (C : Contract) (k : Callbacks C) : List RawStmt → ElabM (SProg C) :=
  (record C k).elabStmtsP

/-- Public v2 scope, placed with the actual `SProg.chain`. -/
def scope (C : Contract) (k : Callbacks C) (Γ : NCtx) (ss : List RawStmt) :
    ElabM (Blk C Γ.ctx) :=
  (record C k).elabScope Γ ss

/-- Over a fixed-point triple the public names are the triple's own entries.
The hypothesis is not discharged in this module. -/
theorem installed (C : Contract) (k : Callbacks C) (closed : step C k = k) :
    entry C k = k ∧ statement C k = k.statement ∧ record C k = callbacks C k := by
  have h : entry C k = k := closed
  refine ⟨h, ?_, ?_⟩
  · rw [statement, h]; exact congrArg Callbacks.statement closed
  · rw [record, h, closed]

/-- The public statement entry is the guarded endpoint over its own closed
direct-self callback. -/
theorem statement_closed_self (C : Contract) (k : Callbacks C) :
    statement C k = UncheckedNegationProducerV2.statementRaw C
      {callbacks C (entry C k) with elabStmtP := statement C k} :=
  statementWith_closed_self C (entry C k)

/-- First-level routes of the public record: its statement, list, branch and
scope callbacks and a panic producer over them use `statement`; its call and
hoist callbacks are one `step` lower, over `statementWith C k`. -/
theorem record_routes (C : Contract) (k : Callbacks C) :
    (record C k).elabStmtP = statement C k ∧
    statements C k = elabStmtsPWith C (statement C k) ∧
    (record C k).elabBranch = elabBranchWith C (statement C k) ∧
    scope C k = elabScopeWith C (elabBranchWith C (statement C k)) ∧
    (let pr := panicProducerWithCallbacks C (statement C k) (step C (entry C k)).callRet;
      pr.elabStmtsP = statements C k ∧ pr.elabScope = scope C k ∧
      pr.extDispatch = extDispatchWith C (elabBranchWith C (statement C k))) ∧
    (entry C k).statement = statementWith C k ∧
    (step C (entry C k)).callRet = (fun f args res w t c rn sf =>
      elabCallRetWith C (callbacks C (entry C k)) f args res w t c rn sf) ∧
    (step C (entry C k)).hoistCall = hoistWith C (callbacks C (entry C k)) :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Complete public dispatch: outside the guarded arm the whole frozen closed
action is kept, with its state, memo and errors. -/
theorem statement_dispatch (C : Contract) (k : Callbacks C) (origin : RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    let rc := callbacks C (entry C k)
    let closed := {rc with elabStmtP := elabStmtPClosedWith C rc}
    statement C k origin sc (Γ,n) memo =
      (match origin with
      | .assign (.name d) (.unop .neg (.name a)) =>
        match Semantics.lookupBy a Γ, Semantics.lookupBy d Γ with
        | some (.val .int w _), some (.val .int _ _) =>
          if sc.unchecked then elabStmtPWith C
            (UncheckedNegationProducerV2.withRawHook C closed w d a) origin
          else elabStmtPClosedWith C rc origin
        | _, _ => elabStmtPClosedWith C rc origin
      | _ => elabStmtPClosedWith C rc origin) sc (Γ,n) memo :=
  statementWith_dispatch C (entry C k) origin sc Γ n memo

/-- Checked mode keeps every whole closed statement action. -/
theorem statement_checked (C : Contract) (k : Callbacks C) (s : RawStmt) (sc : ElabScope) (Γ : ECtx)
    (n : Nat) (memo : CallMemo) (checked : sc.unchecked = false) :
    statement C k s sc (Γ,n) memo =
      elabStmtPClosedWith C (callbacks C (entry C k)) s sc (Γ,n) memo :=
  statementWith_checked C (entry C k) s sc Γ n memo checked

/-- Caller-written conversions keep the whole closed action. -/
theorem statement_cast (C : Contract) (k : Callbacks C) (l : RawExpr) (f : String) (args : List RawExpr) :
    statement C k (.assign l (.call f args)) =
      elabStmtPClosedWith C (callbacks C (entry C k)) (.assign l (.call f args)) :=
  statementWith_cast C (entry C k) l f args

/-- Every explicit `unchecked { … }` at the public entry: preprocessing by
`uncheckStmts` (its error first), the branch over the v2 callback with
`unchecked := true` and `top := false`, the caller's context restored, the
final counter and the memo kept. -/
theorem statement_unchecked (C : Contract) (k : Callbacks C) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    statement C k (.unchecked ss) sc (Γ,n) memo = (do
      let prepared ← uncheckStmts ss
      let ((out, finalState), finalMemo) ←
        elabStmtsPWith C (statementWith C k) prepared
          { sc with unchecked := true, top := false } (Γ,n) memo
      pure ((out, (Γ, finalState.2)), finalMemo)) := by
  rw [statement, statementWith_unchecked, unchecked_run]
  rfl

/-- Every public scope: the list over the public statement entry with
`top := false`, then the actual `SProg.chain`, whose failure stays an error. -/
theorem scope_placed (C : Contract) (k : Callbacks C) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    scope C k Γ.toNCtx ss sc (Γ,n) memo = (do
      let ((out, finalState), finalMemo) ←
        elabStmtsPWith C (statement C k) ss { sc with top := false } (Γ,n) memo
      let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out
      pure ((program, (Γ, finalState.2)), finalMemo)) :=
  scope_run C (step C (entry C k)) ss sc Γ n memo

/-- **Premise-free public receipt.** An explicit unchecked signed negation at the
public statement entry is the published raw producer under the branch scope.
The producer ignores its record, so `rc` is arbitrary: nothing about `k`,
a callback result or the emitted program is assumed. -/
theorem statement_unchecked_negation (C : Contract) (k : Callbacks C) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    statement C k (.unchecked [.assign (.name d) (.unop .neg (.name a))])
      sc (Γ,counter) memo =
    UncheckedNegationProducerV2.uncheckedScope
      (UncheckedNegationProducerV2.produceRaw C rc n d a) sc (Γ,counter) memo := by
  rw [statement, entry, unchecked_negation C k Γ d a m n counter rd ra sc memo hd ha,
    producer_callback_independent C _ rc]

/-- **Premise-free public placement receipt.** The public scope places the unchecked
negation by the actual `SProg.chain` over the published producer's output,
restores the caller's context and keeps the final counter and memo. -/
theorem scope_unchecked_negation (C : Contract) (k : Callbacks C) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    scope C k Γ.toNCtx [.unchecked [.assign (.name d) (.unop .neg (.name a))]]
      sc (Γ,counter) memo = (do
      let ((program, st), mm) ← UncheckedNegationProducerV2.placedRaw C rc
        n d a {sc with unchecked := true, top := false} Γ counter memo
      pure ((program, (Γ,st.2)),mm)) := by
  rw [scope, record, entry,
    unchecked_negation_placed C k Γ d a m n counter rd ra sc memo hd ha]
  simp only [UncheckedNegationProducerV2.placedRaw,
    producer_callback_independent C (callbacks C k) rc]

namespace ComputationTransfer

/-- The exact spelling lookup retains metadata and its dependent physical index. -/
theorem rawFind_eq (Γ : ECtx) (x : String) : UncheckedNegationProducerV2.rawFind Γ x = UncheckedNegationComputationV2.rawFind Γ x := by
  induction Γ with
  | nil => rfl
  | cons row Γ ih =>
    rcases row with ⟨y,t⟩
    simp only [UncheckedNegationProducerV2.rawFind, UncheckedNegationComputationV2.rawFind, ih]

/-- The lower capture preserves allocation, checking and exact failures. -/
theorem uintCaptureRaw_eq (C : Contract) (a : String) :
    UncheckedNegationProducerV2.uintCaptureRaw C a = UncheckedNegationComputationV2.uintCaptureRaw C a := by
  simp only [UncheckedNegationProducerV2.uintCaptureRaw, UncheckedNegationComputationV2.uintCaptureRaw, rawFind_eq] <;> rfl

/-- The lower raw writeback preserves width checks and their ordering. -/
theorem assignRaw_eq (C : Contract) (rc : ElabRec C) (d r : String) :
    UncheckedNegationProducerV2.assignRaw C rc d r = UncheckedNegationComputationV2.assignRaw C rc d r := by
  simp only [UncheckedNegationProducerV2.assignRaw, UncheckedNegationComputationV2.assignRaw, rawFind_eq] <;> rfl

/-- Every capture result retains the same assignment or primitive fallback. -/
theorem assignCapturedRaw_eq (C : Contract) (rc : ElabRec C) (d : String) (r : RawExpr) :
    UncheckedNegationProducerV2.assignCapturedRaw C rc d r = UncheckedNegationComputationV2.assignCapturedRaw C rc d r := by
  cases r <;> simp only [UncheckedNegationProducerV2.assignCapturedRaw, UncheckedNegationComputationV2.assignCapturedRaw, assignRaw_eq]

/-- The lower producer preserves every reader, state and error of the reviewed action. -/
theorem produceRaw_eq (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.produceRaw C rc n d a = UncheckedNegationComputationV2.produceRaw C rc n d a := by
  simp only [UncheckedNegationProducerV2.produceRaw, UncheckedNegationComputationV2.produceRaw, uintCaptureRaw_eq, assignCapturedRaw_eq] <;> rfl

/-- Internal record equality; guarded statementRaw remains the installation boundary. -/
theorem withRawHook_eq (C : Contract) (rc : ElabRec C) (n : Nat) (d a : String) :
    UncheckedNegationProducerV2.withRawHook C rc n d a = UncheckedNegationComputationV2.withRawHook C rc n d a := by
  simp only [UncheckedNegationProducerV2.withRawHook, UncheckedNegationComputationV2.withRawHook, produceRaw_eq] <;> rfl

/-- Guarded endpoint equality on every source input, including unmatched whole actions. -/
theorem statementRaw_eq (C : Contract) (rc : ElabRec C) (s : RawStmt) :
    UncheckedNegationProducerV2.statementRaw C rc s = UncheckedNegationComputationV2.statementRaw C rc s := by
  simp only [UncheckedNegationProducerV2.statementRaw, UncheckedNegationComputationV2.statementRaw, withRawHook_eq] <;> rfl

/-- The existing functional uses the exact lower guarded endpoint. -/
theorem statementWith_eq (C : Contract) (k : Callbacks C) :
    statementWith C k = UncheckedNegationComputationV2.statementRaw C
      {callbacks C k with elabStmtP := elabStmtPClosedWith C (callbacks C k)} := by
  funext s
  exact statementRaw_eq C _ s

/-- The lower guarded endpoint supports the derived closed direct-self callback.
This does not close the three unrestricted recursive inputs. -/
theorem statementWith_closed_self (C : Contract) (k : Callbacks C) :
    statementWith C k = UncheckedNegationComputationV2.statementRaw C
      {callbacks C k with elabStmtP := statementWith C k} := by
  exact (Solidity.UncheckedPublicEntryV2.statementWith_closed_self C k).trans
    (funext fun s => statementRaw_eq C
      {callbacks C k with elabStmtP := statementWith C k} s)

/-- Callback independence transfers as equality of complete lower producer actions. -/
theorem producer_callback_independent (C : Contract) (rc other : ElabRec C)
    (n : Nat) (d a : String) :
    UncheckedNegationComputationV2.produceRaw C rc n d a =
      UncheckedNegationComputationV2.produceRaw C other n d a := by
  rw [← produceRaw_eq, ← produceRaw_eq]
  exact Solidity.UncheckedPublicEntryV2.producer_callback_independent C rc other n d a

/-- Actual unchecked preprocessing and branch restoration reach the lower producer.
This retains the finite functional boundary of the original receipt. -/
theorem unchecked_negation (C : Contract) (k : Callbacks C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    statementWith C (step C k) (.unchecked [.assign (.name d) (.unop .neg (.name a))])
      sc (Γ,counter) memo =
    UncheckedNegationProducerV2.uncheckedScope
      (UncheckedNegationComputationV2.produceRaw C (callbacks C k) n d a)
      sc (Γ,counter) memo := by
  rw [Solidity.UncheckedPublicEntryV2.unchecked_negation C k Γ d a m n counter rd ra sc memo hd ha,
    produceRaw_eq]


/-- The finite unchecked placement receipt transfers through actual SProg.chain.
Both chain errors and the restored context with final counter/memo are retained. -/
theorem unchecked_negation_placed (C : Contract) (k : Callbacks C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    (callbacks C (step C (step C k))).elabScope Γ.toNCtx
      [.unchecked [.assign (.name d) (.unop .neg (.name a))]] sc (Γ,counter) memo = (do
      let ((out,st),mm) ← UncheckedNegationComputationV2.produceRaw C (callbacks C k)
        n d a {sc with unchecked := true, top := false} (Γ,counter) memo
      let program ← SProg.chain Γ.toNCtx.names Γ.toNCtx.ctx out
      pure ((program,(Γ,st.2)),mm)) := by
  rw [Solidity.UncheckedPublicEntryV2.unchecked_negation_placed C k Γ d a m n counter rd ra sc memo hd ha]
  simp only [UncheckedNegationProducerV2.placedRaw, produceRaw_eq, bind_assoc, pure_bind]

end ComputationTransfer

end Solidity.UncheckedPublicEntryV2
