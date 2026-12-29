import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2.Preparation
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Call
import Solidity.Correctness.Elab.StmtClosureCongruence

/-!
# Named call statements in a well-founded order

`callName` supplies the pointwise certificate for `StatementFamilies.callName`
from `WithinV2` and `Comparisons`. The latter bounds the candidates presented
by the landed hoisting and argument-preparation certificates, and compares
the ordinary call or constructor request after successful argument preparation.

The entry's contract lookup and the hoisting arm's reader lookup remain
separate. In particular, the latter admits modular builtin expansion only
at three arguments. The certificate retains the refusal at any other arity
and the refusal of constructor calls from a reader with `top = false`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementNamedCallGeneralOrder

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open ElabAgree.ReceiverPushDecreasesV2 (UnderV2 underV2_request)
open AnyHoistV2 (WithinV2 low_hoistsV2)

variable {C : Contract} [FreshNames] {R : RawExpr → RawExpr → Prop}
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

private abbrev named (f : String) (args : List RawExpr) : RawStmt := .call (.name f) args

/-- The early discard rewrite consults the contract declarations. -/
abbrev discardedBuiltin (C : Contract) (f : String) : Bool :=
  (byteBuiltin f || f == "erc7201" || f.startsWith "#slice") && (lookupBy f C.funs).isNone

/-- The later builtin dispatch consults the current reader's declarations. -/
abbrev undeclared (sc : ElabScope) (f : String) : Bool := sc.funs.all (·.1 != f)

/-- Builtins hoisted whole by the later dispatch. -/
abbrev wholeBuiltin (f : String) : Bool := byteBuiltin f || f == "erc7201"

/-- The function-value pass on a named call's argument list. -/
def fnArgs (C : Contract) (Γ : ECtx) (f : String) (args : List RawExpr) :
    Except String (List RawExpr) :=
  if f == callValueName then do
    match ← fnPure C Γ (.call f args) with
    | .call _ actuals => pure actuals
    | _ => pure args
  else args.mapM (fnPure C Γ)

/-- The successful source passes on the route preserving the named call. -/
def NamedPrepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (f : String)
    (args actuals : List RawExpr) : Prop :=
  ∃ ordered typed widened,
    discardedBuiltin C f = false ∧
    args.mapM (RawExpr.orderNamed sc.funs) = .ok ordered ∧
    fnArgs C Γ f ordered = .ok typed ∧
    typed.mapM (bytesPure C Γ) = .ok widened ∧
    widened.mapM (narrowPure C sc.unchecked Γ) = .ok actuals

/-- The successful source passes on the route rewriting the call to a discarded operand. -/
def DiscardPrepared (C : Contract) (sc : ElabScope) (Γ : ECtx) (f : String)
    (args : List RawExpr) (e : RawExpr) : Prop :=
  ∃ ordered typed widened,
    discardedBuiltin C f = true ∧
    args.mapM (RawExpr.orderNamed sc.funs) = .ok ordered ∧
    fnPure C Γ (.call f ordered) = .ok typed ∧
    bytesPure C Γ typed = .ok widened ∧
    narrowPure C sc.unchecked Γ widened = .ok e

/-- The reader guards that leave a call for argument preparation. -/
abbrev PreparesArgs (sc : ElabScope) (f : String) : Prop :=
  undeclared sc f = false ∨ wholeBuiltin f = false ∧ ModOp.ofName? f = none

/-- The comparisons for the named call, at the statement's original reader. -/
structure Comparisons (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) (f : String) (args : List RawExpr) (sc : ElabScope) (Γ : ECtx) : Prop where
  discard : ∀ e, DiscardPrepared C sc Γ f args e → ∀ i, Requests C R e i →
    WellFoundedRelation.rel (p i sc) (p (.stmt (named f args)) sc)
  builtin : ∀ actuals, NamedPrepared C sc Γ f args actuals →
    undeclared sc f = true → wholeBuiltin f = true → ∀ i, Requests C R (.call f actuals) i →
    WellFoundedRelation.rel (p i sc) (p (.stmt (named f args)) sc)
  modular : ∀ op a b k, NamedPrepared C sc Γ f args [a, b, k] →
    undeclared sc f = true → wholeBuiltin f = false → ModOp.ofName? f = some op →
    ∀ i, Requests C R (.modular op a b k) i →
    WellFoundedRelation.rel (p i sc) (p (.stmt (named f args)) sc)
  argument : ∀ actuals, NamedPrepared C sc Γ f args actuals → PreparesArgs sc f →
    ∀ a ∈ actuals, ∀ i, Requests C R a i →
    WellFoundedRelation.rel (p i sc) (p (.stmt (named f args)) sc)
  lateCopy : ∀ actuals, NamedPrepared C sc Γ f args actuals → PreparesArgs sc f →
    C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
    ∀ T y x, WellFoundedRelation.rel (p (.stmt (.declMemory T y (some (.name x)))) sc)
      (p (.stmt (named f args)) sc)
  ordinary : ∀ actuals, NamedPrepared C sc Γ f args actuals → PreparesArgs sc f → f ≠ "constructor" →
    ∀ prepared, HoistCallTailDecreases.Prepared R actuals prepared → prepared.length ≤ actuals.length →
    WellFoundedRelation.rel (p (.callRet f prepared none 256 false false false false) sc)
      (p (.stmt (named f args)) sc)
  constructor : ∀ actuals, NamedPrepared C sc Γ f args actuals → PreparesArgs sc f →
    f = "constructor" → sc.top = true →
    ∀ prepared, HoistCallTailDecreases.Prepared R actuals prepared → prepared.length ≤ actuals.length →
    WellFoundedRelation.rel (p (.callRet "constructor" prepared none 256 true true false false) sc)
      (p (.stmt (named f args)) sc)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

local notation "measured" => knotWith (ElabV3.weightedRank C p) C

private theorem args_below (out : WithinV2 C R p) {s : RawStmt} {sc : ElabScope}
    (f : String) (args : List RawExpr) (st memo)
    (child : ∀ a ∈ args, ∀ i, Requests C R a i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc))
    (late : C.evalOrder.binaryLeftToRight = true → f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      ∀ T y x, WellFoundedRelation.rel (p (.stmt (.declMemory T y (some (.name x)))) sc) (p (.stmt s) sc)) :
    Below C measured (UnderV2 C p s sc)
      (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo := by
  have outputs e sc st m o st' m' run := out e sc o ⟨st, m, st', m', run⟩
  obtain ⟨sites, trace, all⟩ := HoistCallTailDecreases.arguments_coveredV2
    (P := UnderV2 C p s sc) (sc := sc) (fun K => (callBodyRec C K).hoist) f args st memo
    (fun a ha st m => (HoistCallTailDecreases.hoist_covered outputs a sc st m).mono
      fun ⟨i, _, _, _⟩ ⟨same, request⟩ => by
        cases same; exact underV2_request request (child a ha i request))
    fun order decl T y x _ _ => Prod.Lex.right _ (late order decl T y x)
  exact ⟨sites, .ofV1 trace, all⟩

private theorem ctor_below {k : DecodeKnot C} {B : DecodeSite → Prop} (args : List RawExpr)
    (sc : ElabScope) (st memo)
    (top : sc.top = true → B ⟨.callRet "constructor" args none 256 true true false false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabCtor args) sc st memo := by
  change Below C k B (fun K => elabCtorWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w t c n sf => K (.callRet f args res w t c n sf))) args) sc st memo
  unfold elabCtorWith
  refine .known rfl ?_
  cases ht : sc.top
  · simp only [Bool.false_eq_true, if_false]
    first | exact .const _ _ _ _ | exact .refused _ _ _ _ _
  · simp only [if_true, pure_bind]
    exact .bind (.call _ _ _ _ (top ht)) fun _ _ _ _ => .const _ _ _ _

private theorem named_final (out : WithinV2 C R p) {f args sc Γ actuals}
    (bounds : Comparisons C R p f args sc Γ)
    (prep : NamedPrepared C sc Γ f args actuals) (route : PreparesArgs sc f)
    {st memo v st' memo'}
    (run : (callBodyRec C measured).hoistCallArgs f actuals sc st memo = .ok ((v, st'), memo')) :
    Below C measured (UnderV2 C p (named f args) sc)
      (fun K => (callBodyRec C K).elabStmt1 (named f v.2)) sc st' memo' := by
  have outputs e sc st m o st' m' run := out e sc o ⟨st, m, st', m', run⟩
  have prepared := HoistCallTailDecreases.prepared_of_outputs outputs _ f actuals _ _ _ _ _ _ run
  have count := HoistCallTailDecreases.prepared_length _ _ f actuals _ _ _ _ _ _ run
  by_cases ctor : f = "constructor"
  · subst f
    refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]; rfl)
      (ctor_below v.2 sc st' memo' ?_)
    intro top
    have same : sc.callRank C true = sc.callRank C false := by simp only [ElabScope.callRank, top, Bool.true_or]
    change WellFoundedRelation.rel (sc.callRank C true, _) (sc.callRank C false, _)
    rw [same]
    exact Prod.Lex.right _ (bounds.constructor actuals prep route rfl top v.2 prepared count)
  · refine .transfer (fun K => ?_) (elabCall_below f v.2 none 256 false sc st' memo'
      (Prod.Lex.right _ (bounds.ordinary actuals prep route ctor v.2 prepared count)))
    rw [StmtConditional.statementFinal_eq]
    unfold named elabStmt1With
    dsimp only
    simp only []

private theorem ordinary_hoists (out : WithinV2 C R p) {f args sc Γ actuals}
    (bounds : Comparisons C R p f args sc Γ) (prep : NamedPrepared C sc Γ f args actuals)
    (route : PreparesArgs sc f) (st memo)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C))
    (finish : ∀ (v : SProg C × List RawExpr) st' memo', Below C measured (UnderV2 C p (named f args) sc)
        (fun K => (callBodyRec C K).elabStmt1 (named f v.2)) sc st' memo' →
      Below C measured (UnderV2 C p (named f args) sc)
        (fun K => G K (v.1, named f v.2)) sc st' memo') :
    Below C measured (UnderV2 C p (named f args) sc)
      (fun K => (callBodyRec C K).hoistCallArgs f actuals >>= fun v => G K (v.1, named f v.2))
      sc st memo :=
  .bind (args_below out f actuals st memo (bounds.argument actuals prep route)
    (bounds.lateCopy actuals prep route)) fun v st' memo' run =>
      finish v st' memo' (named_final out bounds prep route run)

private theorem discard_hoist {k : DecodeKnot C} {B : DecodeSite → Prop} {sc : ElabScope}
    (e : RawExpr) (st memo) (h : Hoists k B sc e)
    (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C))
    (finish : ∀ P st' memo', Below C k B (fun K => G K (P, .eval [])) sc st' memo') :
    Below C k B (fun K => do
      let v ← (callBodyRec C K).hoist e
      let w ← captureExpr C v.2
      G K (v.1 ++ w.1, .eval [])) sc st memo := by
  refine .bind (h _ _) fun v _ _ _ => ?_
  exact .bind (.const (captureExpr C v.2) _ _ _) fun w _ _ _ => finish (v.1 ++ w.1) _ _

private theorem named_hoists (out : WithinV2 C R p) {f args sc Γ actuals}
    (bounds : Comparisons C R p f args sc Γ) (prep : NamedPrepared C sc Γ f args actuals)
    (st memo) (G : DecodeKnot C → SProg C × RawStmt → ElabM (SProg C))
    (discarded : ∀ P st' memo', Below C measured (UnderV2 C p (named f args) sc)
      (fun K => G K (P, .eval [])) sc st' memo')
    (called : ∀ (v : SProg C × List RawExpr) st' memo', Below C measured (UnderV2 C p (named f args) sc)
        (fun K => (callBodyRec C K).elabStmt1 (named f v.2)) sc st' memo' →
      Below C measured (UnderV2 C p (named f args) sc)
        (fun K => G K (v.1, named f v.2)) sc st' memo') :
    Below C measured (UnderV2 C p (named f args) sc)
      (fun K => (callBodyRec C K).hoistStmt (named f actuals) >>= G K) sc st memo := by
  simp only [StmtConditional.statementPrepare_eq]
  unfold named hoistStmtWith
  dsimp only
  simp only [bind_assoc]
  refine .known rfl ?_
  refine choose_bind (fun absent => ?_) (fun present => ?_) <;> try simp only [bind_assoc, pure_bind]
  · refine choose_bind (fun builtin => ?_) (fun other => ?_) <;> try simp only [bind_assoc, pure_bind]
    · exact discard_hoist (.call f actuals) _ _
        (low_hoistsV2 out (bounds.builtin actuals prep absent builtin)) G discarded
    · cases mod : ModOp.ofName? f <;> dsimp only <;> try simp only [bind_assoc, pure_bind]
      case none =>
        exact ordinary_hoists out bounds prep (.inr ⟨Bool.eq_false_iff.mpr other, mod⟩) _ _ G called
      case some op =>
        rcases actuals with _ | ⟨a, _ | ⟨b, _ | ⟨k, _ | ⟨extra, rest⟩⟩⟩⟩
          <;> dsimp only <;> try simp only [bind_assoc, pure_bind]
          <;> try exact .refused _ _ _ _ _
        exact discard_hoist (.modular op a b k) _ _
          (low_hoistsV2 out (bounds.modular op a b k prep absent (Bool.eq_false_iff.mpr other) mod))
          G discarded
  · exact ordinary_hoists out bounds prep (.inl (Bool.eq_false_iff.mpr present)) _ _ G called

omit [FreshNames] in
private theorem map_named (F : RawExpr → Except String RawExpr) (f : String) (args : List RawExpr)
    (leaf : F (.name f) = pure (.name f)) :
    (named f args).mapExprsM F = (do pure (named f (← args.mapM F))) := by
  simp only [named, RawStmt.mapExprsM, leaf, pure_bind]

private theorem bytes_named (Γ : ECtx) (f : String) (args : List RawExpr) :
    bytesStmt C Γ (named f args) = (do pure (named f (← args.mapM (bytesPure C Γ)))) := by
  unfold bytesStmt
  rw [map_named _ _ _ ((bytesPure_other C Γ).2.1 f)]
  simp only [bind_assoc, pure_bind, named]

omit [FreshNames] in
private theorem map_discard (F : RawExpr → Except String RawExpr) (e : RawExpr) :
    (RawStmt.eval [e]).mapExprsM F = (do pure (.eval [← F e])) := by
  simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]

private theorem bytes_discard (Γ : ECtx) (e : RawExpr) :
    bytesStmt C Γ (.eval [e]) = (do pure (.eval [← bytesPure C Γ e])) := by
  unfold bytesStmt
  simp only [map_discard, bind_assoc, pure_bind]

local macro "pass_result " h:ident " as " fact:ident : tactic => `(tactic|
  (obtain ⟨_, $fact:ident, shape⟩ := bind_ok $h
   cases shape
   clear $h))

local macro "width_validation" : tactic => `(tactic|
  (dsimp only
   simp only [pure_bind, ite_self]
   refine Below.known (F := read) rfl ?_
   refine Below.known (F := ctx) rfl ?_
   refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
   keep_check_loop run
   refine Below.known (F := read) rfl ?_
   refine Below.known (F := ctx) rfl ?_))

private theorem fn_stage (f : String) (args : List RawExpr) :
    entryFn C (named f args) =
    (do pure (named f (← ElabM.lift (fnArgs C (← ctx) f args))) : ElabM RawStmt) := by
  unfold entryFn named
  dsimp only
  by_cases hf : (f == callValueName) = true
  · simp only [hf, if_true, fnArgs]
    congr 1
    funext Γ
    generalize fnPure C Γ (.call f args) = result
    cases result with
    | error err => rfl
    | ok expr => cases expr <;> rfl
  · simp only [hf, Bool.false_eq_true, if_false, fnArgs, map_named _ _ _ ((fnPure_other C _).2.1 f)]
    congr 1
    funext Γ
    generalize args.mapM (fnPure C Γ) = result
    cases result <;> rfl

-- Use the reducible witness of elabStmtPWith_entry_decomposition, so each
-- known entry shape can reduce the suffix independently of the source passes.
private noncomputable def entrySuffix (rc : ElabRec C) :
    { next : RawStmt → ElabM (SProg C) // ∀ s, elabStmtPWith C rc s = entryGuarded C rc s next } := by
  refine ⟨?next, fun s => ?proof⟩
  case proof => rfl

private theorem named_entry (out : WithinV2 C R p) {f args sc} (st : ECtx × Nat) (memo : CallMemo)
    (bounds : Comparisons C R p f args sc st.1) {orderedArgs : List RawExpr}
    (early : discardedBuiltin C f = false)
    (ordered : args.mapM (RawExpr.orderNamed sc.funs) = .ok orderedArgs) :
    Below C measured (UnderV2 C p (named f args) sc)
      (fun K => entryFn C (named f orderedArgs) >>= (entrySuffix (callBodyRec C K)).1) sc st memo := by
  rw [fn_stage]
  simp only [bind_assoc, pure_bind]
  refine .known (F := ctx) rfl ?_
  recorded_pass typed
  dsimp only [entrySuffix]
  simp only [pure_bind]
  refine .known (F := ctx) rfl ?_
  rw [bytes_named]
  recorded_pass h₃
  pass_result h₃ as widened
  width_validation
  simp only [map_named _ _ _ ((narrowPure_other C _ _).2.1 f)]
  recorded_pass h₄
  pass_result h₄ as narrowed
  refine named_hoists out bounds ⟨_, _, _, early, ordered, typed, widened, narrowed⟩ _ _ _ ?_ ?_
  · intro P st' memo'
    target_finish
  · intro v st' memo' final
    repeat refine Below.known rfl ?_
    exact .bind final fun _ _ _ _ => .const _ _ _ _

private theorem discard_entry (out : WithinV2 C R p) {f args sc} (st : ECtx × Nat) (memo : CallMemo)
    (bounds : Comparisons C R p f args sc st.1) {orderedArgs : List RawExpr}
    (early : discardedBuiltin C f = true)
    (ordered : args.mapM (RawExpr.orderNamed sc.funs) = .ok orderedArgs) :
    Below C measured (UnderV2 C p (named f args) sc)
      (fun K => entryFn C (.eval [.call f orderedArgs]) >>= (entrySuffix (callBodyRec C K)).1) sc st memo := by
  simp only [entryFn, bind_assoc]
  refine .known (F := ctx) rfl ?_
  rw [map_discard]
  recorded_pass h₂
  pass_result h₂ as typed
  dsimp only [entrySuffix]
  simp only [pure_bind]
  refine .known (F := ctx) rfl ?_
  rw [bytes_discard]
  recorded_pass h₃
  pass_result h₃ as widened
  width_validation
  simp only [map_discard]
  recorded_pass h₄
  pass_result h₄ as narrowed
  simp only [eval_shape, bind_assoc, pure_bind]
  refine .bind (eager_hoists _ _ _ sc (fun e he => ?_) _ _) fun _ _ _ _ => ?_
  · cases List.mem_singleton.mp he
    exact low_hoistsV2 out (bounds.discard _ ⟨_, _, _, early, ordered, typed, widened, narrowed⟩)
  · target_finish

/-- The selected-site decrease of `f(args);` in any well-founded order.
The contract discard route, the reader builtin routes and the ordinary and
constructor routes require only their corresponding named comparisons. -/
theorem callName (out : WithinV2 C R p) (f : String) (args : List RawExpr) (sc st memo)
    (bounds : Comparisons C R p f args sc st.1) :
    StmtSelectedDecreasesAt C p (.call (.name f) args) sc st memo := by
  change Below C measured (UnderV2 C p (named f args) sc)
    (fun K => knotF C K (.stmt (named f args))) sc st memo
  refine Below.transfer
    (G := fun K => entryGuarded C (callBodyRec C K) (named f args) (entrySuffix (callBodyRec C K)).1)
    (fun K => ?_) ?_
  · rw [StmtConditional.statementEntry_eq, elabStmtPClosedWith_fallback C _ sc _
      (by simp [named]) rfl, (entrySuffix (callBodyRec C K)).2]
  simp only [named, entryGuarded, pure_bind, entryPrefixK_eq]
  unfold entryPrefix
  simp only [bind_assoc]
  refine .known (F := read) rfl ?_
  rw [map_named _ _ _ ((orderNamed_leaves sc.funs).2.1 f)]
  recorded_pass h₁
  pass_result h₁ as ordered
  refine .known (F := read) rfl ?_
  simp only [entryCustomErrors, entryReasonCheck, pure_bind]
  cases early : discardedBuiltin C f with
  | false =>
    simp only [entryBuiltin, entryValue, discardedBuiltin] at early ⊢
    simp only [early, Bool.false_eq_true, if_false]
    exact named_entry out st _ bounds early ordered
  | true =>
    simp only [entryBuiltin, entryValue, discardedBuiltin] at early ⊢
    simp only [early, if_true]
    exact discard_entry out st _ bounds early ordered

/--
info: 'Solidity.ElabKnotLaws.RankClosed.StatementNamedCallGeneralOrder.callName' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms callName

end Solidity.ElabKnotLaws.RankClosed.StatementNamedCallGeneralOrder
