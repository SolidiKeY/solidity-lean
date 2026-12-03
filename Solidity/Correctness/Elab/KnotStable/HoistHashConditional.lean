import Solidity.Correctness.Elab.HashCongruence
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.HoistArithmeticCongruence
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Conditional cut agreement for the hash pipeline. These helpers do not
assert whole-entry stability or choose a concrete rank. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-! Internal operational scaffolding for structural hoisting. Builders must
take no knot argument, expose every production callback as a request, and use
knot-independent effects. Production alignment must then hold for every knot.
No public consumer interface is frozen here. -/
private inductive HashPlan : Type → Type 1 where
  | effect {β : Type} (x : ElabM β) : HashPlan β
  | request (i : ElabV2.Call) : HashPlan (ElabV2.Call.Res C i)
  | bind {β γ : Type} (x : HashPlan β) (f : β → HashPlan γ) : HashPlan γ
  | localScope {β : Type} (scope : ElabScope → ElabScope) (x : HashPlan β) : HashPlan β

private def runHashPlan (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    {β : Type} : HashPlan C β → ElabM β
  | .effect x => x
  | .request i => k i
  | .bind x f => runHashPlan k x >>= fun a => runHashPlan k (f a)
  | .localScope scope x => fun sc => runHashPlan k x (scope sc)

/-- The fixed plan's requests must decrease, including a request that fails.
A bind imposes continuation obligations only at the actual successful output,
with the complete returned context, counter and memo. -/
private def HashPlanBelow (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) {β : Type}
    (plan : HashPlan C β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  match plan with
  | .effect _ => True
  | .request i => WellFoundedRelation.rel (μ i sc) level
  | .bind x f => HashPlanBelow μ level k x sc st memo ∧
    ∀ a st' memo', runHashPlan C k x sc st memo = .ok ((a, st'), memo') →
      HashPlanBelow μ level k (f a) sc st' memo'
  | .localScope scope x => HashPlanBelow μ level k x (scope sc) st memo

omit [FreshNames] in
/-- Operational cut agreement requires only the strict decreases at reached
requests. This is independent of whole-knot stability and retains failures. -/
private theorem hashPlan_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) {β : Type}
    (plan : HashPlan C β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h_decrease : HashPlanBelow C μ level k plan sc st memo) :
    runHashPlan C (ElabV2.cut μ level k) plan sc st memo =
      runHashPlan C k plan sc st memo := by
  induction plan generalizing sc st memo with
  | effect x => rfl
  | request i =>
    change WellFoundedRelation.rel (μ i sc) level at h_decrease
    simp only [runHashPlan, ElabV2.cut, if_pos h_decrease]
    rfl
  | bind x f ihx ihf =>
    change (do
      let ((a, st'), memo') ← runHashPlan C (ElabV2.cut μ level k) x sc st memo
      runHashPlan C (ElabV2.cut μ level k) (f a) sc st' memo') =
      (do
      let ((a, st'), memo') ← runHashPlan C k x sc st memo
      runHashPlan C k (f a) sc st' memo')
    rw [ihx sc st memo h_decrease.1]
    cases hr : runHashPlan C k x sc st memo with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨a, st'⟩, memo'⟩
      exact ihf a sc st' memo' (h_decrease.2 a st' memo' hr)
  | localScope scope x ih =>
    exact ih (scope sc) st memo h_decrease


/-- Fixed operational plan for the generated statement sequence. -/
private def hashStmtPlan : List RawStmt → HashPlan C (SProg C)
  | [] => .effect (pure [])
  | s :: ss => .bind (.request (.stmt s)) fun P =>
    .bind (hashStmtPlan ss) fun Q => .effect (pure (P ++ Q))

omit [FreshNames] in
/-- Statement plans align uniformly with the unchanged production traversal. -/
private theorem runHashStmtPlan
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (ss : List RawStmt) :
    runHashPlan C k (hashStmtPlan C ss) = elabStmtsPWith C (fun s => k (.stmt s)) ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [hashStmtPlan, runHashPlan, elabStmtsPWith, ih]


/-- These arms fold to themselves and invoke their operand exactly once. -/
private inductive HashFrame where
  | field (name : String)
  | incDec (op : IncDec)
  | newArr (ty : RawTy)

private def HashFrame.wrap : HashFrame → RawExpr → RawExpr
  | .field f, a => .field a f
  | .incDec op, a => .incDec op a
  | .newArr ty, a => .newArr ty a

/-- The suffix uses no recursive callback other than its pure replay. -/
private def hashReplayRec (out : SProg C × RawExpr) : ElabRec C :=
  { (default : ElabRec C) with hoist := fun _ => pure out }

private theorem hashFrame_run (rc : ElabRec C) (frame : HashFrame) (a : RawExpr) :
    hoistWith C rc (frame.wrap a) =
      (rc.hoist a >>= fun out => hoistWith C (hashReplayRec C out) (frame.wrap a)) := by
  cases frame with
  | field f => rfl
  | incDec op => rfl
  | newArr ty => rfl

private def hashFramePlan (frame : HashFrame) (a : RawExpr)
    (child : HashPlan C (SProg C × RawExpr)) : HashPlan C (SProg C × RawExpr) :=
  .bind child fun out => .effect (hoistWith C (hashReplayRec C out) (frame.wrap a))

private theorem runHashFramePlan
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (frame : HashFrame)
    (a : RawExpr) (child : HashPlan C (SProg C × RawExpr)) :
    runHashPlan C k (hashFramePlan C frame a child) =
      hoistWith C { (default : ElabRec C) with hoist := fun _ => runHashPlan C k child }
        (frame.wrap a) := by
  rw [hashFrame_run]
  rfl

private theorem hashFrame_structural
    (record : (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (stmts : List RawStmt → ElabM (SProg C))
    (fallback : RawExpr → ElabM (SProg C × RawExpr)) (frame : HashFrame) (a : RawExpr) :
    ElabHoist.namedStructural C record stmts fallback (frame.wrap a) =
      hoistWith C { record (ElabHoist.namedStructural C record stmts fallback) with
        hoist := ElabHoist.namedStructural C record stmts fallback, elabStmtsP := stmts,
        hoistArgs := hoistArgsWith C (ElabHoist.namedStructural C record stmts fallback),
        hoistBinop := hoistBinopWith C (ElabHoist.namedStructural C record stmts fallback) }
        (frame.wrap a) := by
  rw [ElabHoist.namedStructural_eq]
  cases frame <;> rfl

private theorem hashFrame_call_run
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (frame : HashFrame) (f : String) (args : List RawExpr) :
    runHashPlan C k (hashFramePlan C frame (.call f args) (.request (.hoist (.call f args)))) =
      (callBodyRec C k).hoist (frame.wrap (.call f args)) := by
  rw [runHashFramePlan, hashFrame_run]
  change _ = hoistWithCallbacks C _ _ _ _
  simp only [hoistWithCallbacks, hashFrame_structural]
  conv => rhs; rw [hashFrame_run]
  simp only [ElabHoist.namedStructural_call, runHashPlan]

private theorem hashFrame_call_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (frame : HashFrame) (f : String) (args : List RawExpr)
    (h_call_decrease : WellFoundedRelation.rel (μ (.hoist (.call f args)) sc) level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (frame.wrap (.call f args)) sc st memo =
      (callBodyRec C k).hoist (frame.wrap (.call f args)) sc st memo := by
  rw [← hashFrame_call_run, ← hashFrame_call_run]
  apply hashPlan_cut_run
  exact ⟨h_call_decrease, fun _ _ _ _ => trivial⟩

section SingleCall
variable (μ : ElabV2.Call → ElabScope → α) (level : α)
  (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
  (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (f : String) (args : List RawExpr)
  (h_call_decrease : WellFoundedRelation.rel (μ (.hoist (.call f args)) sc) level)

include h_call_decrease

/-- The field suffix, including fixed-array length capture, preserves the run. -/
theorem hashFieldCallHoist_cut_run (field : String) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (.field (.call f args) field) sc st memo =
      (callBodyRec C k).hoist (.field (.call f args) field) sc st memo :=
  hashFrame_call_cut_run C μ level k sc st memo (.field field) f args h_call_decrease

/-- The increment/decrement suffix retains its typing failures and captures. -/
theorem hashIncDecCallHoist_cut_run (op : IncDec) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (.incDec op (.call f args)) sc st memo =
      (callBodyRec C k).hoist (.incDec op (.call f args)) sc st memo :=
  hashFrame_call_cut_run C μ level k sc st memo (.incDec op) f args h_call_decrease

/-- Allocation checks and fresh names run at the operand callback's output state. -/
theorem hashNewArrCallHoist_cut_run (ty : RawTy) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (.newArr ty (.call f args)) sc st memo =
      (callBodyRec C k).hoist (.newArr ty (.call f args)) sc st memo :=
  hashFrame_call_cut_run C μ level k sc st memo (.newArr ty) f args h_call_decrease
end SingleCall

/-- Unary operators on a call preserve the reached call and the subsequent
narrow capture, including either refusal and the complete state and memo. -/
theorem hashUnopCallHoist_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (op : UnOp) (f : String) (args : List RawExpr)
    (h_call_decrease : WellFoundedRelation.rel (μ (.hoist (.call f args)) sc) level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (.unop op (.call f args)) sc st memo =
      (callBodyRec C k).hoist (.unop op (.call f args)) sc st memo := by
  change hoistWithCallbacks C _ _ _ _ sc st memo = hoistWithCallbacks C _ _ _ _ sc st memo
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_eq]
  apply hoistWith_unop_agree C _ _ sc _ (.call f args) op _ _ st memo
  · cases op <;> rfl
  · intro st' memo'
    simp only [ElabHoist.namedStructural_call, ElabV2.cut, if_pos h_call_decrease]
    rfl

/-- The callback-free index prelude runs after the base, and may capture it.
The Boolean is the actual decision to evaluate the original index operand. -/
def hashIndexPrefix (base : RawExpr) (index : RawExpr) : ElabM (SProg C × RawExpr × Bool) := do
  if index.hasIncDec then
    let ec ← ctx
    let rebinds := index.any fun
      | .assign target _ => storageMappingAlias? C ec target
      | _ => false
    let (P, base) ← if storageMappingAlias? C ec base && rebinds then forceArg C base
      else captureExpr C base
    return (P, base, true)
  else if powerDataNeeded C (← read) (← ctx) index then
    let (P, base) ← captureExpr C base
    return (P, base, true)
  else return ([], base, index.hasIdxLen || index.hasCast || hasNarrow C (← ctx) index)

private def hashIndexPlan (index : RawExpr)
    (baseChild indexChild : HashPlan C (SProg C × RawExpr)) : HashPlan C (SProg C × RawExpr) :=
  .bind baseChild fun out => .bind (.effect (hashIndexPrefix C out.2 index)) fun pre =>
    if pre.2.2 then .bind indexChild fun rhs =>
      .effect (pure (out.1 ++ pre.1 ++ rhs.1, .index pre.2.1 rhs.2))
    else .effect (pure (out.1, .index out.2 index))

omit [FreshNames] in
private theorem hashBind_ite {β γ : Type} (p : Prop) [Decidable p]
    (x y : ElabM β) (f : β → ElabM γ) :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  split <;> rfl

private theorem hashIndex_run (rc : ElabRec C) (base index : RawExpr) :
    hoistWith C rc (.index base index) = (do
      let (P, base) ← rc.hoist base
      let (Pc, base', reached) ← hashIndexPrefix C base index
      if reached then
        let (Q, index) ← rc.hoist index
        pure (P ++ Pc ++ Q, .index base' index)
      else pure (P, .index base index)) := by
  have hfold : (liftM (RawExpr.index base index).foldConst : ElabM RawExpr) =
      pure (.index base index) := rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  simp only [hashIndexPrefix, bind_assoc, pure_bind, hashBind_ite, ↓reduceIte, List.append_nil]
  rfl

/-- Exact operational equation used by the index cut proof and its controls. -/
theorem hashIndexCalls_run
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f g : String)
    (args indices : List RawExpr) :
    (callBodyRec C k).hoist (.index (.call f args) (.call g indices)) = (do
      let (P, base) ← k (.hoist (.call f args))
      let (Pc, base', reached) ← hashIndexPrefix C base (.call g indices)
      if reached then
        let (Q, index) ← k (.hoist (.call g indices))
        pure (P ++ Pc ++ Q, .index base' index)
      else pure (P, .index base (.call g indices))) := by
  change hoistWithCallbacks C _ _ _ _ = _
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_eq]
  rw [hashIndex_run]
  simp only [ElabHoist.namedStructural_call]

private theorem hashIndex_calls_run
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (f g : String)
    (args indices : List RawExpr) :
    runHashPlan C k (hashIndexPlan C (.call g indices)
      (.request (.hoist (.call f args))) (.request (.hoist (.call g indices)))) =
      (callBodyRec C k).hoist (.index (.call f args) (.call g indices)) := by
  rw [hashIndexCalls_run]
  simp only [hashIndexPlan, runHashPlan]
  apply congrArg (fun h => k (.hoist (.call f args)) >>= h)
  funext out
  rcases out with ⟨P, base⟩
  apply congrArg (fun h => hashIndexPrefix C base (.call g indices) >>= h)
  funext pre
  rcases pre with ⟨Pc, base', reached⟩
  cases reached <;> rfl

/-- Indexing requests its second call only after the actual capture prelude
succeeds and selects it. Both callback states and all prefix errors are retained. -/
theorem hashIndexCallsHoist_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f g : String) (args indices : List RawExpr)
    (h_base_decrease : WellFoundedRelation.rel (μ (.hoist (.call f args)) sc) level)
    (h_index_decrease : ∀ out stB memoB,
      k (.hoist (.call f args)) sc st memo = .ok ((out, stB), memoB) →
      ∀ pre stI memoI,
      hashIndexPrefix C out.2 (.call g indices) sc stB memoB = .ok ((pre, stI), memoI) →
      pre.2.2 = true → WellFoundedRelation.rel (μ (.hoist (.call g indices)) sc) level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist
      (.index (.call f args) (.call g indices)) sc st memo =
      (callBodyRec C k).hoist (.index (.call f args) (.call g indices)) sc st memo := by
  rw [← hashIndex_calls_run, ← hashIndex_calls_run]
  apply hashPlan_cut_run
  refine ⟨h_base_decrease, ?_⟩
  intro out stB memoB hb
  refine ⟨trivial, ?_⟩
  intro pre stI memoI hp
  by_cases reached : pre.2.2 = true
  · simp only [reached, ↓reduceIte]
    exact ⟨h_index_decrease out stB memoB hb pre stI memoI hp reached,
      fun _ _ _ _ => trivial⟩
  · simp only [reached]
    trivial

/-- Index traces use the exact callback-free capture prelude and retain only
selected operand invocations. Child trace existence is not callback agreement. -/
theorem hashIndex_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr)) (base index : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (base_trace : ∃ sites, DecodeTrace C k (fun K => H K base) sc st memo sites)
    (index_trace : ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K index) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistWith C {R K with hoist := H K}
      (.index base index)) sc st memo sites := by
  simp only [hashIndex_run]
  apply DecodeTrace.bind_exists base_trace
  rintro ⟨P, base'⟩ stB memoB _
  apply DecodeTrace.bind_exists ⟨[], .constant (hashIndexPrefix C base' index) sc stB memoB⟩
  rintro ⟨Pc, captured, reached⟩ stI memoI _
  dsimp only
  split
  · apply DecodeTrace.bind_exists (index_trace stI memoI)
    rintro ⟨Q, index'⟩ stR memoR _
    exact ⟨[], .constant (pure (P ++ Pc ++ Q, RawExpr.index captured index')) sc stR memoR⟩
  · exact ⟨[], .constant _ sc stI memoI⟩

/-- Named arguments check their spelling and effect order before reordering. -/
private def hashNamedInput (f : String) (ns : List String) (args : List RawExpr) :
    ElabM RawExpr := do
  let fs := (C.structFields f).map (·.1)
  if fs.isEmpty then throw s!"{f}(\{…}): {f} is not a struct or a function declared before this one"
  unless ns.length == fs.length && fs.all ns.contains do
    throw s!"{f}(\{…}) names each member of {f} once: {fs}"
  if ns != fs && args.any (·.hasIncDec) then
    throw s!"{f}(\{…}): an argument with an effect, out of the members' order"
  pure (.call f (fs.map fun g => (lookupBy g (ns.zip args)).getD (.num 0)))

private def hashNamedPlan (f : String) (ns : List String) (args : List RawExpr) :
    HashPlan C (SProg C × RawExpr) :=
  .bind (.effect (hashNamedInput C f ns args)) fun e => .request (.hoist e)

private theorem hashNamedInput_run (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) :
    (hashNamedInput C f ns args >>= rc.hoist) = hoistWith C rc (.named f ns args) := by
  funext sc st memo
  change _ = ((if ((C.structFields f).map (·.1)).isEmpty then throw _ else _ :
    ElabM (SProg C × RawExpr)) sc st memo)
  dsimp only [hashNamedInput]
  (repeat' split) <;> simp_all only [Bool.not_eq_true, pure_bind] <;> rfl

private theorem runHashNamedPlan
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (ns : List String) (args : List RawExpr) :
    runHashPlan C k (hashNamedPlan C f ns args) =
      (callBodyRec C k).hoist (.named f ns args) := by
  change _ = hoistWithCallbacks C _ _ _ (.named f ns args)
  simp only [hoistWithCallbacks, ElabHoist.namedStructural_named]
  rw [← hashNamedInput_run]
  simp only [hashNamedPlan, runHashPlan, hashNamedInput]
  (repeat' split) <;> simp_all only [pure_bind, bind_assoc,
    ElabHoist.namedStructural_call] <;> rfl

/-- The named closure exposes only its post-guard reordered fallback input. -/
theorem hashNamedClosure_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (F : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (fallback_trace : ∀ a st memo, ∃ sites, DecodeTrace C k (fun K => F K a) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => ElabHoist.namedClosure C (R K) (F K) e)
      sc st memo sites := by
  cases e <;> simp only [ElabHoist.namedClosure] <;> try exact fallback_trace _ st memo
  rename_i f ns args
  simp only [← hashNamedInput_run]
  apply DecodeTrace.bind_exists ⟨[], .constant (hashNamedInput C f ns args) sc st memo⟩
  intro ordered next nextMemo _
  exact fallback_trace ordered next nextMemo

/-- Modular traversal traces the actual operand schedule after its early
zero-modulus refusal, including captures and the generated runtime guard. -/
theorem hashModular_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (op : ModOp) (a b modulus : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ e st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistWith C
      {R K with hoist := H K, hoistArgs := hoistArgsWith C (H K)} (.modular op a b modulus))
      sc st memo sites := by
  have hfold : (liftM (RawExpr.modular op a b modulus).foldConst : ElabM RawExpr) =
      pure (.modular op a b modulus) := rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  apply DecodeTrace.bind_exists ⟨[], .constant nctx sc st memo⟩
  intro Γ st1 memo1 _
  split <;> try split
  all_goals try exact ⟨[], .bindError (.constant _ sc st1 memo1) rfl⟩
  all_goals try split
  all_goals first
    | (apply DecodeTrace.bind_exists (decodeHoistArgs_trace C k H [a, b, modulus]
        sc st1 memo1 (fun e _ => child e))
       rintro ⟨P, args⟩ st2 memo2 _
       split
       · exact ⟨[], .constant _ sc st2 memo2⟩
       · exact ⟨[], .bindError (.constant _ sc st2 memo2) rfl⟩)
    | (apply DecodeTrace.bind_exists (child modulus st1 memo1)
       rintro ⟨P, value⟩ st2 memo2 _
       apply DecodeTrace.bind_exists ⟨[], .constant (captureExpr C value) sc st2 memo2⟩
       rintro ⟨Pc, captured⟩ st3 memo3 _
       apply DecodeTrace.bind_exists ⟨[], .constant nctx sc st3 memo3⟩
       intro Γ' st4 memo4 _
       apply DecodeTrace.bind_exists ⟨[], .constant _ sc st4 memo4⟩
       intro guard st5 memo5 _
       apply DecodeTrace.bind_exists (decodeHoistArgs_trace C k H [b, a]
         sc st5 memo5 (fun e _ => child e))
       rintro ⟨Q, args⟩ st6 memo6 _
       exact ⟨[], .constant _ sc st6 memo6⟩)

/-- Binary dispatch traces include power expansion and short-circuit bodies,
not just the ordinary binary operand traversal. -/
theorem hashBinop_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e a b : RawExpr) (op : BinOp) (folded : e.foldConst = .ok (.binop op a b))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a st memo, ∃ sites, DecodeTrace C k (fun K => H K a) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistWith C
      {R K with hoist := H K, hoistBinop := hoistBinopWith C (H K), elabStmtsP := S K} e)
      sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.binop op a b) := by rw [folded]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  repeat' first
    | exact ⟨[], .constant _ _ _ _⟩
    | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
    | (apply DecodeTrace.bind_exists (child _ _ _); intro value next nextMemo returned)
    | (apply DecodeTrace.bind_exists (statements _ _ _); intro value next nextMemo returned)
    | (apply DecodeTrace.bind_exists (decodeHoistBinop_trace C k H _ _ _ _ _ _
        (child _) (child _)); intro value next nextMemo returned)
    | (apply DecodeTrace.bind_exists (decodeEagerArgs_trace C k H _ _ _ _ _ _
        (fun a _ => child a)); intro value next nextMemo returned)
    | (apply DecodeTrace.bind_exists ⟨[], .constant _ _ _ _⟩; intro value next nextMemo returned)
    | split

/-- The reference probe restores saved state and memo only after synthesis succeeds. -/
private theorem hashReferenceProbe_trace (k : DecodeKnot C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ st memo, ∃ sites, DecodeTrace C k (fun K => H K e) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => do
      let saved ← get
      let savedMemo ← getThe CallMemo
      let (_, value) ← H K e
      let ⟨_, t⟩ ← synthM C value
      let loc := match t with | .mpath .. => true | _ => false
      let ty := t.ty
      set saved
      modifyThe CallMemo fun _ => savedMemo
      pure (ty, loc)) sc st memo sites := by
  apply DecodeTrace.bind_exists ⟨[], .constant (get : ElabM (ECtx × Nat)) sc st memo⟩
  intro saved st1 memo1 _
  apply DecodeTrace.bind_exists ⟨[], .constant (getThe CallMemo) sc st1 memo1⟩
  intro savedMemo st2 memo2 _
  apply DecodeTrace.bind_exists (child st2 memo2)
  rintro ⟨P, value⟩ st3 memo3 _
  exact ⟨[], .constant _ sc st3 memo3⟩

private theorem hashIf_trace {β : Type} (k : DecodeKnot C) (p : Prop) [Decidable p]
    (yes no : DecodeKnot C → ElabM β) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (hy : p → ∃ sites, DecodeTrace C k yes sc st memo sites)
    (hn : ¬p → ∃ sites, DecodeTrace C k no sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => if p then yes K else no K) sc st memo sites := by
  by_cases h : p
  · simpa only [h, ↓reduceIte] using hy h
  · simpa only [h, ↓reduceIte] using hn h

/-- Conditional traces retain probe callbacks before successful restoration,
then the actual generated declarations and branches in their returned states. -/
theorem hashConditional_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e condition a b : RawExpr) (folded : e.foldConst = .ok (.ternary condition a b))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a st memo, ∃ sites, DecodeTrace C k (fun K => H K a) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistWith C
      {R K with hoist := H K, elabStmtsP := S K} e) sc st memo sites := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.ternary condition a b) := by
    rw [folded]; rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  dsimp +zetaDelta only
  apply DecodeTrace.bind_exists (child condition st memo)
  rintro ⟨P, condition'⟩ st1 memo1 _
  by_cases strings : (hoistWith.stringsOnly a && hoistWith.stringsOnly b) = true
  · simp only [strings, Bool.false_eq_true, ↓reduceIte]
    repeat' first
      | exact ⟨[], .constant _ _ _ _⟩
      | (apply DecodeTrace.bind_exists (statements _ _ _); intro value next nextMemo returned)
      | (apply DecodeTrace.bind_exists ⟨[], .constant _ _ _ _⟩; intro value next nextMemo returned)
  · simp only [strings, Bool.false_eq_true, ↓reduceIte]
    apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st1 memo1⟩
    intro Γa st2 memo2 _
    apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st2 memo2⟩
    intro Γb st3 memo3 _
    apply DecodeTrace.bind_exists ⟨[], .constant (read : ElabM ElabScope) sc st3 memo3⟩
    intro sca st4 memo4 _
    apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st4 memo4⟩
    intro Γpa st5 memo5 _
    apply DecodeTrace.bind_exists ⟨[], .constant (read : ElabM ElabScope) sc st5 memo5⟩
    intro scb st6 memo6 _
    apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st6 memo6⟩
    intro Γpb st7 memo7 _
    apply hashIf_trace
    · intro needs
      apply DecodeTrace.bind_exists ⟨[], .constant (get : ElabM (ECtx × Nat)) sc st7 memo7⟩
      intro saved st8 memo8 _
      apply DecodeTrace.bind_exists ⟨[], .constant (getThe CallMemo) sc st8 memo8⟩
      intro savedMemo st9 memo9 _
      apply DecodeTrace.bind_exists (child (if a.isLit then b else a) st9 memo9)
      rintro ⟨Q, value⟩ st10 memo10 _
      apply DecodeTrace.bind_exists ⟨[], .constant (synthM C value) sc st10 memo10⟩
      rintro ⟨ty, t⟩ st11 memo11 _
      apply DecodeTrace.bind_exists ⟨[], .constant ctx sc st11 memo11⟩
      intro Γ st12 memo12 _
      apply DecodeTrace.bind_exists ⟨[], .constant (set saved) sc st12 memo12⟩
      intro unit1 st13 memo13 _
      apply DecodeTrace.bind_exists ⟨[], .constant (modifyThe CallMemo fun _ => savedMemo) sc st13 memo13⟩
      intro unit2 st14 memo14 _
      repeat' first
        | (apply DecodeTrace.bind_exists (hashReferenceProbe_trace C k H _ _ _ _ (child _));
            intro value next nextMemo returned)
        | exact ⟨[], .constant _ _ _ _⟩
        | exact ⟨[], .bindError (.constant _ _ _ _) rfl⟩
        | (apply DecodeTrace.bind_exists (child _ _ _); intro value next nextMemo returned)
        | (apply DecodeTrace.bind_exists (statements _ _ _); intro value next nextMemo returned)
        | (apply DecodeTrace.bind_exists ⟨[], .constant _ _ _ _⟩; intro value next nextMemo returned)
        | split
    · intro noNeeds
      exact ⟨[], .constant _ sc st7 memo7⟩

private theorem hashTerminal_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (e out : RawExpr) (hf : e.foldConst = .ok out)
    (terminal : match out with
      | .num .. | .name .. | .bool .. | .env .. | .tuple .. => True
      | _ => False)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => hoistWith C (R K) e) sc st memo sites := by
  have h : (liftM e.foldConst : ElabM RawExpr) = pure out := by rw [hf]; rfl
  unfold hoistWith
  rw [h]
  simp -zeta only [pure_bind]
  cases out <;> try contradiction
  all_goals exact ⟨[], .constant _ sc st memo⟩

/-- Every structural production arm has a finite trace over its child producers. -/
theorem hashStructural_trace (k : DecodeKnot C) (R : DecodeKnot C → ElabRec C)
    (H : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (e : RawExpr) (structural : ElabHoist.structural e = true)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (child : ∀ a st memo, ∃ sites, DecodeTrace C k (fun K => H K a) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => hoistWith C
      {R K with hoist := H K, elabStmtsP := S K, hoistArgs := hoistArgsWith C (H K), hoistBinop := hoistBinopWith C (H K)} e)
      sc st memo sites := by
  let T K :=
    {R K with hoist := H K, elabStmtsP := S K, hoistArgs := hoistArgsWith C (H K), hoistBinop := hoistBinopWith C (H K)}
  change ∃ sites, DecodeTrace C k (fun K => hoistWith C (T K) e) sc st memo sites
  cases hf : e.foldConst with
  | error msg =>
    have h : (liftM e.foldConst : ElabM RawExpr) = throw msg := by rw [hf]; rfl
    unfold hoistWith
    rw [h]
    exact ⟨[], .bindError (.constant _ sc st memo) rfl⟩
  | ok out =>
    have same := ElabHoist.foldConst_same_or_lit e out hf
    have hs : ElabHoist.structural out = true := by
      rcases same with he | hl
      · simpa only [he] using structural
      · cases out <;> simp_all only [RawExpr.isLit, ElabHoist.structural]
    cases out with
    | field | unop | incDec | newArr =>
      exact decodeHoistDirect_trace C k T H e _ hf trivial sc st memo child
    | binop op a b =>
      exact hashBinop_trace C k T H S e a b op hf sc st memo child statements
    | ternary c a b =>
      exact hashConditional_trace C k T H S e c a b hf sc st memo child statements
    | assign l r =>
      exact decodeHoistAssign_trace C k T H S e l r hf sc st memo (child r st memo)
        (fun r => statements _)
    | opAssign op l r =>
      exact decodeHoistOpAssign_trace C k T S e l r op hf sc st memo
        (fun _ => statements _ st memo)
    | index a b =>
      rcases same with he | hl
      · subst e
        exact hashIndex_trace C k T H a b sc st memo (child a st memo) (child b)
      · cases hl
    | modular op a b m =>
      rcases same with he | hl
      · subst e
        exact hashModular_trace C k T H op a b m sc st memo child
      · cases hl
    | call | named => cases hs
    | num | name | bool | env | tuple =>
      exact hashTerminal_trace C k T e _ hf trivial sc st memo

/-- Fuel closes structural traversal without imposing a rank on structural children. -/
theorem hashFuel_trace (k : DecodeKnot C)
    (R : DecodeKnot C → (RawExpr → ElabM (SProg C × RawExpr)) → ElabRec C)
    (S : DecodeKnot C → List RawStmt → ElabM (SProg C))
    (F : DecodeKnot C → RawExpr → ElabM (SProg C × RawExpr))
    (fuel : Nat) (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (fallback : ∀ a st memo, ∃ sites, DecodeTrace C k (fun K => F K a) sc st memo sites)
    (statements : ∀ ss st memo, ∃ sites, DecodeTrace C k (fun K => S K ss) sc st memo sites) :
    ∃ sites, DecodeTrace C k
      (fun K => ElabHoist.hoistFuel C (R K) (S K) (F K) fuel e) sc st memo sites := by
  induction fuel generalizing e st memo with
  | zero => exact fallback e st memo
  | succ n ih =>
    simp only [ElabHoist.hoistFuel]
    by_cases hs : ElabHoist.structural e = true
    · simp only [hs, ↓reduceIte]
      exact hashStructural_trace C k _ _ S e hs sc st memo ih statements
    · simp only [hs, ↓reduceIte]
      exact fallback e st memo

/-- The production structural/named closure has a trace for every input and complete state. -/
theorem hashHoist_trace (k : DecodeKnot C) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k (fun K => (callBodyRec C K).hoist e) sc st memo sites := by
  change ∃ sites, DecodeTrace C k (fun K => hoistWithCallbacks C _ _ _ e) sc st memo sites
  unfold hoistWithCallbacks ElabHoist.namedStructural ElabHoist.hoistStructural
  apply hashFuel_trace
  · intro a current currentMemo
    exact hashNamedClosure_trace C k _ _ a sc current currentMemo
      (fun e st memo => ⟨[⟨.hoist e, sc, st, memo⟩], .call _ sc st memo⟩)
  · intro ss current currentMemo
    exact decodeStmts_trace C k sc ss current currentMemo

/-- Exact production hoist agreement, with decreases only at sites reached in
its full run. Structural and named closure are proved, not assumed stable. -/
theorem hashHoist_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : DecodeKnot C) (e : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (h_reached_decrease : ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist e sc st memo =
      (callBodyRec C k).hoist e sc st memo := by
  obtain ⟨sites, trace⟩ := hashHoist_trace C k e sc st memo
  exact (trace.cut_run μ level (fun site member =>
    h_reached_decrease site ⟨sites, trace, member⟩)).symm

/-- The named structural arm requests only the reordered call, after all
three guards pass. Its refusals need no decrease and retain the exact run. -/
theorem hashNamedHoist_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (ns : List String) (args : List RawExpr)
    (h_reordered_decrease : let fs := (C.structFields f).map (·.1)
      fs.isEmpty = false → (ns.length == fs.length && fs.all ns.contains) = true →
      (ns != fs && args.any (·.hasIncDec)) = false →
      WellFoundedRelation.rel
        (μ (.hoist (.call f (fs.map fun g => (lookupBy g (ns.zip args)).getD (.num 0)))) sc)
        level) :
    (callBodyRec C (ElabV2.cut μ level k)).hoist (.named f ns args) sc st memo =
      (callBodyRec C k).hoist (.named f ns args) sc st memo := by
  rw [← runHashNamedPlan, ← runHashNamedPlan]
  apply hashPlan_cut_run
  refine ⟨trivial, ?_⟩
  intro e st' memo' h
  dsimp only [runHashPlan, hashNamedInput] at h
  (repeat' split at h) <;> simp_all only [Bool.not_eq_true, Bool.false_eq_true,
    Bool.true_eq_false, pure_bind]
  all_goals cases h
  exact h_reordered_decrease trivial trivial trivial


/-- The byte stage needs a capture unless its input already names a memory
path in the actual elaboration context. This is the branch test in
`abiMemBytesWith`, before any allocation or recursive statement. -/
def hashBytesNeedsCapture (a : RawExpr) (st : ECtx × Nat) : Prop :=
  match a with
  | .name _ => match synth C (ECtx.toNCtx st.1) a with
    | .ok (.mpath ..) => False
    | _ => True
  | _ => True

/-- A byte capture's sole recursive callback, with its actual generated name.
The hypothesis is required only on the capture branch. The equality retains
errors, programs, context, fresh counter and memo, starting at arbitrary state.
The declaration callback runs after `freshCapture "mv"`, at counter `st.2 + 1`.
The measure itself depends only on the input and reader scope, as in `cut`. -/
theorem hashBytes_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a : RawExpr)
    (h_capture_decrease : hashBytesNeedsCapture C a st →
      WellFoundedRelation.rel
        (μ (.stmt (.declMemory (.named "bytes")
          (toString (Var.fresh "mv" st.2)) (some a))) sc) level) :
    abiMemBytesWith C (fun s => ElabV2.cut μ level k (.stmt s)) a sc st memo =
      abiMemBytesWith C (fun s => k (.stmt s)) a sc st memo := by
  have capture (h : hashBytesNeedsCapture C a st) :
      Agree sc
        (elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))
          [.declMemory (.named "bytes") (toString (Var.fresh "mv" st.2)) (some a)])
        (elabStmtsPWith C (fun s => k (.stmt s))
          [.declMemory (.named "bytes") (toString (Var.fresh "mv" st.2)) (some a)]) := by
    intro st' memo'
    rw [← runHashStmtPlan, ← runHashStmtPlan]
    apply hashPlan_cut_run
    exact ⟨h_capture_decrease h, fun _ _ _ _ =>
      ⟨trivial, fun _ _ _ _ => trivial⟩⟩
  have capture_run (h : hashBytesNeedsCapture C a st) :
      (do
        let x := toString (← freshCapture "mv")
        pure (← elabStmtsPWith C (fun s => ElabV2.cut μ level k (.stmt s))
          [.declMemory (.named "bytes") x (some a)], x)) sc st memo =
      (do
        let x := toString (← freshCapture "mv")
        pure (← elabStmtsPWith C (fun s => k (.stmt s))
          [.declMemory (.named "bytes") x (some a)], x)) sc st memo := by
    change (do
      let ((P, st'), m') ← elabStmtsPWith C
        (fun s => ElabV2.cut μ level k (.stmt s))
        [.declMemory (.named "bytes") (toString (Var.fresh "mv" st.2)) (some a)]
        sc (st.1, st.2 + 1) memo
      pure (((P, toString (Var.fresh "mv" st.2)), st'), m')) = _
    rw [capture h (st.1, st.2 + 1) memo]
    rfl
  cases a <;> try exact capture_run (by trivial)
  rename_i x
  simp only [abiMemBytesWith, pure_bind]
  dsimp only [nctx, get, getThe, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
    MonadStateOf.get, ReaderT.bind, StateT.bind, bind, ReaderT.pure, StateT.pure,
    pure, StateT.get, Except.bind, Except.pure]
  cases hs : synth C (ECtx.toNCtx st.1) (.name x) with
  | error err =>
    exact capture_run (by simp only [hashBytesNeedsCapture, hs])
  | ok v =>
    cases v <;> first
      | exact capture_run (by simp only [hashBytesNeedsCapture, hs])
      | rfl


/-- The production hash helper with the knot's actual callback record. -/
abbrev hashWithKnot (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (f : String) (args : List RawExpr) : ElabM (SProg C × RawExpr) :=
  hoistHashWith C (callBodyRec C k).hoist (callBodyRec C k).abiMemBytes
    (callBodyRec C k).elabStmtsP f args

/-- Unary hashes use the actual structural trace, subsequent bytes capture,
and fresh result declaration. Refusals retain the complete run result. -/
theorem hashUnary_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : DecodeKnot C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (f : String) (a : RawExpr) (hf : f ≠ "ecrecover")
    (h_hoist_decrease : ∀ site,
      DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) level)
    (h_bytes_decrease : ∀ out stH memoH,
      (callBodyRec C k).hoist a sc st memo = .ok ((out, stH), memoH) →
      hashBytesNeedsCapture C out.2 stH →
      WellFoundedRelation.rel (μ (.stmt (.declMemory (.named "bytes")
        (toString (Var.fresh "mv" stH.2)) (some out.2))) sc) level)
    (h_result_decrease : ∀ out stH memoH,
      (callBodyRec C k).hoist a sc st memo = .ok ((out, stH), memoH) →
      ∀ bytes stB memoB,
      abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH =
        .ok ((bytes, stB), memoB) →
      WellFoundedRelation.rel (μ (.stmt (.decl
        (.named (if f == "ripemd160" then "bytes20" else "bytes32"))
        (toString (Var.fresh "se" stB.2))
        (some (.field (.name bytes.2) (hashMember ((HashKind.ofName? f).getD .keccak)))))) sc) level) :
    hashWithKnot C (ElabV2.cut μ level k) f [a] sc st memo =
      hashWithKnot C k f [a] sc st memo := by
  unfold hashWithKnot
  have he : (f == "ecrecover") = false := by simpa only [beq_eq_false_iff_ne] using hf
  simp only [hoistHashWith, he, Bool.false_eq_true, ↓reduceIte, pure_bind]
  let pipeline (j : DecodeKnot C) :
      Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo) := (do
    let ((out, stH), memoH) ← (callBodyRec C j).hoist a sc st memo
    let ((bytes, stB), memoB) ← abiMemBytesWith C (fun s => j (.stmt s)) out.2 sc stH memoH
    let ((R, stR), memoR) ← elabStmtsPWith C (fun s => j (.stmt s))
      [.decl (.named (if f == "ripemd160" then "bytes20" else "bytes32"))
        (toString (Var.fresh "se" stB.2))
        (some (.field (.name bytes.2) (hashMember ((HashKind.ofName? f).getD .keccak))))]
      sc (stB.1, stB.2 + 1) memoB
    pure (((out.1 ++ bytes.1 ++ R, .name (toString (Var.fresh "se" stB.2))), stR), memoR))
  change pipeline (ElabV2.cut μ level k) = pipeline k
  dsimp only [pipeline]
  rw [hashHoist_cut_run C μ level k a sc st memo h_hoist_decrease]
  cases hh : (callBodyRec C k).hoist a sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨out, stH⟩, memoH⟩
    simp only [bind, Except.bind]
    rw [hashBytes_cut_run C μ level k sc stH memoH out.2
      (h_bytes_decrease out stH memoH hh)]
    cases hb : abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨bytes, stB⟩, memoB⟩
      dsimp only
      have hs := elabStmtsPWith_agree C
        (fun s => ElabV2.cut μ level k (.stmt s)) (fun s => k (.stmt s)) sc
        [.decl (.named (if f == "ripemd160" then "bytes20" else "bytes32"))
          (toString (Var.fresh "se" stB.2))
          (some (.field (.name bytes.2) (hashMember ((HashKind.ofName? f).getD .keccak))))]
        (fun s hm st' memo' => by
          simp only [List.mem_singleton] at hm
          subst s
          simp only [ElabV2.cut, if_pos (h_result_decrease out stH memoH hh
            bytes stB memoB hb)]
          rfl)
      rw [hs (stB.1, stB.2 + 1) memoB]

/-- Four-argument ecrecover: only the transformed ABI request, the reached
byte capture and the reached result declaration must decrease. Each later
premise is guarded by the actual previous successful run, at its returned
state and memo. No independent argument requests are made. -/
theorem hashEcrecover_cut_run (μ : ElabV2.Call → ElabScope → α) (level : α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a b c d : RawExpr)
    (h_encode_decrease : WellFoundedRelation.rel
      (μ (.hoist (.call "abi.encode" [a,b,c,d])) sc) level)
    (h_bytes_decrease : ∀ out stH memoH,
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo = .ok ((out, stH), memoH) →
      hashBytesNeedsCapture C out.2 stH →
      WellFoundedRelation.rel (μ (.stmt (.declMemory (.named "bytes")
        (toString (Var.fresh "mv" stH.2)) (some out.2))) sc) level)
    (h_result_decrease : ∀ out stH memoH,
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo = .ok ((out, stH), memoH) →
      ∀ bytes stB memoB,
      abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH =
        .ok ((bytes, stB), memoB) →
      WellFoundedRelation.rel (μ (.stmt (.decl (.named "address")
        (toString (Var.fresh "se" stB.2))
        (some (.field (.name bytes.2) (hashMember .ecrecover))))) sc) level) :
    hashWithKnot C (ElabV2.cut μ level k) "ecrecover" [a,b,c,d] sc st memo =
      hashWithKnot C k "ecrecover" [a,b,c,d] sc st memo := by
  change hoistHashWith C (hoistWithCallbacks C _ _ _) (abiMemBytesWith C _)
    (elabStmtsPWith C _) "ecrecover" [a,b,c,d] sc st memo =
      hoistHashWith C (hoistWithCallbacks C _ _ _) (abiMemBytesWith C _)
        (elabStmtsPWith C _) "ecrecover" [a,b,c,d] sc st memo
  simp only [hoistHashWith, BEq.rfl, ↓reduceIte, hoistWithCallbacks,
    ElabHoist.namedStructural_call]
  let pipeline (j : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) :
      Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo) := (do
    let ((out, stH), memoH) ← j
      (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo
    let ((bytes, stB), memoB) ← abiMemBytesWith C
      (fun s => j (.stmt s)) out.2 sc stH memoH
    let ((R, stR), memoR) ← elabStmtsPWith C
      (fun s => j (.stmt s))
      [.decl (.named "address") (toString (Var.fresh "se" stB.2))
        (some (.field (.name bytes.2) (hashMember .ecrecover)))]
      sc (stB.1, stB.2 + 1) memoB
    pure (((out.1 ++ bytes.1 ++ R, .name (toString (Var.fresh "se" stB.2))), stR), memoR))
  change pipeline (ElabV2.cut μ level k) = pipeline k
  dsimp only [pipeline]
  rw [show ElabV2.cut μ level k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo =
      k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo from
    by simp only [ElabV2.cut, if_pos h_encode_decrease]; rfl]
  cases hh : k (.hoist (.call "abi.encode" [a,b,c,d])) sc st memo with
  | error err => rfl
  | ok v =>
    rcases v with ⟨⟨out, stH⟩, memoH⟩
    simp only [bind, Except.bind]
    rw [hashBytes_cut_run C μ level k sc stH memoH out.2
      (h_bytes_decrease out stH memoH hh)]
    cases hb : abiMemBytesWith C (fun s => k (.stmt s)) out.2 sc stH memoH with
    | error err => rfl
    | ok v =>
      rcases v with ⟨⟨bytes, stB⟩, memoB⟩
      dsimp only
      have hs := elabStmtsPWith_agree C
        (fun s => ElabV2.cut μ level k (.stmt s)) (fun s => k (.stmt s)) sc
        [.decl (.named "address") (toString (Var.fresh "se" stB.2))
          (some (.field (.name bytes.2) (hashMember .ecrecover)))]
        (fun s hm st' memo' => by
          simp only [List.mem_singleton] at hm
          subst s
          simp only [ElabV2.cut, if_pos (h_result_decrease out stH memoH hh
            bytes stB memoB hb)]
          rfl)
      rw [hs (stB.1, stB.2 + 1) memoB]



end Solidity.ElabAgree
