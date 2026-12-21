import Solidity.Correctness.Elab.CallMemoryDispatch
import Solidity.Correctness.Elab.CallValueCongruence
import Solidity.Correctness.Elab.CallInternalDispatch
import Solidity.Correctness.Elab.CallExternalDispatch
import Solidity.Syntax.Elab.KnotV2

/-! Dispatch cuts at reached callback sites. All success guards retain both
state layers, so a failed callback imposes no obligation on later callbacks. -/
namespace Solidity.ElabAgree.CallDispatchConditional
open Semantics ElabV2
variable (C : Contract) [FreshNames]

/-- The recursive record in `knotF`, before choosing its entry. -/
abbrev rec (k : Knot Call (Call.Res C)) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C
      (hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          k (.callRet f args res w targets ctor resNew selfFrame)))
      (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))
    (panicProducerWithCallbacks C (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))

-- Keep record projection and factorization proofs from unfolding production parsers.
attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnCompTy?
  fnInternal FunDecl.sigTy? fnReachable fnTaken dispatchCaptures freshCapture
  fnMemoryDispatchWith memoryDispatchPrefix fnDispatchWith extDispatchWith
  callValueWith callValueSelect internalDispatchPrefix extDispatchPrefix

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

omit [FreshNames] in
/-- A strict decrease at the actual reader is enough for the complete callback. -/
theorem callback_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (i : Call) (sc : ElabScope)
    (decrease : WellFoundedRelation.rel (μ i sc) a) :
    Agree sc (k i) (cut μ a k i) := by
  intro st memo
  simp only [cut, if_pos decrease]
  rfl

/-- Successful execution, including the complete outgoing state. -/
def Returned {β : Type} (x : ElabM β) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (v : β)
    (st' : ECtx × Nat) (memo' : CallMemo) : Prop :=
  x sc st memo = .ok ((v, st'), memo')

omit [FreshNames] in
/-- Pointwise bind congruence: the continuation is needed at its reached state. -/
theorem bind_at {β γ : Type} {x y : ElabM β} {f g : β → ElabM γ}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    (hx : x sc st memo = y sc st memo)
    (hf : ∀ v st' memo', Returned x sc st memo v st' memo' →
      f v sc st' memo' = g v sc st' memo') :
    (x >>= f) sc st memo = (y >>= g) sc st memo := by
  change (do let ((v, s), m) ← x sc st memo; f v sc s m) =
    (do let ((v, s), m) ← y sc st memo; g v sc s m)
  rw [← hx]
  cases hr : x sc st memo with
  | error e => rfl
  | ok v =>
    rcases v with ⟨⟨v, s⟩, m⟩
    exact hf v s m hr

omit [FreshNames] in
/-- Reader-only stages preserve the exact state used by the continuation. -/
theorem read_at {β : Type} {f g : ElabScope → ElabM β}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    (h : f sc sc st memo = g sc sc st memo) :
    (read >>= f) sc st memo = (read >>= g) sc st memo := h

omit [FreshNames] in
theorem reader_at {β : Type} (u : ElabScope → ElabScope) {x y : ElabM β}
    {sc : ElabScope} {st : ECtx × Nat} {memo : CallMemo}
    (h : x (u sc) st memo = y (u sc) st memo) :
    withReader u x sc st memo = withReader u y sc st memo := h

/-- Only the executed prefix of a generated statement list needs decreases. -/
def StatementsDecrease (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) :
    List RawStmt → ECtx × Nat → CallMemo → Prop
  | [], _, _ => True
  | s :: ss, st, memo =>
    WellFoundedRelation.rel (μ (.stmt s) sc) a ∧
      ∀ P st' memo', Returned (k (.stmt s)) sc st memo P st' memo' →
        StatementsDecrease μ a k sc ss st' memo'

omit [FreshNames] in
/-- Refusal stops the list: later statements need neither decreases nor equality. -/
theorem statements_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (memo : CallMemo)
    (decreases : StatementsDecrease C μ a k sc ss st memo) :
    elabStmtsPWith C (fun s => k (.stmt s)) ss sc st memo =
      elabStmtsPWith C (fun s => cut μ a k (.stmt s)) ss sc st memo := by
  induction ss generalizing st memo with
  | nil => rfl
  | cons s ss ih =>
    apply bind_at (callback_cut C μ a k (.stmt s) sc decreases.1 st memo)
    intro P st' memo' hr
    apply bind_at (ih st' memo' (decreases.2 P st' memo' hr))
    intro Q st'' memo'' _
    rfl

omit [FreshNames] in
/-- Branch restoration preserves the original context and the final counter/memo. -/
theorem branch_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (ss : List RawStmt)
    (st : ECtx × Nat) (memo : CallMemo)
    (decreases : StatementsDecrease C μ a k { sc with top := false } ss st memo) :
    elabBranchWith C (fun s => k (.stmt s)) ss sc st memo =
      elabBranchWith C (fun s => cut μ a k (.stmt s)) ss sc st memo := by
  unfold elabBranchWith
  apply bind_at rfl
  intro state st' memo' hr
  have he : state = st ∧ st' = st ∧ memo' = memo := by
    cases hr
    exact ⟨rfl, rfl, rfl⟩
  rcases he with ⟨rfl, rfl, rfl⟩
  rcases st' with ⟨Γ, n⟩
  apply bind_at (reader_at (sc := sc) (fun sc => { sc with top := false })
    (statements_cut C μ a k _ ss _ _ decreases))
  intro P st' memo' _
  rfl

/-- Memory dispatch reaches its second block only after the first succeeds. -/
def MemoryDecrease (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h : RawExpr) (ty : String)
    (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ d st₁ m₁, Returned (memoryDispatchPrefix C h ty args) sc st memo d st₁ m₁ →
    StatementsDecrease C μ a k sc (d.pre ++ [.declMemory d.dstTy d.dst none]) st₁ m₁ ∧
      ∀ P st₂ m₂, Returned (elabStmtsPWith C (fun s => k (.stmt s))
        (d.pre ++ [.declMemory d.dstTy d.dst none])) sc st₁ m₁ P st₂ m₂ →
        StatementsDecrease C μ a k sc [d.dispatch sc] st₂ m₂

/-- The actual memory field, retaining prefix refusals and final state. -/
theorem memory_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h : RawExpr) (ty : String)
    (args : List RawExpr) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : MemoryDecrease C μ a k sc h ty args st memo) :
    (rec C k).fnMemoryDispatch h ty args sc st memo =
      (rec C (cut μ a k)).fnMemoryDispatch h ty args sc st memo := by
  change fnMemoryDispatchWith C _ h ty args sc st memo =
    fnMemoryDispatchWith C _ h ty args sc st memo
  rw [fnMemoryDispatchWith_prefix, fnMemoryDispatchWith_prefix]
  apply bind_at rfl
  intro d st₁ m₁ hd
  have ds := decreases d st₁ m₁ hd
  apply bind_at (statements_cut C μ a k sc _ st₁ m₁ ds.1)
  intro P st₂ m₂ hP
  apply read_at
  apply bind_at (statements_cut C μ a k sc _ st₂ m₂ (ds.2 P st₂ m₂ hP))
  intro Q st₃ m₃ _
  rfl

/-- Function-value selection uses only the chosen continuation. -/
def ValueDecrease (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ out st₁ m₁, Returned (callValueSelect C h args res w resNew) sc st memo out st₁ m₁ →
    match out with
    | .inl g => WellFoundedRelation.rel
        (μ (.callRet g args res w false false resNew false) sc) a
    | .inr (ss, _) => StatementsDecrease C μ a k { sc with top := false } ss st₁ m₁

/-- Captures, named calls and branch context restoration follow production. -/
theorem value_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool)
    (st : ECtx × Nat) (memo : CallMemo)
    (decreases : ValueDecrease C μ a k sc h args res w resNew st memo) :
    (rec C k).callValue h args res w resNew sc st memo =
      (rec C (cut μ a k)).callValue h args res w resNew sc st memo := by
  change callValueWith C _ _ h args res w resNew sc st memo =
    callValueWith C _ _ h args res w resNew sc st memo
  rw [callValueWith_eq_select, callValueWith_eq_select]
  apply bind_at rfl
  intro out st₁ m₁ ho
  have ds := decreases out st₁ m₁ ho
  cases out with
  | inl g =>
    apply bind_at (callback_cut C μ a k _ sc ds st₁ m₁)
    intro P st₂ m₂ _
    rfl
  | inr out =>
    rcases out with ⟨ss, Γ⟩
    apply bind_at (branch_cut C μ a k sc ss st₁ m₁ ds)
    intro P st₂ m₂ _
    rfl

/-- External dispatch invokes the generated branch after its complete prefix. -/
def ExternalDecrease (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h ty : String)
    (ps rs : List String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (resNew : Bool) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ pre disp Γ st₁ m₁,
    Returned (extDispatchPrefix C h ty ps rs args res w resNew)
      sc st memo (pre, disp, Γ) st₁ m₁ →
    StatementsDecrease C μ a k { sc with top := false } (pre ++ disp) st₁ m₁

/-- External candidate order, failure policy, capture and declaration are shared. -/
theorem external_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h ty : String)
    (ps rs : List String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (resNew : Bool) (st : ECtx × Nat) (memo : CallMemo)
    (parts : fnParts? ty = some (ps, rs, true))
    (decreases : ExternalDecrease C μ a k sc h ty ps rs args res w resNew st memo) :
    (rec C k).fnDispatch h ty args res w resNew sc st memo =
      (rec C (cut μ a k)).fnDispatch h ty args res w resNew sc st memo := by
  change fnDispatchWith C _ h ty args res w resNew sc st memo =
    fnDispatchWith C _ h ty args res w resNew sc st memo
  rw [fnDispatchWith_external_eq C _ h ty ps rs args res w resNew parts,
    fnDispatchWith_external_eq C _ h ty ps rs args res w resNew parts]
  change extDispatchWith C _ h ty ps rs args res w resNew sc st memo =
    extDispatchWith C _ h ty ps rs args res w resNew sc st memo
  rw [extDispatchWith_prefix, extDispatchWith_prefix]
  apply bind_at rfl
  rintro ⟨pre, disp, Γ⟩ st₁ m₁ ho
  apply bind_at (branch_cut C μ a k sc _ st₁ m₁ (decreases pre disp Γ st₁ m₁ ho))
  intro P st₂ m₂ _
  rfl

/-- A loop needs its next site's condition only after a successful yield. -/
def LoopGuard {β γ : Type} (step : β → γ → ElabM (ForInStep γ))
    (site : β → γ → ECtx × Nat → CallMemo → Prop) (sc : ElabScope) :
    List β → γ → ECtx × Nat → CallMemo → Prop
  | [], _, _, _ => True
  | b :: bs, acc, st, memo => site b acc st memo ∧
      ∀ acc' st' memo', Returned (step b acc) sc st memo (.yield acc') st' memo' →
        LoopGuard step site sc bs acc' st' memo'

omit [FreshNames] in
/-- The state-sensitive counterpart of `agree_forIn`. -/
theorem loop_at {β γ : Type} (step step' : β → γ → ElabM (ForInStep γ))
    (site : β → γ → ECtx × Nat → CallMemo → Prop) (sc : ElabScope)
    (eqSite : ∀ b acc st memo, site b acc st memo →
      step b acc sc st memo = step' b acc sc st memo)
    (bs : List β) (acc : γ) (st : ECtx × Nat) (memo : CallMemo)
    (guard : LoopGuard step site sc bs acc st memo) :
    forIn bs acc step sc st memo = forIn bs acc step' sc st memo := by
  induction bs generalizing acc st memo with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.forIn_cons]
    apply bind_at (eqSite b acc st memo guard.1)
    intro out st' memo' hr
    cases out with
    | done acc' => rfl
    | yield acc' => exact ih acc' st' memo' (guard.2 acc' st' memo' hr)

/-- The singleton emitted for each internal candidate. -/
def candidateCall (res : Option (Var × PrimTy)) (args : List RawExpr) (g : String) : RawStmt :=
  match res with
  | some (x, _) => .assign (.name (toString x)) (.call g args)
  | none => .call (.name g) args

/-- One production internal candidate, including its type check and block chain. -/
def candidateStep (k : Knot Call (Call.Res C)) (Γ : NCtx) (tag : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (cand : String × Nat)
    (arms : List (DispatchArm C Γ.ctx)) : ElabM (ForInStep (List (DispatchArm C Γ.ctx))) := do
  let c ← checkIn C Γ .bool (.binop .eqB tag (.num cand.2))
  let body ← elabScopeWith C (elabBranchWith C (fun s => k (.stmt s))) Γ
    [candidateCall res args cand.1]
  pure (.yield (arms ++ [{ cond := c, body := body.2 }]))

/-- The candidate callback is reached only if its own condition check succeeds. -/
def CandidateDecrease (μ : Call → ElabScope → α) (a : α) (sc : ElabScope)
    (Γ : NCtx) (tag : RawExpr) (args : List RawExpr) (res : Option (Var × PrimTy))
    (cand : String × Nat) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ c st' memo', Returned (checkIn C Γ .bool (.binop .eqB tag (.num cand.2)))
    sc st memo c st' memo' →
    WellFoundedRelation.rel (μ (.stmt (candidateCall res args cand.1))
      { sc with top := false }) a

theorem candidate_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (Γ : NCtx) (tag : RawExpr)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (cand : String × Nat)
    (arms : List (DispatchArm C Γ.ctx)) (st : ECtx × Nat) (memo : CallMemo)
    (decrease : CandidateDecrease C μ a sc Γ tag args res cand st memo) :
    candidateStep C k Γ tag args res cand arms sc st memo =
      candidateStep C (cut μ a k) Γ tag args res cand arms sc st memo := by
  unfold candidateStep
  apply bind_at rfl
  intro c st' memo' hc
  refine bind_at ?_ ?_
  · unfold elabScopeWith
    apply bind_at (branch_cut C μ a k sc [candidateCall res args cand.1] st' memo'
      ⟨decrease c st' memo' hc, fun _ _ _ _ => True.intro⟩)
    intro P st'' memo'' _
    rfl
  · intro body st'' memo'' _
    rfl

/-- Captures and candidates are guarded by one connected execution, in order. -/
def InternalDecrease (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h ty : String)
    (ps rs : List String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (resNew : Bool) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∀ cands pre tag as Γ₀ st₁ m₁,
    Returned (internalDispatchPrefix C h ty ps rs args res w resNew)
      sc st memo (cands, pre, tag, as, Γ₀) st₁ m₁ →
    StatementsDecrease C μ a k { sc with top := false } pre st₁ m₁ ∧
      ∀ P st₂ m₂, Returned (elabStmtsPWith C (fun s => k (.stmt s)) pre)
        { sc with top := false } st₁ m₁ P st₂ m₂ →
      ∀ Γ st₃ m₃, Returned nctx { sc with top := false } st₂ m₂ Γ st₃ m₃ →
        LoopGuard (candidateStep C k Γ tag as res)
          (fun cand _ => CandidateDecrease C μ a { sc with top := false } Γ tag as res cand)
          { sc with top := false } cands [] st₃ m₃

/-- Internal scalar dispatch preserves failure at every preceding stage. -/
theorem internal_cut (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (h ty : String)
    (ps rs : List String) (args : List RawExpr) (res : Option (Var × PrimTy))
    (w : Nat) (resNew : Bool) (st : ECtx × Nat) (memo : CallMemo)
    (parts : fnParts? ty = some (ps, rs, false))
    (decreases : InternalDecrease C μ a k sc h ty ps rs args res w resNew st memo) :
    (rec C k).fnDispatch h ty args res w resNew sc st memo =
      (rec C (cut μ a k)).fnDispatch h ty args res w resNew sc st memo := by
  change fnDispatchWith C _ h ty args res w resNew sc st memo =
    fnDispatchWith C _ h ty args res w resNew sc st memo
  rw [fnDispatchWith_internal_factor C _ _ h ty args res w resNew ps rs parts,
    fnDispatchWith_internal_factor C _ _ h ty args res w resNew ps rs parts]
  apply bind_at rfl
  rintro ⟨cands, pre, tag, as, Γ₀⟩ st₁ m₁ ho
  have ds := decreases cands pre tag as Γ₀ st₁ m₁ ho
  unfold internalDispatchFinish
  refine bind_at ?_ ?_
  · apply reader_at (fun sc => { sc with top := false })
    apply bind_at (statements_cut C μ a k _ pre st₁ m₁ ds.1)
    intro P st₂ m₂ hP
    apply bind_at rfl
    intro Γ st₃ m₃ hΓ
    apply read_at
    apply read_at
    apply bind_at (loop_at _ _ _ _
      (fun cand arms st memo hd => candidate_cut C μ a k _ Γ tag as res cand arms st memo hd)
      cands [] st₃ m₃ (ds.2 P st₂ m₂ hP Γ st₃ m₃ hΓ))
    intro arms st₄ m₄ _
    rfl
  · intro P st₂ m₂ _
    rfl

/-- Named decreases for the actual parent call's dispatch invocations. Each
condition is operational, never an agreement premise or whole-call stability. -/
structure DispatchDecreases (μ : Call → ElabScope → α) (a : α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (resNew : Bool) : Prop where
  memory : ∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
    ∀ st memo, MemoryDecrease C μ a k sc h ty as st memo
  value : ∀ h as, args = h :: as →
    ∀ st memo, ValueDecrease C μ a k sc h as res w resNew st memo
  internal : ∀ ty ps rs, fnParts? ty = some (ps, rs, false) →
    ∀ st memo, InternalDecrease C μ a k sc f ty ps rs args res w resNew st memo
  external : ∀ ty ps rs, fnParts? ty = some (ps, rs, true) →
    ∀ st memo, ExternalDecrease C μ a k sc f ty ps rs args res w resNew st memo

/-- The three dispatch premises of `elabCallRetCore_agree`, for an arbitrary
well-founded measure and knot, at the actual parent call. `Agree` quantifies
the entire initial context/counter and memo, and equality includes both final
state layers and refusal. Body agreement and the final Stable proof remain
separate obligations; this theorem does not impose decreases after refusal. -/
theorem dispatch_premises_cut (μ : Call → ElabScope → α)
    (k : Knot Call (Call.Res C)) (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor resNew selfFrame : Bool)
    (decreases : DispatchDecreases C μ
      (μ (.callRet f args res w targets ctor resNew selfFrame) sc)
      k sc f args res w resNew) :
    let full := rec C k
    let truncated := rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k)
    (∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
      Agree sc (full.fnMemoryDispatch h ty as) (truncated.fnMemoryDispatch h ty as)) ∧
    (∀ h as, args = h :: as →
      Agree sc (full.callValue h as res w resNew) (truncated.callValue h as res w resNew)) ∧
    (∀ ty, Agree sc (full.fnDispatch f ty args res w resNew)
      (truncated.fnDispatch f ty args res w resNew)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h ty as he st memo
    exact memory_cut C μ _ k sc h ty as st memo (decreases.memory h ty as he st memo)
  · intro h as he st memo
    exact value_cut C μ _ k sc h as res w resNew st memo (decreases.value h as he st memo)
  · intro ty st memo
    cases parts : fnParts? ty with
    | none =>
      change fnDispatchWith C _ f ty args res w resNew sc st memo =
        fnDispatchWith C _ f ty args res w resNew sc st memo
      unfold fnDispatchWith
      rw [parts]
    | some out =>
      rcases out with ⟨ps, rs, external⟩
      cases external with
      | false =>
        exact internal_cut C μ _ k sc f ty ps rs args res w resNew st memo parts
          (decreases.internal ty ps rs parts st memo)
      | true =>
        exact external_cut C μ _ k sc f ty ps rs args res w resNew st memo parts
          (decreases.external ty ps rs parts st memo)

end Solidity.ElabAgree.CallDispatchConditional
