import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.Stmt

/-!
# Internal scalar-dispatch callback agreement

The internal Call obligation extracted from `w1t-knot-stable`, at
`92c3c2b25427f69cc3e4764e01dcf73d7486d079`. This helper retains that
parent's provenance and aggregate budget. External dispatch and the parent's
rank decreases remain obligations of Call; this is not `elabKernelTotal`.
-/

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- The actual candidate prefix of scalar dispatch, including its refusal.
The order and source indices are those of `C.funs.zipIdx`. -/
def internalDispatchCandidates (sc : ElabScope) (h ty : String) :
    ElabM (List (String × Nat)) := do
  let scope := sc.funs
  let taken := fnTaken C
  let mut cands : List (String × Nat) := []
  for ((g, d), i) in C.funs.zipIdx do
    if fnInternal C g && FunDecl.sigTy? C d == some ty && fnReachable C g then
      if scope.any (·.1 == g) then cands := cands ++ [(g, i + 1)]
      else if taken.contains g then
        throw s!"{h}(…) may call {g}, which is not declared before this function: \
          declare the functions of type {ty} first"
  pure cands

omit [FreshNames] in
/-- Changing the reader preserves agreement at the reader actually used. -/
theorem internalDispatch_reader_agree {α : Type} (sc : ElabScope)
    (f : ElabScope → ElabScope) (x y : ElabM α)
    (h : Agree (f sc) x y) : Agree sc (withReader f x) (withReader f y) := h

/-- A generated singleton call is elaborated as a branch, with its saved
context restored and its fresh counter and memo effects retained. -/
theorem internalDispatch_scope_agree
    (stmt stmt' : RawStmt → ElabM (SProg C)) (sc : ElabScope)
    (Γ : NCtx) (s : RawStmt)
    (h : Agree { sc with top := false } (stmt s) (stmt' s)) :
    Agree sc (elabScopeWith C (elabBranchWith C stmt) Γ [s])
      (elabScopeWith C (elabBranchWith C stmt') Γ [s]) := by
  unfold elabScopeWith
  apply agree_bind
  · unfold elabBranchWith
    agree_run
    apply internalDispatch_reader_agree
    apply elabStmtsPWith_agree
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact h
  · intro _ _
    exact agree_refl _ _

/-- The shared successful prefix, through the optional result declaration.
Its output witnesses that validation, candidate selection and captures all
succeeded in the same execution. -/
def internalDispatchPrefix (h ty : String) (ps rs : List String)
    (args : List RawExpr) (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool) :
    ElabM (List (String × Nat) × List RawStmt × RawExpr × List RawExpr × ECtx) := do
  unless ps.length == args.length do
    throw s!"{h} takes {ps.length} arguments, not {args.length}"
  if let some c := (ps.filter fun c => (fnRefElem? C c).isNone &&
      (fnRefStruct? C c).isNone) ++ rs |>.find? fun c => (fnCompTy? C c).isNone then
    throw s!"{h}(…): a function type with a {c} parameter or return is not modelled \
      (docs/semantic-gaps.md, \"Function types\")"
  let cands ← internalDispatchCandidates C (← read) h ty
  let (pre, tag, as) ← dispatchCaptures C (.name h) ty ps args
  let (Γ0, _) ← get
  if resNew then
    if let some (x, p) := res then declare C (toString x) (.val p resW)
  pure (cands, pre, tag, as, Γ0)

/-- The remainder of internal dispatch, with exactly the generated calls,
reader scope, fallback, and context restoration of `fnDispatchWith`. -/
def internalDispatchFinish (stmt : RawStmt → ElabM (SProg C))
    (res : Option (Var × PrimTy))
    (out : List (String × Nat) × List RawStmt × RawExpr × List RawExpr × ECtx) :
    ElabM (SProg C) := do
  let (cands, pre, tag, as, Γ0) := out
  let call (g : String) : RawStmt := match res with
    | some (x, _) => .assign (.name (toString x)) (.call g as)
    | none => .call (.name g) as
  let P ← withReader (fun sc => { sc with top := false }) do
    let P ← elabStmtsPWith C stmt pre
    let Γ ← nctx
    let fail : Stmt C Γ.ctx Γ.ctx :=
      if (← read).selfFrame || (← read).retainFailureData then
        .revertData [.bytes (Semantics.encodePanic 0x51)] else .revert
    let mut arms : List (DispatchArm C Γ.ctx) := []
    for (g, t) in cands do
      let c ← checkIn C Γ .bool (.binop .eqB tag (.num t))
      let body ← elabScopeWith C (elabBranchWith C stmt) Γ [call g]
      arms := arms ++ [{ cond := c, body := body.2 }]
    pure (P ++ [.of Γ (DispatchArm.chain arms fail)])
  modify fun (_, k) => (Γ0, k)
  pure P

omit [FreshNames] in
private theorem dispatch_bind_ite {α β : Type} (p : Prop) [Decidable p]
    (x y : ElabM α) (f : α → ElabM β) :
    ((if p then x else y) >>= f) = (if p then x >>= f else y >>= f) := by
  split <;> rfl

/-- The factorisation is an equation of computations, including failing
prefixes, not an assumption about the dispatch's result. -/
theorem fnDispatchWith_internal_factor
    (stmt : RawStmt → ElabM (SProg C))
    (callRet : (f : String) → (args : List RawExpr) →
      (res : Option (Var × PrimTy)) → (resW : Nat) →
      (targets ctor resNew selfFrame : Bool) →
      ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)))
    (h ty : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool)
    (ps rs : List String) (hparts : fnParts? ty = some (ps, rs, false)) :
    fnDispatchWith C (panicProducerWithCallbacks C stmt callRet) h ty args res resW resNew =
      (internalDispatchPrefix C h ty ps rs args res resW resNew >>=
        internalDispatchFinish C stmt res) := by
  unfold fnDispatchWith internalDispatchPrefix internalDispatchCandidates
  simp only [hparts, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
    dispatch_bind_ite]
  split
  · split
    · simp only [*]
      rfl
    · simp only [*]
      cases resNew <;> cases res <;>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
          internalDispatchFinish, panicProducerWithCallbacks]
  · rfl

/-- Exact whole-run agreement of the internal scalar-dispatch branch.
Only emitted captures and generated candidate calls need callback equations.
Each continuation obligation is guarded by successful prefix outputs; errors,
including validation, declaration and reachability refusals, need no callback
agreement after the failing stage. -/
theorem fnDispatchWith_internal_agree
    (stmt stmt' : RawStmt → ElabM (SProg C))
    (callRet callRet' : (f : String) → (args : List RawExpr) →
      (res : Option (Var × PrimTy)) → (resW : Nat) →
      (targets ctor resNew selfFrame : Bool) →
      ElabM (SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy)))
    (sc : ElabScope) (h ty : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (resNew : Bool)
    (ps rs : List String) (hparts : fnParts? ty = some (ps, rs, false))
    (hpre : ∀ cands pre tag as Γ0,
      Out sc (internalDispatchPrefix C h ty ps rs args res resW resNew)
        (cands, pre, tag, as, Γ0) →
      ∀ s ∈ pre, Agree { sc with top := false } (stmt s) (stmt' s))
    (hcall : ∀ cands pre tag as Γ0 P Γ g t,
      Out sc (internalDispatchPrefix C h ty ps rs args res resW resNew)
        (cands, pre, tag, as, Γ0) →
      Out { sc with top := false } (elabStmtsPWith C stmt pre) P →
      Out { sc with top := false } nctx Γ →
      (g, t) ∈ cands →
      ∀ c, Out { sc with top := false }
        (checkIn C Γ .bool (.binop .eqB tag (.num t))) c →
      Agree { sc with top := false }
        (stmt (match res with
          | some (x, _) => .assign (.name (toString x)) (.call g as)
          | none => .call (.name g) as))
        (stmt' (match res with
          | some (x, _) => .assign (.name (toString x)) (.call g as)
          | none => .call (.name g) as))) :
    Agree sc
      (fnDispatchWith C (panicProducerWithCallbacks C stmt callRet)
        h ty args res resW resNew)
      (fnDispatchWith C (panicProducerWithCallbacks C stmt' callRet')
        h ty args res resW resNew) := by
  have hf : Agree sc
      (internalDispatchPrefix C h ty ps rs args res resW resNew >>=
        internalDispatchFinish C stmt res)
      (internalDispatchPrefix C h ty ps rs args res resW resNew >>=
        internalDispatchFinish C stmt' res) := by
    apply agree_bind (agree_refl _ _)
    rintro ⟨cands, pre, tag, as, Γ0⟩ hout
    unfold internalDispatchFinish
    agree_run
    apply internalDispatch_reader_agree
    agree_run
    · exact elabStmtsPWith_agree C stmt stmt' _ pre (hpre _ _ _ _ _ hout)
    · apply internalDispatch_scope_agree
      cases res with
      | none => exact hcall _ _ _ _ _ _ _ _ _ hout ‹_› ‹_› ‹_› _ ‹_›
      | some r =>
        rcases r with ⟨x, p⟩
        exact hcall _ _ _ _ _ _ _ _ _ hout ‹_› ‹_› ‹_› _ ‹_›
  rw [fnDispatchWith_internal_factor C stmt callRet h ty args res resW resNew ps rs hparts,
    fnDispatchWith_internal_factor C stmt' callRet' h ty args res resW resNew ps rs hparts]
  exact hf

end Solidity.ElabAgree
