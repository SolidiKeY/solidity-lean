import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Value
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Preparation
import Solidity.Correctness.Elab.KnotStable.CallDecreases.Prefixes

/-! Binding what a call returns: the requests of the final arms of `T x = f(a);` at a value
type and of `l = f(a);`. A function value that returns a memory reference is dispatched
by a chain of tests on its tag. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof
open ElabKnotLaws.CallArm (memoryChain memoryPrefix_out)

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

omit [FreshNames] in
/-- Names are the images of strings. -/
theorem names_of {as : List RawExpr} (names : ∀ a ∈ as, ∃ x, a = .name x) :
    ∃ ys : List String, as = ys.map .name := by
  induction as with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨y, rfl⟩ := names a (by simp)
    obtain ⟨ys, rfl⟩ := ih fun b hb => names b (List.mem_cons_of_mem _ hb)
    exact ⟨y :: ys, rfl⟩

/-- A call for its value requests the callee's result only. -/
theorem elabCall_below (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat) (new : Bool) (sc st memo)
    (h : B ⟨.callRet f args res w false false new false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabCall f args res w new) sc st memo :=
  .bind (.call (.callRet f args res w false false new false) sc st memo h) fun _ _ _ _ => .const _ _ _ _

/-- The declaration final arm can request the result of a remaining outer call
when the declared type selects the value path. -/
theorem decl_final (T : RawTy) (x : String) (r : RawExpr) (sc st memo)
    (called : ∀ f args, r = .call f args → ∀ res w st memo, B ⟨.callRet f args res w false false true false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.decl T x (some r))) sc st memo := by
  cases h : isCall r with
  | false => exact declValue_final T x r h sc st memo
  | true =>
    cases r <;> cases h
    rename_i f args
    refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
    unfold elabStmt1With
    refine .bind (.const _ _ _ _) fun v _ _ _ => ?_
    split
    · refine .bind (.const _ _ _ _) fun _ _ _ _ => ?_
      exact .bind (elabCall_below _ _ _ _ _ _ _ _ (called _ _ rfl _ _ _ _)) fun _ _ _ _ => .const _ _ _ _
    · exact .const _ _ _ _

/-- Storing a callee's storage reference requests its result only. -/
theorem elabStorageCall_below (f : String) (args : List RawExpr) (T : RefTy) (bind) (sc st memo)
    (h : B ⟨.callRet f args none 256 false false false false, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStorageCall f args T bind) sc st memo :=
  .bind (.call (.callRet f args none 256 false false false false) sc st memo h) fun _ _ _ _ => .const _ _ _ _

section Memory
attribute [local irreducible] fnParts? fnRefElem? fnRefStruct? fnTyOfExpr fnTyOf? memOk elabTyW memoryDispatchPrefix

/-- Bounds for memory dispatch after its prefix succeeds. They cover the emitted
captures, destination declaration, and test chain, including the permitted
revert leaf in that chain. -/
theorem dispatch_below (h : RawExpr) (ty : String) (rest : List RawExpr) (sc st memo)
    (capture : ∀ T y e s, (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
      s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e), .declMemory T y none] →
        ∀ st memo, B ⟨.stmt s, sc, st, memo⟩)
    (tree : ∀ tag dst fail (ys : List String) cands, (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
      ys.length = rest.length → cands.length ≤ C.funs.length →
      (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))] →
        ∀ st memo, B ⟨.stmt (memoryChain tag dst (ys.map .name) fail cands), sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).fnMemoryDispatch h ty rest) sc st memo := by
  let rc (K : DecodeKnot C) := panicProducerWithCallbacks C (fun s => K (.stmt s))
    fun f args res w targets ctor resNew selfFrame => K (.callRet f args res w targets ctor resNew selfFrame)
  change Below C k B (fun K => fnMemoryDispatchWith C (rc K) h ty rest) sc st memo
  refine Below.transfer (fun K => by rw [fnMemoryDispatchWith_prefix C (rc K) h ty rest]) ?_
  refine .bind (.const _ _ _ _) fun d _ _ run => ?_
  obtain ⟨pre, tag, names, len, bound, declared⟩ := memoryPrefix_out C ⟨_, _, _, _, run⟩
    (fun e => e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) (.inl rfl) (fun _ ha => .inr (.inl ha)) (fun z => .inr (.inr ⟨z, rfl⟩))
  refine .bind (stmts_below _ sc _ _ fun s hs st memo => ?_) fun _ _ _ _ => .bind (.const _ _ _ _) fun sc' _ _ here => ?_
  · clear run
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, T, y, he, hs⟩ := pre s hs
      exact capture T y e s he (by rcases hs with hs | hs | hs <;> simp [hs]) _ _
    · cases List.mem_singleton.mp hs
      exact capture d.dstTy d.dst h _ (.inl rfl) (by simp) _ _
  · cases here
    refine .bind (stmts_below _ sc _ _ fun s hs st memo => ?_) fun _ _ _ _ => .const _ _ _ _
    cases List.mem_singleton.mp hs
    obtain ⟨ys, actuals⟩ := names_of names
    have low fail (one) := tree d.tag d.dst fail ys d.cands tag (by simpa [actuals] using len) bound declared one st memo
    unfold MemoryDispatchInput.dispatch
    rw [actuals]
    split
    · exact low _ (by simp)
    · exact low _ (by simp)

/-- The rest of a memory call: a known function value's dispatch, or the callee's result. -/
local macro "finish_mem " h:ident inner:term : tactic => `(tactic|
  repeat' first
    | exact .refused _ _ _ _ _
    | exact .const _ _ _ _
    | refine Below.bind ($inner _ _ _) fun _ _ _ _ => ?_
    | exact .bind (.call (.callRet _ _ none 256 false false false false) _ _ _ ($h _ _)) fun _ _ _ _ => .const _ _ _ _
    | refine Below.bind (Below.const _ _ _ _) fun _ _ _ _ => ?_
    | split)

/-- A callee's memory reference: a function value's dispatch, or the callee's result. -/
theorem elabMemCall_below (f : String) (args : List RawExpr) (T : RefTy) (bind) (sc st memo)
    (h : ∀ st memo, B ⟨.callRet f args none 256 false false false false, sc, st, memo⟩)
    (dispatch : ∀ h rest, HoistCallTailDecreases.Callee sc f args h rest → ∀ ty st memo,
      Below C k B (fun K => (callBodyRec C K).fnMemoryDispatch h ty rest) sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabMemCall f args T bind) sc st memo := by
  change Below C k B (fun K => elabMemCallWith C (panicProducerWithCallbacks C (fun s => K (.stmt s))
    fun f args res w targets ctor resNew selfFrame => K (.callRet f args res w targets ctor resNew selfFrame))
      f args T bind) sc st memo
  unfold elabMemCallWith
  refine .bind (.const _ _ _ _) fun sc' _ _ here => ?_
  cases here
  refine .ite (fun reserved => ?_) fun _ => ?_
  · cases args with
    | nil => exact .refused _ _ _ _ _
    | cons callee as =>
      refine .bind (.const _ _ _ _) fun Γ _ _ _ => .bind (.const _ _ _ _) fun y _ _ eq => ?_
      cases eq
      generalize fnTyOfExpr C Γ callee = found
      cases found <;> dsimp only [Option.map]
      · finish_mem h (dispatch _ _ (.inl ⟨by simpa using reserved, rfl⟩))
      · finish_mem h (dispatch _ _ (.inl ⟨by simpa using reserved, rfl⟩))
  · refine .ite (fun free => ?_) fun _ => ?_
    · refine .bind (.const _ _ _ _) fun Γ _ _ _ => .bind (.const _ _ _ _) fun y _ _ eq => ?_
      cases eq
      generalize fnTyOf? C Γ f = found
      cases found <;> dsimp only [Option.map]
      · finish_mem h (dispatch _ _ (.inr ⟨free, rfl, rfl⟩))
      · finish_mem h (dispatch _ _ (.inr ⟨free, rfl, rfl⟩))
    · refine .bind (.const _ _ _ _) fun y _ _ eq => ?_
      cases eq
      dsimp only
      finish_mem h (dispatch _ _ (.inr ⟨nofun, rfl, rfl⟩))

end Memory

/-- Sufficient callback bounds for assignment and reference result binding of
`f(as)`. The fields cover result calls with `resNew = false` at each specified
slot and width, and generated statements from memory dispatch. -/
structure CallBelow (C : Contract) (sc : ElabScope) (f : String) (as : List RawExpr) (P : Call → Prop) : Prop where
  result : ∀ res w, P (.callRet f as res w false false false false)
  capture : ∀ h rest, HoistCallTailDecreases.Callee sc f as h rest → ∀ T y e s,
    (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
      s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e), .declMemory T y none] → P (.stmt s)
  tree : ∀ h rest, HoistCallTailDecreases.Callee sc f as h rest → ∀ tag dst fail (ys : List String) cands,
    (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) → ys.length = rest.length → cands.length ≤ C.funs.length →
      (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
      fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))] →
        P (.stmt (memoryChain tag dst (ys.map .name) fail cands))

theorem CallBelow.memory {sc f as} (h : CallBelow C sc f as fun i => ∀ st memo, B ⟨i, sc, st, memo⟩) (T bind) (st memo) :
    Below C k B (fun K => (callBodyRec C K).elabMemCall f as T bind) sc st memo :=
  elabMemCall_below f as T bind sc st memo (h.result _ _) fun c rest callee ty _ _ =>
    dispatch_below c ty rest sc _ _ (h.capture c rest callee) (h.tree c rest callee)

/-- The final arm of `l = x++;` requests no knot callback. -/
theorem step_arm (l : RawExpr) (op : IncDec) (e : RawExpr) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.assignIncDec l op e)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  exact .const _ _ _ _

omit [FreshNames] in
/-- Requests below a potential's bound are certified at every state. -/
theorem CallBelow.lift {p : Call → ElabScope → Nat} {s : RawStmt} {sc f as}
    (h : CallBelow C sc f as fun i => p i sc < p (.stmt s) sc) :
    CallBelow C sc f as fun i => ∀ st memo, Under C p s sc ⟨i, sc, st, memo⟩ where
  result res w _ _ := Prod.Lex.right _ (h.result res w)
  capture c rest callee T y e s he hs _ _ := Prod.Lex.right _ (h.capture c rest callee T y e s he hs)
  tree c rest callee tag dst fail ys cands ht len bound declared one _ _ :=
    Prod.Lex.right _ (h.tree c rest callee tag dst fail ys cands ht len bound declared one)

/-- The assignment final arm requests no knot callback when the right-hand side has no outermost call. -/
theorem assign_final (l r : RawExpr) (value : isCall r = false) (sc st memo) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.assign l r)) sc st memo := by
  refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
  cases r <;> first | cases value; done | exact .const _ _ _ _

/-- The assignment final arm covers a remaining outer call at an admissible
target and permits refusal along the existing paths. -/
theorem assign_arm (l r : RawExpr) (sc st memo)
    (called : ∀ f as, r = .call f as → CallBelow C sc f as fun i => ∀ st memo, B ⟨i, sc, st, memo⟩) :
    Below C k B (fun K => (callBodyRec C K).elabStmt1 (.assign l r)) sc st memo := by
  cases h : isCall r with
  | false => exact assign_final l r h sc st memo
  | true =>
    cases r <;> cases h
    rename_i f as
    have call := called f as rfl
    refine .transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_
    unfold elabStmt1With
    refine .bind (.const _ _ _ _) fun t _ _ _ => ?_
    obtain ⟨Γ, t⟩ := t
    dsimp only
    split
    · exact .bind (.const _ _ _ _) fun _ _ _ _ => elabCall_below _ _ _ _ _ _ _ _ (call.result _ _ _ _)
    · exact call.memory _ _ _ _
    · exact elabStorageCall_below _ _ _ _ _ _ _ (call.result _ _ _ _)
    · exact .const _ _ _ _

end Solidity.ElabAgree.StmtDecreases
