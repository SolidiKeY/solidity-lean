import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Conditional cut agreement for the result part of the ordinary declared-call
arm of `hoistWith`, after `hoistCallArgs`. The measure and knot are arbitrary;
no stability, entry equality or blanket callback agreement is assumed. -/
namespace Solidity.ElabAgree.HoistCallResult
open Semantics
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

open Lean Meta Elab Term in
/-- Extract the unique production continuation following argument preparation.
The search fails closed unless all such binds have one identical continuation. -/
private partial def callResultContinuations (e : Expr) : MetaM (Array Expr) := do
  if e.isAppOfArity ``Bind.bind 6 then
    let action := e.getAppArgs[4]!
    if action.isAppOfArity ``ElabRec.hoistCallArgs 4 then
      let callee := action.getAppArgs[2]!
      unless callee.isFVar do throwError "production call callee is not a binder"
      return #[← mkLambdaFVars #[callee] e.getAppArgs[5]!] ++
        (← callResultContinuations e.getAppArgs[5]!)
  match e with
  | .letE _ _ value body _ => callResultContinuations (body.instantiate1 value)
  | .lam .. => lambdaTelescope e fun _ body => callResultContinuations body
  | .app .. =>
    let mut found ← callResultContinuations e.getAppFn
    for arg in e.getAppArgs do
      found := found ++ (← callResultContinuations arg)
    return found
  | .mdata _ body => callResultContinuations body
  | _ => return #[]

open Lean Meta Elab Term in
/-- Elaborate the actual arm continuation, without maintaining a second evaluator. -/
elab "production_call_result% " contract:term ", " callbacks:term ", "
    callee:term ", " prepared:term : term => do
  let applied ← elabTerm (← `(hoistWith $contract $callbacks)) none
  let applied ← instantiateMVars applied
  let info ← getConstInfo ``hoistWith
  let some body := info.value? | throwError "hoistWith has no body"
  let body ← instantiateLambda body applied.getAppArgs
  -- Zeta expansion duplicates do-notation joins; compare their exact terms.
  let found := (← callResultContinuations body).toList.eraseDups.toArray
  unless found.size == 1 do
    throwError "expected one distinct production hoistCallArgs continuation, found {found.size}"
  let f ← elabTerm callee (some (mkConst ``String))
  let continuation := found[0]!.beta #[f]
  let pair ← elabTerm prepared (some (← inferType continuation).bindingDomain!)
  let result := continuation.beta #[pair]
  discard <| Lean.Meta.check result
  return result

/-- The result continuation extracted from `hoistWith`, over the callback
record of `knotF`: `P` and `args` are what `hoistCallArgs` returned. -/
abbrev declaredCallResult (K : DecodeKnot C) (f : String) (P : SProg C)
    (args : List RawExpr) : ElabM (SProg C × RawExpr) :=
  production_call_result% C, (callBodyRec C K), f, (P, args)

/-- The declared-call arm from its argument preparation on. -/
abbrev declaredCall (K : DecodeKnot C) (f : String) (args : List RawExpr) :
    ElabM (SProg C × RawExpr) := do
  let (P, args) ← (callBodyRec C K).hoistCallArgs f args
  declaredCallResult C K f P args

omit [FreshNames] in
/-- Knot-independent work after a traced stage reaches no further callback. -/
theorem thenConstant_trace {β γ : Type} {k : DecodeKnot C}
    {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (prior : DecodeTrace C k F sc st memo sites) (G : β → ElabM γ) :
    DecodeTrace C k (fun K => F K >>= G) sc st memo sites := by
  cases h : F k sc st memo with
  | error err => exact .bindError prior h
  | ok result =>
    obtain ⟨⟨v, next⟩, nextMemo⟩ := result
    simpa only [List.append_nil] using
      DecodeTrace.bindOk prior h (.constant (G v) sc next nextMemo)

omit [FreshNames] in
/-- Knot-independent work before a continuation adds no site; the continuation
is traced only at the complete state that work actually returned. -/
theorem constantThen_sites {β γ : Type} (k : DecodeKnot C) (op : ElabM β)
    (G : DecodeKnot C → β → ElabM γ) (Q : DecodeSite → Prop) (sc st memo)
    (suffix : ∀ v next nextMemo, op sc st memo = .ok ((v, next), nextMemo) →
      ∃ fs, DecodeTrace C k (fun K => G K v) sc next nextMemo fs ∧ ∀ site ∈ fs, Q site) :
    ∃ sites, DecodeTrace C k (fun K => op >>= G K) sc st memo sites ∧
      ∀ site ∈ sites, Q site := by
  cases h : op sc st memo with
  | error err =>
    exact ⟨[], .bindError (.constant op sc st memo) h, fun _ hs => nomatch hs⟩
  | ok result =>
    obtain ⟨⟨v, next⟩, nextMemo⟩ := result
    obtain ⟨fs, traced, sites⟩ := suffix v next nextMemo h
    exact ⟨[] ++ fs, .bindOk (.constant op sc st memo) h traced, sites⟩

/-- A scalar call reaches exactly its `callRet` entry, with `resNew` kept. -/
theorem elabCall_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (n : Nat) (resNew : Bool) (sc st memo) :
    DecodeTrace C k (fun K => (callBodyRec C K).elabCall f args res n resNew) sc st memo
      [⟨.callRet f args res n false false resNew false, sc, st, memo⟩] :=
  thenConstant_trace C (.call (.callRet f args res n false false resNew false) sc st memo) _

/-- A storage-reference call reaches exactly its `callRet` entry; the alias
binding is its knot-independent continuation. -/
theorem elabStorageCall_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (R : RefTy) (bind : (Γ : NCtx) → Var → Except String (SStmt C)) (sc st memo) :
    DecodeTrace C k (fun K => (callBodyRec C K).elabStorageCall f args R bind) sc st memo
      [⟨.callRet f args none 256 false false false false, sc, st, memo⟩] :=
  thenConstant_trace C (.call (.callRet f args none 256 false false false false) sc st memo) _

/-- A memory-reference call of a declared ordinary callee takes no dynamic
dispatch and reaches exactly its `callRet` entry. -/
theorem elabMemCall_trace (k : DecodeKnot C) (f : String) (args : List RawExpr) (R : RefTy)
    (bind : (Γ : NCtx) → Var → (Ty.ref R).mapFree = true → Except String (SStmt C))
    (sc st memo) (ordinary : (f == callValueName) = false)
    (declared : sc.funs.all (·.1 != f) = false) :
    DecodeTrace C k (fun K => (callBodyRec C K).elabMemCall f args R bind) sc st memo
      [⟨.callRet f args none 256 false false false false, sc, st, memo⟩] := by
  change DecodeTrace C k (fun K => elabMemCallWith C
    (panicProducerWithCallbacks C (fun s => K (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        K (.callRet f args res w targets ctor resNew selfFrame))) f args R bind) sc st memo _
  unfold elabMemCallWith
  refine .bindOk (es := []) (fs := [⟨.callRet f args none 256 false false false false, sc, st, memo⟩])
    (.constant read sc st memo)
    (rfl : (read : ElabM ElabScope) sc st memo = .ok ((sc, st), memo)) ?_
  simp -zeta only [ordinary, declared, Bool.false_eq_true, if_false]
  refine .bindOk (es := []) (fs := [⟨.callRet f args none 256 false false false false, sc, st, memo⟩])
    (.constant (pure none) sc st memo) rfl ?_
  dsimp only
  refine .bindOk (es := []) (fs := [⟨.callRet f args none 256 false false false false, sc, st, memo⟩])
    (.constant (pure PUnit.unit) sc st memo) rfl ?_
  dsimp only [panicProducerWithCallbacks]
  exact thenConstant_trace C
    (.call (.callRet f args none 256 false false false false) sc st memo) _

/-- The callbacks the result part can reach from `st`: one `callRet` entry of
the declared callee, at the reader scope, after the fresh capture name. -/
def ResultSite (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) (site : DecodeSite) : Prop :=
  site.scope = sc ∧ site.state = (st.1, st.2 + 1) ∧ site.memo = memo ∧
  ∃ g d, sc.funs.find? (·.1 == f) = some (g, d) ∧
    ((∃ r p, d.ret = some (r, .prim p) ∧
        site.entry = .callRet f args (some (.fresh "se" st.2, p))
          ((lookupBy r d.widths).getD 256) false false true false) ∨
     (∃ r R, d.ret = some (r, .ref R) ∧
        site.entry = .callRet f args none 256 false false false false))

/-- The result part has a trace whose only sites are its reached call entry:
none for the undeclared-function and no-value refusals. -/
theorem declaredCallResult_trace (k : DecodeKnot C) (f : String) (P : SProg C)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : (f == callValueName) = false) :
    ∃ sites, DecodeTrace C k (fun K => declaredCallResult C K f P args) sc st memo sites ∧
      ∀ site ∈ sites, ResultSite f args sc st memo site := by
  apply constantThen_sites C k read
  intro scope next nextMemo returned
  obtain ⟨rfl, rfl, rfl⟩ : sc = scope ∧ st = next ∧ memo = nextMemo := by
    cases returned; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨Γ₀, c⟩ := st
  have noSite : ∀ site ∈ ([] : List DecodeSite), ResultSite f args sc (Γ₀, c) memo site :=
    fun _ hs => nomatch hs
  have fresh : ∀ base, freshCapture base sc (Γ₀, c) memo =
      .ok ((.fresh base c, (Γ₀, c + 1)), memo) := fun _ => rfl
  split
  next g d found =>
    have declared : sc.funs.all (·.1 != f) = false := by
      have hmem := List.mem_of_find?_eq_some found
      have hkey := List.find?_some found
      cases hall : sc.funs.all (·.1 != f) with
      | false => rfl
      | true => exact absurd hkey (by simpa using List.all_eq_true.mp hall _ hmem)
    split
    next r p ret =>
      apply constantThen_sites C k nctx
      intro Γ next nextMemo returned
      obtain ⟨rfl, rfl⟩ : (Γ₀, c) = next ∧ memo = nextMemo := by
        cases returned; exact ⟨rfl, rfl⟩
      apply constantThen_sites C k (freshCapture "se")
      intro x next nextMemo returned
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa only [fresh, Except.ok.injEq, Prod.mk.injEq] using returned
      refine ⟨_, thenConstant_trace C (elabCall_trace C k f args _ _ true sc _ memo) _, ?_⟩
      intro site reached
      cases List.mem_singleton.mp reached
      exact ⟨rfl, rfl, rfl, g, d, found, .inl ⟨r, p, ret, rfl⟩⟩
    next r R ret =>
      split
      · apply constantThen_sites C k (freshCapture "sp")
        intro x next nextMemo returned
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa only [fresh, Except.ok.injEq, Prod.mk.injEq] using returned
        refine ⟨_, thenConstant_trace C (elabStorageCall_trace C k f args R _ sc _ memo) _, ?_⟩
        intro site reached
        cases List.mem_singleton.mp reached
        exact ⟨rfl, rfl, rfl, g, d, found, .inr ⟨r, R, ret, rfl⟩⟩
      · simp only [pure_bind]
        apply constantThen_sites C k (freshCapture "mv")
        intro x next nextMemo returned
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa only [fresh, Except.ok.injEq, Prod.mk.injEq] using returned
        refine ⟨_, thenConstant_trace C
          (elabMemCall_trace C k f args R _ sc _ memo ordinary declared) _, ?_⟩
        intro site reached
        cases List.mem_singleton.mp reached
        exact ⟨rfl, rfl, rfl, g, d, found, .inr ⟨r, R, ret, rfl⟩⟩
    next => exact ⟨[], .constant _ sc _ memo, noSite⟩
  next => exact ⟨[], .constant _ sc _ memo, noSite⟩

/-- Result-part agreement from strict decreases named per return kind, each
required only when that call is reached from this state. The refusals and the
post-call declarations need no decrease. -/
theorem declaredCallResult_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : DecodeKnot C) (f : String) (P : SProg C) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : (f == callValueName) = false)
    (primitive_call_lt : ∀ g d r p, sc.funs.find? (·.1 == f) = some (g, d) →
      d.ret = some (r, .prim p) →
      WellFoundedRelation.rel (μ (.callRet f args (some (.fresh "se" st.2, p))
        ((lookupBy r d.widths).getD 256) false false true false) sc) a)
    (reference_call_lt : ∀ g d r R, sc.funs.find? (·.1 == f) = some (g, d) →
      d.ret = some (r, .ref R) →
      WellFoundedRelation.rel (μ (.callRet f args none 256 false false false false) sc) a) :
    declaredCallResult C k f P args sc st memo =
      declaredCallResult C (ElabV2.cut μ a k) f P args sc st memo := by
  obtain ⟨sites, traced, reached⟩ := declaredCallResult_trace C k f P args sc st memo ordinary
  apply traced.cut_run μ a
  intro site member
  obtain ⟨scope, -, -, g, d, found, ⟨r, p, ret, entry⟩ | ⟨r, R, ret, entry⟩⟩ := reached site member
  · rw [entry, scope]; exact primitive_call_lt g d r p found ret
  · rw [entry, scope]; exact reference_call_lt g d r R found ret

omit [FreshNames] in
/-- Two binds run alike when their first stages do and their continuations do
at the complete output the first stage actually returned. -/
theorem bind_run_eq {β γ : Type} (x y : ElabM β) (F G : β → ElabM γ) (sc st memo)
    (first : x sc st memo = y sc st memo)
    (rest : ∀ v next nextMemo, x sc st memo = .ok ((v, next), nextMemo) →
      F v sc next nextMemo = G v sc next nextMemo) :
    (x >>= F) sc st memo = (y >>= G) sc st memo := by
  change (do let ((v, next), nextMemo) ← x sc st memo
             F v sc next nextMemo) =
    (do let ((v, next), nextMemo) ← y sc st memo
        G v sc next nextMemo)
  rw [← first]
  cases returned : x sc st memo with
  | error err => rfl
  | ok result =>
    obtain ⟨⟨v, next⟩, nextMemo⟩ := result
    exact rest v next nextMemo returned

/-- The arm's trace, from the argument-preparation trace taken as a hypothesis
(the trace shape the call-arguments helper is to export); the result is traced
only at the prepared arguments and complete state that preparation returned. -/
theorem declaredCall_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : (f == callValueName) = false)
    (arguments_trace : ∃ sites, DecodeTrace C k
      (fun K => (callBodyRec C K).hoistCallArgs f args) sc st memo sites) :
    ∃ sites, DecodeTrace C k (fun K => declaredCall C K f args) sc st memo sites := by
  apply DecodeTrace.bind_exists arguments_trace
  rintro ⟨P, prepared⟩ next nextMemo _
  obtain ⟨sites, traced, _⟩ :=
    declaredCallResult_trace C k f P prepared sc next nextMemo ordinary
  exact ⟨sites, traced⟩

/-- Cut agreement of the declared-call arm from its argument preparation on.
`arguments_cut_run` is the conclusion the call-arguments helper is to export
at this state; the result decreases are required only at
an output that preparation actually returned. -/
theorem declaredCall_cut_run (μ : ElabV2.Call → ElabScope → α) (a : α)
    (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (ordinary : (f == callValueName) = false)
    (arguments_cut_run : (callBodyRec C k).hoistCallArgs f args sc st memo =
      (callBodyRec C (ElabV2.cut μ a k)).hoistCallArgs f args sc st memo)
    (primitive_call_lt : ∀ P prepared next nextMemo g d r p,
      (callBodyRec C k).hoistCallArgs f args sc st memo =
        .ok (((P, prepared), next), nextMemo) →
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .prim p) →
      WellFoundedRelation.rel (μ (.callRet f prepared (some (.fresh "se" next.2, p))
        ((lookupBy r d.widths).getD 256) false false true false) sc) a)
    (reference_call_lt : ∀ P prepared next nextMemo g d r R,
      (callBodyRec C k).hoistCallArgs f args sc st memo =
        .ok (((P, prepared), next), nextMemo) →
      sc.funs.find? (·.1 == f) = some (g, d) → d.ret = some (r, .ref R) →
      WellFoundedRelation.rel
        (μ (.callRet f prepared none 256 false false false false) sc) a) :
    declaredCall C k f args sc st memo =
      declaredCall C (ElabV2.cut μ a k) f args sc st memo := by
  apply bind_run_eq _ _ _ _ sc st memo arguments_cut_run
  rintro ⟨P, prepared⟩ next nextMemo returned
  exact declaredCallResult_cut_run C μ a k f P prepared sc next nextMemo ordinary
    (fun g d r p => primitive_call_lt P prepared next nextMemo g d r p returned)
    (fun g d r R => reference_call_lt P prepared next nextMemo g d r R returned)

end Solidity.ElabAgree.HoistCallResult
