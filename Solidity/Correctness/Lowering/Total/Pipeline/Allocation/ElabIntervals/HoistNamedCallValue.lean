import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-! Floor lemmas for the named function-value continuation of `hoistWith`.
The continuation is extracted from production, after function-type lookup.
The surrounding call guards and absent-type fallthrough belong to assembly. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistNamedCallValue

open Semantics

open Lean Meta Elab Term in
private partial def mentions (name : Lean.Name) (e : Expr) : Bool :=
  e.isConstOf name || match e with
  | .app f a => mentions name f || mentions name a
  | .lam _ t b _ | .forallE _ t b _ => mentions name t || mentions name b
  | .letE _ t v b _ => mentions name t || mentions name v || mentions name b
  | .mdata _ b | .proj _ _ b => mentions name b
  | _ => false

open Lean Meta Elab Term in
private partial def memorySites (e : Expr) (ty : Option Expr) : Array (Expr × Expr) := Id.run do
  if e.isAppOf ``ElabRec.fnMemoryDispatch then
    let a := e.getAppArgs
    if a.size ≥ 3 && (ty.isNone || ty == some a[a.size - 2]!) then
      let h := a[a.size - 3]!
      if h.isAppOfArity ``RawExpr.name 1 then
        return #[(h.getAppArgs[0]!, a[a.size - 1]!)]
  match e with
  | .app f a => return memorySites f ty ++ memorySites a ty
  | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b => return memorySites b ty
  | .letE _ _ v b _ => return memorySites (b.instantiate1 v) ty
  | _ => return #[]

open Lean Meta Elab Term in
private partial def valueContinuations (e : Expr) : StateRefT (Std.HashSet Expr) MetaM (Array Expr) := do
  if (← get).contains e then return #[]
  modify (·.insert e)
  unless mentions ``ElabRec.fnMemoryDispatch e do return #[]
  match e with
  | .lam name domain body bi =>
    withLocalDecl name bi domain fun x => do
      let body := body.instantiate1 x
      let mut found := #[]
      if domain.isConstOf ``String then
        for (f, args) in memorySites body (some x) do
          if f.isFVar && args.isFVar then
            found := found.push (← mkLambdaFVars #[f, args, x] body)
      return found ++ (← valueContinuations body)
  | .letE _ _ v b _ => valueContinuations (b.instantiate1 v)
  | .app f a => return (← valueContinuations f) ++ (← valueContinuations a)
  | .mdata _ b => valueContinuations b
  | _ => return #[]

open Lean Meta Elab Term in
/-- Fail closed unless the named-memory-dispatch marker selects one continuation. -/
elab "production_named_value% " contract:term ", " callbacks:term ", "
    callee:term ", " arguments:term ", " functionType:term : term => do
  let applied ← instantiateMVars (← elabTerm (← `(hoistWith $contract $callbacks)) none)
  let info ← getConstInfo ``hoistWith
  let some body := info.value? | throwError "hoistWith has no body"
  let body ← instantiateLambda body applied.getAppArgs
  let found := (← (valueContinuations body).run' {}).toList.eraseDups.toArray
  unless found.size == 1 do
    throwError "expected one named function-value continuation, found {found.size}"
  let f ← elabTerm callee (some (mkConst ``String))
  let args ← elabTerm arguments (some (mkApp (mkConst ``List [levelZero]) (mkConst ``RawExpr)))
  let ty ← elabTerm functionType (some (mkConst ``String))
  let result := found[0]!.beta #[f, args, ty]
  discard <| Lean.Meta.check result
  return result

open Lean in
private partial def zetaHead : Expr → Expr
  | .letE _ _ value body _ => zetaHead (body.instantiate1 value)
  | .mdata _ body => zetaHead body
  | e => e

open Lean Meta Elab Term in
private partial def decisionContinuations (e : Expr) : StateRefT (Std.HashSet Expr) MetaM (Array Expr) := do
  if (← get).contains e then return #[]
  modify (·.insert e)
  unless mentions ``ElabRec.fnMemoryDispatch e do return #[]
  match e with
  | .lam name domain body bi =>
    withLocalDecl name bi domain fun x => do
      let body := body.instantiate1 x
      let mut found := #[]
      let root := zetaHead body
      if domain.isConstOf ``ElabScope && root.isAppOfArity ``ite 5 &&
          root.getAppArgs[1]!.isAppOfArity ``Eq 3 &&
          root.getAppArgs[1]!.getAppArgs[1]!.isAppOf ``List.all && mentions ``fnTyOf? body then
        for (f, args) in memorySites body none do
          if f.isFVar && args.isFVar then
            found := found.push (← mkLambdaFVars #[f, args, x] body)
      return found ++ (← decisionContinuations body)
  | .letE _ _ v b _ => decisionContinuations (b.instantiate1 v)
  | .app f a => return (← decisionContinuations f) ++ (← decisionContinuations a)
  | .mdata _ b => decisionContinuations b
  | _ => return #[]

open Lean Meta Elab Term in
elab "production_named_decision% " contract:term ", " callbacks:term ", "
    callee:term ", " arguments:term ", " scope:term : term => do
  let applied ← instantiateMVars (← elabTerm (← `(hoistWith $contract $callbacks)) none)
  let info ← getConstInfo ``hoistWith
  let some body := info.value? | throwError "hoistWith has no body"
  let body ← instantiateLambda body applied.getAppArgs
  let found := (← (decisionContinuations body).run' {}).toList.eraseDups.toArray
  unless found.size == 1 do
    throwError "expected one named-value decision, found {found.size}"
  let f ← elabTerm callee (some (mkConst ``String))
  let args ← elabTerm arguments (some (mkApp (mkConst ``List [levelZero]) (mkConst ``RawExpr)))
  let sc ← elabTerm scope (some (mkConst ``ElabScope))
  let result := found[0]!.beta #[f, args, sc]
  discard <| Lean.Meta.check result
  return result

open Lean Meta Elab Term in
private partial def declaredContinuations (e : Expr) : StateRefT (Std.HashSet Expr) MetaM (Array Expr) := do
  if (← get).contains e then return #[]
  modify (·.insert e)
  unless mentions ``ElabRec.hoistCallArgs e do return #[]
  if e.isAppOfArity ``Bind.bind 6 then
    let action := e.getAppArgs[4]!
    if action.isAppOf ``ElabRec.hoistCallArgs then
      let a := action.getAppArgs
      let f := a[a.size - 2]!
      let args := a[a.size - 1]!
      if f.isFVar && args.isFVar then
        return #[← mkLambdaFVars #[f, args] e]
  match e with
  | .lam .. => lambdaTelescope e fun _ body => declaredContinuations body
  | .letE _ _ v b _ => declaredContinuations (b.instantiate1 v)
  | .app f a => return (← declaredContinuations f) ++ (← declaredContinuations a)
  | .mdata _ b => declaredContinuations b
  | _ => return #[]

open Lean Meta Elab Term in
elab "production_named_fallthrough% " contract:term ", " callbacks:term ", "
    callee:term ", " arguments:term : term => do
  let applied ← instantiateMVars (← elabTerm (← `(hoistWith $contract $callbacks)) none)
  let info ← getConstInfo ``hoistWith
  let some body := info.value? | throwError "hoistWith has no body"
  let body ← instantiateLambda body applied.getAppArgs
  let found := (← (declaredContinuations body).run' {}).toList.eraseDups.toArray
  unless found.size == 1 do
    throwError "expected one declared-call composition, found {found.size}"
  let f ← elabTerm callee (some (mkConst ``String))
  let args ← elabTerm arguments (some (mkApp (mkConst ``List [levelZero]) (mkConst ``RawExpr)))
  let result := found[0]!.beta #[f, args]
  discard <| Lean.Meta.check result
  return result

variable (C : Contract) [FreshNames]

/-- The actual production continuation for a found named function-value type. -/
def namedValue (rc : ElabRec C) (f : String) (args : List RawExpr) (ty : String) :
    ElabM (SProg C × RawExpr) :=
  production_named_value% C, rc, f, args, ty

/-- The production decision after the call-value arm, including the original
ordinary declared-call composition on either fallthrough. -/
def namedDecision (rc : ElabRec C) (f : String) (args : List RawExpr) (sc : ElabScope) :
    ElabM (SProg C × RawExpr) :=
  production_named_decision% C, rc, f, args, sc

/-- The unchanged production declared-call composition, starting at argument preparation. -/
def declaredFallthrough (rc : ElabRec C) (f : String) (args : List RawExpr) :
    ElabM (SProg C × RawExpr) :=
  production_named_fallthrough% C, rc, f, args

attribute [local irreducible] fnParts? fnMemRet fnCompTy? fnTyOf?

/-- The selected memory branch is exactly its one production callback and prefix. -/
theorem namedValue_memory_eq (rc : ElabRec C) (f : String) (args : List RawExpr)
    (ty : String) (ps : List String) (r : String) (ext : Bool)
    (parts : fnParts? ty = some (ps, [r], ext)) (memory : fnMemRet C r = true) :
    namedValue C rc f args ty = (do
      let (Q, result) ← rc.fnMemoryDispatch (.name f) ty args
      pure ([] ++ Q, result)) := by
  unfold namedValue
  rw [parts]
  dsimp -zeta only
  rw [memory] <;> rfl

/-- The selected scalar branch keeps its exact capture, prefix and shape update. -/
theorem namedValue_scalar_eq (rc : ElabRec C) (f : String) (args : List RawExpr)
    (ty : String) (ps : List String) (r : String) (ext : Bool) (p : PrimTy) (w : Nat)
    (parts : fnParts? ty = some (ps, [r], ext)) (memory : fnMemRet C r = false)
    (component : fnCompTy? C r = some (p, w)) :
    namedValue C rc f args ty = (do
      let Γ ← nctx
      let x ← freshCapture "se"
      let Q ← rc.elabCall f args (some (x, p)) w true
      declare C (toString x) (.val p w)
      declareShape (toString x) (← ElabM.lift (bytesRowsOf C (.named r)))
      pure ([] ++ [.of Γ (.declLocal p x none)] ++ Q, RawExpr.name (toString x))) := by
  unfold namedValue
  rw [parts]
  dsimp -zeta only
  rw [memory, component] <;> rfl

omit [FreshNames] in
private theorem ctx_bind_run {α : Type} (k : ECtx → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    run (ctx >>= k) sc st memo = run (k st.1) sc st memo := rfl

/-- The production decision at a successful named-type lookup is exactly
its extracted continuation, at the same complete state and memo. These are
local branch distinctions; the unselected branches remain in `namedDecision`. -/
theorem namedDecision_typed_run (rc : ElabRec C) (f : String) (args : List RawExpr)
    (ty : String) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (undeclared : sc.funs.all (·.1 != f) = true)
    (typed : fnTyOf? C st.1 f = some ty) :
    run (namedDecision C rc f args sc) sc st memo =
      run (namedValue C rc f args ty) sc st memo := by
  unfold namedDecision
  extract_lets -underBinder
  rw [undeclared]
  simp -zeta only [↓reduceIte]
  rw [ctx_bind_run, typed]
  rfl

/-- An absent function-value type falls through to the original declared-call
composition; its argument preparation is retained, not replaced by a refusal. -/
theorem namedDecision_untyped_run (rc : ElabRec C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (undeclared : sc.funs.all (·.1 != f) = true) (untyped : fnTyOf? C st.1 f = none) :
    run (namedDecision C rc f args sc) sc st memo =
      run (declaredFallthrough C rc f args) sc st memo := by
  unfold namedDecision
  extract_lets -underBinder
  rw [undeclared]
  simp -zeta only [↓reduceIte]
  rw [ctx_bind_run, untyped]
  rfl

/-- Memory dispatch needs only the callback at this name, type and argument list. -/
theorem namedValue_memory_above (floor : Nat) (rc : ElabRec C)
    (f : String) (args : List RawExpr) (ty : String) (ps : List String) (r : String) (ext : Bool)
    (parts : fnParts? ty = some (ps, [r], ext)) (memory : fnMemRet C r = true)
    (callback : Above floor (rc.fnMemoryDispatch (.name f) ty args)) :
    Above floor (namedValue C rc f args ty) := by
  rw [namedValue_memory_eq C rc f args ty ps r ext parts memory]
  refine above_bind callback ?_
  rintro ⟨Q, result⟩
  exact above_pure _ _

/-- The scalar suffix after its one actual capture, including declarations. -/
theorem scalarTail_above (floor : Nat) (rc : ElabRec C) (f : String) (args : List RawExpr)
    (r : String) (p : PrimTy) (w : Nat) (Γ : NCtx) (x : Var)
    (callback : Above floor (rc.elabCall f args (some (x, p)) w true)) :
    Above floor (do
      let Q ← rc.elabCall f args (some (x, p)) w true
      declare C (toString x) (.val p w)
      declareShape (toString x) (← ElabM.lift (bytesRowsOf C (.named r)))
      pure ([] ++ [.of Γ (.declLocal p x none)] ++ Q, RawExpr.name (toString x))) := by
  refine above_bind callback fun Q => ?_
  refine above_bind (declare_above C floor (toString x) (.val p w)) fun _ => ?_
  refine above_bind (above_of_keeps (keeps_lift (bytesRowsOf C (.named r))) floor) fun ws => ?_
  refine above_bind (declareShape_above floor (toString x) ws) fun _ => ?_
  exact above_pure _ _

/-- A non-function type retains the production arity refusal. -/
theorem namedValue_no_parts (rc : ElabRec C) (f : String) (args : List RawExpr) (ty : String)
    (parts : fnParts? ty = none) :
    namedValue C rc f args ty = throw s!"{f}(…) returns one value where a value stands" := by
  unfold namedValue
  rw [parts] <;> rfl

/-- Zero or multiple return components retain the same production refusal. -/
theorem namedValue_wrong_arity (rc : ElabRec C) (f : String) (args : List RawExpr)
    (ty : String) (ps rs : List String) (ext : Bool)
    (parts : fnParts? ty = some (ps, rs, ext)) (arity : ∀ r, rs ≠ [r]) :
    namedValue C rc f args ty = throw s!"{f}(…) returns one value where a value stands" := by
  unfold namedValue
  cases rs with
  | nil => rw [parts] <;> rfl
  | cons r rs =>
    cases rs with
    | nil => exact (arity r rfl).elim
    | cons r' rs => rw [parts] <;> rfl

/-- A single non-memory component which is not a value retains the exact error. -/
theorem namedValue_nonvalue (rc : ElabRec C) (f : String) (args : List RawExpr)
    (ty : String) (ps : List String) (r : String) (ext : Bool)
    (parts : fnParts? ty = some (ps, [r], ext)) (memory : fnMemRet C r = false)
    (component : fnCompTy? C r = none) :
    namedValue C rc f args ty = throw s!"{f}(…) returns a {r}, not a value type" := by
  unfold namedValue
  rw [parts]
  dsimp -zeta only
  rw [memory, component] <;> rfl

/-- Memory floor at the production decision; no premise states its conclusion. -/
theorem namedDecision_memory_floor (floor : Nat) (rc : ElabRec C)
    (f : String) (args : List RawExpr) (ty : String) (sc : ElabScope)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (out : SProg C × RawExpr)
    (undeclared : sc.funs.all (·.1 != f) = true) (typed : fnTyOf? C st.1 f = some ty)
    (ps : List String) (r : String) (ext : Bool)
    (parts : fnParts? ty = some (ps, [r], ext)) (memory : fnMemRet C r = true)
    (callback : Above floor (rc.fnMemoryDispatch (.name f) ty args)) (hn : floor ≤ st.2)
    (ran : run (namedDecision C rc f args sc) sc st memo = .ok ((out, st'), memo')) :
    floor ≤ st'.2 := by
  rw [namedDecision_typed_run C rc f args ty sc st memo undeclared typed] at ran
  exact namedValue_memory_above C floor rc f args ty ps r ext parts memory callback
    sc st memo out st' memo' hn ran

/-- Scalar floor at the production decision, with only actual fresh captures. -/
theorem namedDecision_scalar_floor (floor : Nat) (rc : ElabRec C)
    (f : String) (args : List RawExpr) (ty : String) (sc : ElabScope)
    (st st' : ECtx × Nat) (memo memo' : CallMemo) (out : SProg C × RawExpr)
    (undeclared : sc.funs.all (·.1 != f) = true) (typed : fnTyOf? C st.1 f = some ty)
    (ps : List String) (r : String) (ext : Bool) (p : PrimTy) (w : Nat)
    (parts : fnParts? ty = some (ps, [r], ext)) (memory : fnMemRet C r = false)
    (component : fnCompTy? C r = some (p, w))
    (callback : Above floor (rc.elabCall f args (some (.fresh "se" st.2, p)) w true))
    (hn : floor ≤ st.2)
    (ran : run (namedDecision C rc f args sc) sc st memo = .ok ((out, st'), memo')) :
    floor ≤ st'.2 := by
  rw [namedDecision_typed_run C rc f args ty sc st memo undeclared typed] at ran
  rw [namedValue_scalar_eq C rc f args ty ps r ext p w parts memory component] at ran
  obtain ⟨Γ, st1, memo1, hΓ, ran⟩ := (bind_ran _ _ _ _ _ _).1 ran
  change Except.ok ((st.1.toNCtx, st), memo) = .ok ((Γ, st1), memo1) at hΓ
  have he := Except.ok.inj hΓ
  have hctx : Γ = st.1.toNCtx := (congrArg (fun z => z.1.1) he).symm
  have hstate : st1 = st := (congrArg (fun z => z.1.2) he).symm
  have hstore : memo1 = memo := (congrArg Prod.snd he).symm
  subst Γ st1 memo1
  obtain ⟨x, st1, memo1, hx, ran⟩ := (bind_ran _ _ _ _ _ _).1 ran
  obtain ⟨hname, hstate, hstore⟩ := freshCapture_ran hx
  subst x st1 memo1
  exact scalarTail_above C floor rc f args r p w st.1.toNCtx (.fresh "se" st.2) callback
    sc (st.1, st.2 + 1) memo out st' memo' (Nat.le_trans hn (Nat.le_succ _)) ran

end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.HoistNamedCallValue
