import Solidity.Source.ModelWidthV2.Typing
import Solidity.Source.Eval
import Solidity.Source.Hoare

/-!
Provisional state transport and native-carrier evaluation for model-width review.
This preserves actual Source computations and their complete failure post-state.
Metadata-width checks, model mode dispatch and consumer adoption remain separate.
-/
namespace Solidity.Source.ModelWidthV2

/-- Actual legacy integer evaluation, widened at unchanged fuel. This covers
all existing integer-result Source expressions, not model-width arithmetic. -/
def evalSourceInteger {E : Source.Env} {Γ : Source.RCtx} {t : Source.IntTy}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Source.RExpr E Γ (.int t))
    (plan : Source.FailureExecution.RuntimePlan := none) (calldataKnown : Bool := true) :
    Source.EM E Γ (Source.RVal E.layout (.int (Integer.ofSource t).carrier)) :=
  ExceptT.mk fun initial =>
    let (result, post) := (Source.evalE G F fuel e plan calldataKnown).run initial
    (result.map legacyRValue, post)

theorem evalSourceInteger_run {E : Source.Env} {Γ : Source.RCtx} {t : Source.IntTy}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Source.RExpr E Γ (.int t))
    (plan : Source.FailureExecution.RuntimePlan) (calldataKnown : Bool)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    (evalSourceInteger G F fuel e plan calldataKnown).run initial =
      let (result, post) := (Source.evalE G F fuel e plan calldataKnown).run initial
      (result.map legacyRValue, post) := rfl

/-- Ordinary constructors retain Source's horizon and calldata wrapper. -/
def carrierStep {E : Source.Env} {Γ : Source.RCtx} (τ : Source.STy)
    (known : Bool) (fuel : Nat)
    (run : Nat → Source.EM E Γ (Source.RVal E.layout τ)) :
    Source.EM E Γ (Source.RVal E.layout τ) :=
  match fuel with
  | 0 => Source.EM.halt .timeout
  | n + 1 => Source.withLibraryCalldata known τ (run n)

/-- Executable native-carrier interpretation. Width metadata remains intrinsic,
but this function does not implement metadata checks or ignoring-mode dispatch.
Legacy delegation and widening are administrative, at the exact supplied fuel.
`F.checked` here has only its frozen Source meaning. -/
def evalCarrier {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    {Γ : Ctx} {τ : Ty} (e : Expr E Γ τ)
    (plan : Source.FailureExecution.RuntimePlan := none) (known : Bool := true) :
    Source.EM E (eraseCtx Γ) (Source.RVal E.layout τ.erase) :=
  match e with
  | .legacy e => transportAction (eraseCtx_source _).symm (Source.evalE G F fuel e plan known)
  | .embed selection inner => selection.lift (evalCarrier G F fuel inner plan known)
  | .fromSourceInteger a => mapCarrierResult legacyRValue (evalCarrier G F fuel a plan known)
  | .local i => carrierStep _ known fuel fun _ => do
      return .val ((← Source.EM.locals).get i.erase)
  | .integer v => carrierStep _ known fuel fun _ => pure (.val v)
  | .boolean b => carrierStep _ known fuel fun _ => pure (.val (.bool b))
  | .binary op a b => carrierStep _ known fuel fun n => do
      let (x, y) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (← Source.EM.lift (Source.binVal F.checked op.toSource
        (← Source.getV x) (← Source.getV y)))
  | .compare op a b => carrierStep _ known fuel fun n => do
      let (x, y) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (.bool (← Source.EM.lift (Source.cmpVal op.toSource
        (← Source.getV x) (← Source.getV y))))
  | .logical op a b => carrierStep _ known fuel fun n => do
      let x ← Source.getV (← evalCarrier G F n a plan known)
      match x.key with
      | some k =>
        if (op = .and && k = 0) || (op = .or && k = 1) then return .val x
        else return .val (← Source.getV (← evalCarrier G F n b plan known))
      | none => Source.EM.halt (.stuck "logical operand")
  | .shift op a b _ => carrierStep _ known fuel fun n => do
      let (x, k) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (← Source.EM.lift (Source.shiftVal F.checked op.toSource
        (← Source.EM.lift k.amount) (← Source.getV x)))
  | .power a b _ => carrierStep _ known fuel fun n => do
      let (x, k) ← carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)
      return .val (← Source.EM.lift (Source.shiftVal F.checked .exp
        (← Source.EM.lift k.amount) (← Source.getV x)))
  | .unary op a => carrierStep _ known fuel fun n => do
      let x ← Source.getV (← evalCarrier G F n a plan known)
      return .val (← Source.EM.lift (Source.unaryVal F.checked op.toSource x))
  | .carrierSign signed a => carrierStep _ known fuel fun n => do
      let x ← Source.getV (← evalCarrier G F n a plan known)
      return .val (← Source.EM.lift (Source.convExplicitVal _ x))
  | .assign i rhs => carrierStep _ known fuel fun n => do
      let value ← evalCarrier G F n rhs plan known
      let loc ← Source.evalLoc G F n (.local i.erase) plan known
      let x ← Source.getV value
      Source.writeLoc F n loc x
      return .val x
termination_by structural e

/-- Actual legacy typing reaches the existing evaluator with exact complete
run-pair transport, including failures and all state fields. -/
theorem liftTyped_evalCarrier {C : Source.Ctx} {term : Source.Syn .expr} {τ : Source.STy}
    (d : Source.Typed C term τ) (G : Source.Glob C.env) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (locals : Source.Locals C.env.layout C.tys) (state : Source.St C.env) :
    (evalCarrier G F fuel (liftTyped d) plan known).run
      ((eraseCtx_source C.tys).symm ▸ locals, state) =
      let (result, (post, state')) := (Source.evalE G F fuel d.toR plan known).run (locals, state)
      (result, ((eraseCtx_source C.tys).symm ▸ post, state')) :=
  transportAction_run _ _ _ _

/-- Widening adds no recursive fuel step and preserves every error/post-state. -/
theorem evalCarrier_widen_run {E : Source.Env} {Γ : Ctx} {t : Source.IntTy}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (a : Expr E Γ (.source (.int t)))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.fromSourceInteger a) plan known).run initial =
      let (result, post) := (evalCarrier G F fuel a plan known).run initial
      (result.map legacyRValue, post) := rfl

/-- Local integer assignment preserves the RHS failure state, or writes its
returned value at the exact intrinsic slot. No success premise or rollback. -/
theorem evalCarrier_assign_integer_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (i : Idx Γ (.integer t))
    (rhs : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F (n + 2) (.assign i rhs) plan known).run initial =
      let (result, (locals, state)) := (evalCarrier G F (n + 1) rhs plan known).run initial
      match result with
      | .error h => (.error h, (locals, state))
      | .ok (.val v) => (.ok (.val v), (locals.set i.erase v, state)) := by
  cases known <;>
    simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
      Source.STy.containsCalldata, Bool.false_eq_true, if_false, Source.evalLoc]
  all_goals
    generalize h : (evalCarrier G F (n + 1) rhs plan _).run initial = result
    rcases result with ⟨result, locals, state⟩
    cases result with
    | error halt => rw [Source.Hoare.run_bind, h]
    | ok value => cases value with
      | val v => rw [Source.Hoare.run_bind, h]; rfl

/-- Run actual carrier evaluation with model scalar locals. The remaining state
is still the complete Source state, not a claimed model-state correspondence. -/
def evalScalarCarrier {E : Source.Env} {C : Solidity.Contract} {H : Solidity.HTy}
    (rows : List ScalarRow) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    {τ : Ty} (e : Expr E (scalarCtx rows) τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Solidity.TEnv C H (scalarModelCtx rows) × Source.St E) :=
  let (result, (post, state)) :=
    (evalCarrier G F fuel e plan known).run (scalarOfModel rows initial.1, initial.2)
  (result, (scalarToModel (C := C) (H := H) rows post, state))

/-- Total complete-run transport, including every error and the actual final
Source state. No successful evaluation or metadata-range premise. -/
theorem evalScalarCarrier_fromSource {E : Source.Env} {C : Solidity.Contract}
    {H : Solidity.HTy} (rows : List ScalarRow) (G : Source.Glob E) (F : Source.Fr)
    (fuel : Nat) {τ : Ty} (e : Expr E (scalarCtx rows) τ)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (locals : Source.Locals E.layout (eraseCtx (scalarCtx rows))) (state : Source.St E) :
    evalScalarCarrier rows G F fuel e plan known
      (scalarToModel (C := C) (H := H) rows locals, state) =
      let (result, (post, state')) := (evalCarrier G F fuel e plan known).run (locals, state)
      (result, (scalarToModel (C := C) (H := H) rows post, state')) := by
  simp only [evalScalarCarrier, scalarOfModel_toModel]

/-- Extract the intrinsically Boolean value; there is no numeric truthiness cast. -/
def guardBool {D : Source.Layout} (v : Source.Val D .bool) : Bool := by
  cases v with
  | bool b => exact b
  | memRef h _ => cases h
  | storRef h _ => cases h
  | cdRef h _ _ => cases h

/-- Actual intrinsic condition evaluation, with no administrative fuel tick. -/
def evalGuard {E : Source.Env} {Γ : Ctx} (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Expr E Γ (.source .bool))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) : GuardM E (eraseCtx Γ) Unit :=
  checkGuard policy do
    let v ← Source.getV (← evalCarrier G F fuel e plan known)
    pure (guardBool v)

/-- Exact full run, without success, range or termination assumptions. -/
theorem checkGuard_run {E : Source.Env} {Γ : Source.RCtx} (policy : GuardPolicy)
    (condition : Source.EM E Γ Bool)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    (checkGuard policy condition).run initial =
      let (result, post) := condition.run initial
      (match result with
        | .error why => .error (.source why)
        | .ok true => .ok ()
        | .ok false => .error (.rejected policy), post) := rfl

/-- Explicit observation only for guard rejection. Ordinary Source stuck/timeout
are not silently mapped into target exhaustion or divergence. -/
def GuardPolicy.rejection : GuardPolicy → Solidity.THalt
  | .require => .revert
  | .assert => .panic
  | .panicData => .ofData (Solidity.Semantics.encodePanic 0x11)
  | .assume => .exhausted

/-- Actual intrinsic model statements; raw elaborator dispatch is downstream. -/
def GuardPolicy.target {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (policy : GuardPolicy) (condition : Solidity.Val C Γ .bool) : Solidity.Stmt C Γ Γ :=
  match policy with
  | .require => .require condition
  | .assert => .assert condition
  | .panicData => .ite condition .nil
      (.cons (.revertData [.bytes (Solidity.Semantics.encodePanic 0x11)]) .nil)
  | .assume => .ite condition .nil (.cons .assumeFalse .nil)

/-- Total behavior of the actual model guard, including condition errors.
No observation premise is added to an accepted-request contract. -/
theorem GuardPolicy.target_run {C : Solidity.Contract} {Γ : Solidity.Ctx}
    (policy : GuardPolicy) (condition : Solidity.Val C Γ .bool) (state : Solidity.State C Γ) :
    (policy.target condition).runR state =
      match condition.evalT state with
      | .error why => .error why
      | .ok true => .ok ⟨state, List.prefix_refl _⟩
      | .ok false => .error policy.rejection := by
  rw [Solidity.Stmt.runR_eq]
  cases policy <;>
    simp only [GuardPolicy.target, Solidity.Stmt.runC, Solidity.TRun.require,
      Solidity.TRun.assert, Solidity.TRun.ite, Solidity.Prog.runC,
      Solidity.TRun.nil, Solidity.TRun.seq, Solidity.TRun.revertData]
  all_goals
    generalize h : condition.evalT state = result
    cases result with
    | error why => rfl
    | ok b => cases b <;> rfl

/-- Total two-level observation: ordinary Source errors remain outside the
model guard outcome instead of being assigned an invented target halt. -/
def observeGuard : Except GuardFailure Unit → Source.R (Solidity.TRes Unit)
  | .ok () => .ok (.ok ())
  | .error (.source why) => .error why
  | .error (.rejected policy) => .ok (.error policy.rejection)

theorem observeGuard_checkGuard {E : Source.Env} {Γ : Source.RCtx}
    (policy : GuardPolicy) (condition : Source.EM E Γ Bool)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    observeGuard ((checkGuard policy condition).run initial).1 =
      match (condition.run initial).1 with
      | .error why => .error why
      | .ok b => .ok (if b then .ok () else .error policy.rejection) := by
  rw [checkGuard_run]
  generalize h : condition.run initial = result
  rcases result with ⟨result, post⟩
  cases result with
  | error why => rfl
  | ok b => cases b <;> rfl

/-- The arithmetic payload is exactly the existing Source panic payload. -/
theorem guard_arithmetic_bytes :
    Source.panicData .arithmetic = Solidity.Semantics.encodePanic 0x11 := by decide

/-- Retraction is defined only for injected Source runs, not guard rejection. -/
def forgetGuard {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (result : Except GuardFailure α × (Source.Locals E.layout Γ × Source.St E)) :
    Option (Source.R α × (Source.Locals E.layout Γ × Source.St E)) :=
  match result with
  | (.ok value, post) => some (.ok value, post)
  | (.error (.source why), post) => some (.error why, post)
  | (.error (.rejected _), _) => none

theorem forgetGuard_liftGuard {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (action : Source.EM E Γ α) (initial : Source.Locals E.layout Γ × Source.St E) :
    forgetGuard ((liftGuard action).run initial) = some (action.run initial) := by
  change forgetGuard (let (result, post) := action.run initial;
    (result.mapError GuardFailure.source, post)) = some (action.run initial)
  generalize h : action.run initial = result
  rcases result with ⟨result, post⟩
  cases result <;> rfl

/-- A local guard retains the complete Source state in every policy outcome. -/
theorem evalGuard_local_run {E : Source.Env} {Γ : Ctx}
    (i : Idx Γ (.source .bool)) (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalGuard policy G F (n + 1) (.local i) plan known).run initial =
      (match guardBool (initial.1.get i.erase) with
        | true => .ok ()
        | false => .error (.rejected policy), initial) := by
  have localRun : (evalCarrier G F (n + 1) (.local i) plan known).run initial =
      (.ok (.val (initial.1.get i.erase)), initial) := by
    cases known <;> rfl
  unfold evalGuard
  rw [checkGuard_run]
  simp only [Source.Hoare.run_bind, localRun]
  change ((match (Except.ok (guardBool (initial.1.get i.erase)) : Source.R Bool) with
    | .error why => .error (.source why)
    | .ok true => .ok ()
    | .ok false => .error (.rejected policy) : Except GuardFailure Unit), initial) = _
  cases guardBool (initial.1.get i.erase) <;> rfl

/-- Actual Boolean-local condition correspondence, for every fuel and policy.
Only locals are transported here; no global model/Source state equivalence is claimed. -/
theorem evalGuard_local_model {E : Source.Env} {C : Solidity.Contract}
    {rows : List ScalarRow} {name : String} {bits : Nat} {shape : List (String × Nat)}
    (i : ScalarIdx rows ⟨name, .bool, bits, shape⟩)
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (model : Solidity.State C (scalarModelCtx rows)) (state : Source.St E) :
    observeGuard ((evalGuard policy G F fuel (.local i.source) plan known).run
      (scalarOfModel rows model.env, state)).1 =
      match fuel with
      | 0 => .error .timeout
      | _ + 1 => .ok (((policy.target (.simple (.local i.model))).runR model).map (fun _ => ())) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    rw [evalGuard_local_run, scalarOfModel_get, GuardPolicy.target_run]
    simp only [Solidity.Val.evalT, Solidity.Simple.evalT]
    generalize h : Solidity.TEnv.get i.model model.env = b
    cases b <;> rfl

/-- Complete comparison evaluation: the real pair evaluator determines order,
fuel and child effects; errors retain its entire post-state. -/
theorem evalCarrier_compare_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : Comparison) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F (n + 1) (.compare op a b) plan known).run initial =
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (.error why, post)
      | .ok (.val x, .val y) =>
        ((Source.cmpVal op.toSource x y).map (fun v => Source.RVal.val (.bool v)), post) := by
  cases known <;>
    simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
      Source.STy.containsCalldata, Bool.false_eq_true, if_false]
  all_goals
    rw [Source.Hoare.run_bind]
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G F k a plan _) (fun k => evalCarrier G F k b plan _)).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hv, _⟩ := comparison_agrees op t x y
          simp only [Source.Hoare.run_bind]
          have readRun (z : Value E.layout (.integer t)) :
              (Source.getV (.val z) : Source.EM E (eraseCtx Γ) _).run post = (.ok z, post) := rfl
          simp only [readRun]
          have compareRun :
              (Source.EM.lift (Source.cmpVal op.toSource x y) :
                Source.EM E (eraseCtx Γ) Bool).run post = (.ok v, post) := by rw [hv]; rfl
          rw [compareRun, hv]
          rfl

/-- Complete actual expression-to-model-operator bridge. Child failures and
post-states are retained; successful comparison is derived, never assumed. -/
theorem evalCarrier_compare_model {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : Comparison) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.compare op a b) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why =>
        (evalCarrier G F fuel (.compare op a b) plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) =>
        ∃ value : Bool, op.evalModel t (toModel t x) (toModel t y) = some value ∧
          (evalCarrier G F fuel (.compare op a b) plan known).run initial =
            (.ok (.val (.bool value)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    dsimp only
    have run := evalCarrier_compare_run op G F n a b plan known initial
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hv, hm⟩ := comparison_agrees op t x y
          exact ⟨v, hm, by simpa only [hv] using run⟩

/-- A guard-phase operation only. Widths at least 256 generate no guard and
therefore do not evaluate its expression; capture/write placement is downstream. -/
def evalWidthGuard {E : Source.Env} {Γ : Ctx} {t : Integer} (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) : GuardM E (eraseCtx Γ) Unit :=
  if 256 ≤ t.bits then pure () else
    checkGuard policy do
      let v ← Source.getV (← evalCarrier G F fuel e plan known)
      pure (t.fits v)

/-- Exact whole-run metadata check, with every native expression failure and
complete post-state retained. Width validity and successful evaluation are not premises. -/
theorem evalWidthGuard_run {E : Source.Env} {Γ : Ctx} {t : Integer} (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat) (e : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalWidthGuard policy G F fuel e plan known).run initial =
      if 256 ≤ t.bits then (.ok (), initial) else
        let (result, post) := (evalCarrier G F fuel e plan known).run initial
        match result with
        | .error why => (.error (.source why), post)
        | .ok (.val value) =>
          (if t.fits value then .ok () else .error (.rejected policy), post) := by
  unfold evalWidthGuard
  split
  · rfl
  · rw [checkGuard_run]
    simp only [Source.Hoare.run_bind]
    generalize h : (evalCarrier G F fuel e plan known).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok value => cases value with
      | val value =>
        have readRun : (Source.getV (.val value) : Source.EM E (eraseCtx Γ) _).run post =
            (.ok value, post) := rfl
        simp only [readRun]
        change ((match (Except.ok (t.fits value) : Source.R Bool) with
          | .error why => .error (.source why)
          | .ok true => .ok ()
          | .ok false => .error (.rejected policy) : Except GuardFailure Unit), post) = _
        cases t.fits value <;> rfl

/-- A captured integer local is read without effects; all fuel cases and the
no-guard branch retain the entire input state. -/
theorem evalWidthGuard_local_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (i : Idx Γ (.integer t)) (policy : GuardPolicy)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalWidthGuard policy G F fuel (.local i) plan known).run initial =
      (if 256 ≤ t.bits then .ok () else
        match fuel with
        | 0 => .error (.source .timeout)
        | _ + 1 => if t.fits (initial.1.get i.erase) then .ok ()
          else .error (.rejected policy), initial) := by
  rw [evalWidthGuard_run]
  split
  · rfl
  · cases fuel with
    | zero => rfl
    | succ n =>
      have localRun : (evalCarrier G F (n + 1) (.local i) plan known).run initial =
          (.ok (.val (initial.1.get i.erase)), initial) := by
        cases known <;> rfl
      rw [localRun]

/-- Explicit post-write check sequence. This does not select raw mode dispatch
or equate its two fuel supplies with an elaborator execution horizon. -/
def evalAssignGuard {E : Source.Env} {Γ : Ctx} {t : Integer}
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr)
    (assignFuel guardFuel : Nat) (i : Idx Γ (.integer t)) (rhs : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) : GuardM E (eraseCtx Γ) Unit := do
  let _ ← liftGuard (evalCarrier G F assignFuel (.assign i rhs) plan known)
  evalWidthGuard policy G F guardFuel (.local i) plan known

/-- The guarded endpoint uses the same state-preserving exception bind. -/
theorem GuardM.run_bind {E : Source.Env} {Γ : Source.RCtx} {α β : Type}
    (m : GuardM E Γ α) (k : α → GuardM E Γ β)
    (initial : Source.Locals E.layout Γ × Source.St E) :
    (m >>= k).run initial = match m.run initial with
      | (.ok a, post) => (k a).run post
      | (.error why, post) => (.error why, post) := by
  rw [ExceptT.run_bind]
  show StateT.bind (ExceptT.run m) _ initial = _
  simp only [StateT.bind]
  rcases ExceptT.run m initial with ⟨result, post⟩
  cases result <;> rfl

theorem liftGuard_run {E : Source.Env} {Γ : Source.RCtx} {α : Type}
    (action : Source.EM E Γ α) (initial : Source.Locals E.layout Γ × Source.St E) :
    (liftGuard action).run initial =
      let (result, post) := action.run initial
      (result.mapError GuardFailure.source, post) := rfl

/-- Sequence observation at every assignment and guard fuel, including an
assignment that fails after child effects. No successful-run premise. -/
theorem evalAssignGuard_sequence_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr)
    (assignFuel guardFuel : Nat) (i : Idx Γ (.integer t)) (rhs : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalAssignGuard policy G F assignFuel guardFuel i rhs plan known).run initial =
      let (result, post) := (evalCarrier G F assignFuel (.assign i rhs) plan known).run initial
      match result with
      | .error why => (.error (.source why), post)
      | .ok _ =>
        (if 256 ≤ t.bits then .ok () else
          match guardFuel with
          | 0 => .error (.source .timeout)
          | _ + 1 => if t.fits (post.1.get i.erase) then .ok ()
            else .error (.rejected policy), post) := by
  unfold evalAssignGuard
  rw [GuardM.run_bind, liftGuard_run]
  generalize h : (evalCarrier G F assignFuel (.assign i rhs) plan known).run initial = result
  rcases result with ⟨result, post⟩
  cases result with
  | error why => rfl
  | ok value => exact evalWidthGuard_local_run i policy G F guardFuel plan known post

/-- Complete post-write sequence law for any RHS, including its effects and
failures. A rejected or timed-out guard keeps the actual successful assignment. -/
theorem evalAssignGuard_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (policy : GuardPolicy) (G : Source.Glob E) (F : Source.Fr)
    (n guardFuel : Nat) (i : Idx Γ (.integer t)) (rhs : Expr E Γ (.integer t))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalAssignGuard policy G F (n + 2) guardFuel i rhs plan known).run initial =
      let (result, (locals, state)) := (evalCarrier G F (n + 1) rhs plan known).run initial
      match result with
      | .error why => (.error (.source why), (locals, state))
      | .ok (.val v) =>
        (if 256 ≤ t.bits then .ok () else
          match guardFuel with
          | 0 => .error (.source .timeout)
          | _ + 1 => if t.fits ((locals.set i.erase v).get i.erase) then .ok ()
            else .error (.rejected policy), (locals.set i.erase v, state)) := by
  unfold evalAssignGuard
  rw [GuardM.run_bind]
  rw [liftGuard_run, evalCarrier_assign_integer_run]
  generalize h : (evalCarrier G F (n + 1) rhs plan known).run initial = result
  rcases result with ⟨result, locals, state⟩
  cases result with
  | error why => rfl
  | ok value => cases value with
    | val v => exact evalWidthGuard_local_run i policy G F guardFuel plan known _

/-- Actual binary evaluation retains the pair evaluator's order, fuel, errors
and complete state, then applies the native Source operator exactly once. -/
theorem evalCarrier_binary_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : IntegerOp) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F (n + 1) (.binary op a b) plan known).run initial =
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known) (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (.error why, post)
      | .ok (.val x, .val y) =>
        ((Source.binVal F.checked op.toSource x y).map Source.RVal.val, post) := by
  cases known <;>
    simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
      Source.STy.containsCalldata, Bool.false_eq_true, if_false]
  all_goals
    rw [Source.Hoare.run_bind]
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G F k a plan _) (fun k => evalCarrier G F k b plan _)).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          simp only [Source.Hoare.run_bind]
          have readRun (z : Value E.layout (.integer t)) :
              (Source.getV (.val z) : Source.EM E (eraseCtx Γ) _).run post = (.ok z, post) := rfl
          simp only [readRun]
          have liftRun : (Source.EM.lift (Source.binVal F.checked op.toSource x y) :
              Source.EM E (eraseCtx Γ) _).run post =
              (Source.binVal F.checked op.toSource x y, post) := by
            cases Source.binVal F.checked op.toSource x y <;> rfl
          rw [liftRun]
          cases Source.binVal F.checked op.toSource x y <;> rfl

/-- Full checked arithmetic run related to actual model operators. Child
executions remain the actual Source computations; this is not a two-program
simulation or a derivation of the caller's ambient mode. -/
theorem evalCarrier_checkedArithmetic_model {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : CheckedArithmetic) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G { F with checked := true } fuel (.binary op.toInteger a b) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (carrierPair G.pipeline n
          (fun k => evalCarrier G { F with checked := true } k a plan known)
          (fun k => evalCarrier G { F with checked := true } k b plan known)).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val x, .val y) =>
          (match op.evalModel t (toModel t x) (toModel t y) with
            | some v => .ok (.val (ofModel t v))
            | none => .error (op.failure y), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    rw [evalCarrier_binary_run]
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G { F with checked := true } k a plan known)
      (fun k => evalCarrier G { F with checked := true } k b plan known)).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          simp only []
          rw [checkedArithmetic_agrees]
          cases op.evalModel t (toModel t x) (toModel t y) <;> rfl

/-- Actual unchecked unsigned expression runs, including every fuel and
child failure. Successful children yield a total actual model wrapping result;
raw scope selection, narrow wrapping and child translation are not asserted. -/
theorem evalCarrier_unsignedWrapping_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (op : WrappingArithmetic) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer ⟨false, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
        plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G { F with checked := false } k a plan known)
        (fun k => evalCarrier G { F with checked := false } k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
          plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) =>
        ∃ v : Solidity.PrimTy.uint.Denote,
          op.evalModel (toModel ⟨false, bits⟩ x) (toModel ⟨false, bits⟩ y) = some v ∧
          (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
            plan known).run initial = (.ok (.val (ofModel ⟨false, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_binary_run op.toInteger G { F with checked := false }
      n a b plan known initial
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G { F with checked := false } k a plan known)
      (fun k => evalCarrier G { F with checked := false } k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hm, hs⟩ := unsignedWrapping_agrees op bits x y
          refine ⟨v, hm, ?_⟩
          simpa only [hs] using run

/-- Actual signed unchecked arithmetic with both pipeline orders, exact child
errors, all fuel values and the complete Source post-state. Raw mode selection
and correspondence of translated child programs remain downstream obligations. -/
theorem evalCarrier_signedWrapping_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (op : WrappingArithmetic) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer ⟨true, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
        plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G { F with checked := false } k a plan known)
        (fun k => evalCarrier G { F with checked := false } k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
          plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) =>
        ∃ v : Solidity.PrimTy.int.Denote,
          op.evalSigned (toModel ⟨true, bits⟩ x) (toModel ⟨true, bits⟩ y) = some v ∧
          (evalCarrier G { F with checked := false } fuel (.binary op.toInteger a b)
            plan known).run initial = (.ok (.val (ofModel ⟨true, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_binary_run op.toInteger G { F with checked := false }
      n a b plan known initial
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G { F with checked := false } k a plan known)
      (fun k => evalCarrier G { F with checked := false } k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hm, hs⟩ := signedWrapping_agrees op bits x y
          refine ⟨v, hm, ?_⟩
          simpa only [hs] using run

/-- Complete intrinsic carrier-sign cast execution: one constructor fuel tick,
then the actual child and explicit Source conversion, with no second evaluation. -/
theorem evalCarrier_sign_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (signed : Bool) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.carrierSign signed a) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (evalCarrier G F n a plan known).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val v) => (.ok (.val (carrierSignValue signed v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    cases known <;>
      simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
        Source.STy.containsCalldata, Bool.false_eq_true, if_false]
    all_goals
      rw [Source.Hoare.run_bind]
      generalize h : (evalCarrier G F n a plan _).run initial = result
      rcases result with ⟨result, post⟩
      cases result with
      | error why => rfl
      | ok value => cases value with
        | val v =>
          simp only [Source.Hoare.run_bind]
          have readRun : (Source.getV (.val v) : Source.EM E (eraseCtx Γ) _).run post =
              (.ok v, post) := rfl
          simp only [readRun]
          have castRun : (Source.EM.lift (Source.convExplicitVal
              (.int (Integer.carrier ⟨signed, t.bits⟩)) v) : Source.EM E (eraseCtx Γ) _).run post =
              (.ok (carrierSignValue signed v), post) := by
            rw [carrierSignValue_explicit]
            rfl
          rw [castRun]
          rfl

/-- Logical evaluation has one constructor tick, no pair tick, and always
starts with the left child. Short-circuiting retains that child's complete
post-state; otherwise the right child runs once from that state. -/
theorem evalCarrier_logical_run {E : Source.Env} {Γ : Ctx}
    (op : Logical) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.source .bool)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.logical op a b) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (evalCarrier G F n a plan known).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val v) =>
          if op.short (guardBool v) then (.ok (.val v), post)
          else (evalCarrier G F n b plan known).run post := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    cases known <;>
      simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
        Source.STy.containsCalldata, Bool.false_eq_true, if_false]
    all_goals
      rw [Source.Hoare.run_bind]
      generalize h : (evalCarrier G F n a plan _).run initial = result
      rcases result with ⟨result, post⟩
      clear h
      cases result with
      | error why => rfl
      | ok value => cases value with
        | val v => cases v with
          | bool value =>
            simp only [Source.Hoare.run_bind]
            have readRun : (Source.getV (.val (.bool value)) : Source.EM E (eraseCtx Γ) _).run post =
                (.ok (.bool value), post) := rfl
            rw [readRun]
            cases op <;> cases value <;> first | rfl | skip
            all_goals
              change (do
                let r ← evalCarrier G F n b plan _
                let v ← Source.getV r
                pure (Source.RVal.val v)).run post = (evalCarrier G F n b plan _).run post
              rw [Source.Hoare.run_bind]
              generalize hr : (evalCarrier G F n b plan _).run post = right
              rcases right with ⟨right, final⟩
              cases right with
              | error why => rfl
              | ok v => cases v with | val v => rfl
          | memRef h _ => cases h
          | storRef h _ => cases h
          | cdRef h _ _ => cases h

/-- Unary carrier evaluation runs its child once at the predecessor fuel,
then the actual frozen Source operator, preserving all errors and full state. -/
theorem evalCarrier_unary_run {E : Source.Env} {Γ : Ctx} {t : Integer}
    (op : IntegerUnary) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.unary op a) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (evalCarrier G F n a plan known).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val v) => ((Source.unaryVal F.checked op.toSource v).map Source.RVal.val, post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    cases known <;>
      simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
        Source.STy.containsCalldata, Bool.false_eq_true, if_false]
    all_goals
      rw [Source.Hoare.run_bind]
      generalize h : (evalCarrier G F n a plan _).run initial = result
      rcases result with ⟨result, post⟩
      cases result with
      | error why => rfl
      | ok value => cases value with
        | val v =>
          simp only [Source.Hoare.run_bind]
          have readRun : (Source.getV (.val v) : Source.EM E (eraseCtx Γ) _).run post =
              (.ok v, post) := rfl
          simp only [readRun]
          have liftRun : (Source.EM.lift (Source.unaryVal F.checked op.toSource v) :
              Source.EM E (eraseCtx Γ) _).run post =
              (Source.unaryVal F.checked op.toSource v, post) := by
            cases Source.unaryVal F.checked op.toSource v <;> rfl
          rw [liftRun]
          cases Source.unaryVal F.checked op.toSource v <;> rfl

/-- Checked signed negation uses the actual model operator after the actual
Source child. This is not a raw-mode derivation or a translated-child simulation. -/
theorem evalCarrier_checkedSignedNegation_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨true, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G { F with checked := true } fuel (.unary .neg a) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (evalCarrier G { F with checked := true } n a plan known).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val v) =>
          (match Solidity.UnOp.evalT .neg rfl (toModel ⟨true, bits⟩ v) with
            | some w => .ok (.val (ofModel ⟨true, bits⟩ w))
            | none => .error (.revert (Source.panicData .arithmetic)), post) := by
  rw [evalCarrier_unary_run]
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only
    generalize h : (evalCarrier G { F with checked := true } n a plan known).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok value => cases value with
      | val v =>
        simp only [IntegerUnary.toSource]
        rw [checkedSignedNegation_agrees bits v]
        cases Solidity.UnOp.evalT .neg rfl (toModel ⟨true, bits⟩ v) <;> rfl

/-- Actual unchecked model negation after the actual Source child, for every
fuel and carrier signedness. Child failures and complete post-state are retained;
raw-region selection and metadata narrowing are not derived by this theorem. -/
theorem evalCarrier_uncheckedNegation_model {E : Source.Env} {Γ : Ctx} (t : Integer)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer t)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G { F with checked := false } fuel (.unary .neg a)
        plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (evalCarrier G { F with checked := false } n a plan known).run initial
      match result with
      | .error why => (evalCarrier G { F with checked := false } fuel (.unary .neg a)
          plan known).run initial = (.error why, post)
      | .ok (.val v) =>
        ∃ w : t.prim.Denote, uncheckedNegationModel t (toModel t v) = some w ∧
          (evalCarrier G { F with checked := false } fuel (.unary .neg a)
            plan known).run initial = (.ok (.val (ofModel t w)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_unary_run .neg G { F with checked := false }
      (n + 1) a plan known initial
    simp only [Nat.add_one] at run
    generalize h : (evalCarrier G { F with checked := false } n a plan known).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok value => cases value with
      | val v =>
        obtain ⟨w, hm, hs⟩ := uncheckedNegation_agrees t v
        refine ⟨w, hm, ?_⟩
        simpa only [IntegerUnary.toSource, hs] using run

/-- Checked unsigned negation is actual model subtraction of the operand from
zero after the actual Source child. Every fuel, child error, arithmetic panic and
complete post-state is retained; raw-region mode selection remains downstream. -/
theorem evalCarrier_checkedUnsignedNegation_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨false, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G { F with checked := true } fuel (.unary .neg a) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (evalCarrier G { F with checked := true } n a plan known).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val v) =>
          (match CheckedArithmetic.sub.evalModel ⟨false, bits⟩
              (toModel (D := E.layout) ⟨false, bits⟩ (.int 0 (Source.IntTy.u256.wrap_mem 0)))
              (toModel ⟨false, bits⟩ v) with
            | some w => .ok (.val (ofModel ⟨false, bits⟩ w))
            | none => .error (.revert (Source.panicData .arithmetic)), post) := by
  rw [evalCarrier_unary_run]
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only
    generalize h : (evalCarrier G { F with checked := true } n a plan known).run initial = result
    rcases result with ⟨result, post⟩
    cases result with
    | error why => rfl
    | ok value => cases value with
      | val v =>
        simp only [IntegerUnary.toSource]
        rw [checkedUnsignedNegation_agrees bits v]
        cases CheckedArithmetic.sub.evalModel ⟨false, bits⟩
              (toModel (D := E.layout) ⟨false, bits⟩ (.int 0 (Source.IntTy.u256.wrap_mem 0)))
              (toModel ⟨false, bits⟩ v) <;> rfl

/-- Actual model unsigned complement after one Source child execution, with
all fuel, exact child failures and complete post-state. Ambient checkedness is
preserved; this is a full-carrier law, not metadata-width truncation. -/
theorem evalCarrier_unsignedComplement_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨false, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.unary .bitNot a) plan known).run initial =
        (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (evalCarrier G F n a plan known).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.unary .bitNot a) plan known).run initial =
          (.error why, post)
      | .ok (.val v) =>
        ∃ w : Solidity.PrimTy.uint.Denote,
          Solidity.UnOp.evalT .bnot rfl (toModel ⟨false, bits⟩ v) = some w ∧
          (evalCarrier G F fuel (.unary .bitNot a) plan known).run initial =
            (.ok (.val (ofModel ⟨false, bits⟩ w)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_unary_run .bitNot G F (n + 1) a plan known initial
    simp only [Nat.add_one] at run
    generalize h : (evalCarrier G F n a plan known).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok value => cases value with
      | val v =>
        obtain ⟨w, hm, hs⟩ := unsignedComplement_agrees bits F.checked v
        refine ⟨w, hm, ?_⟩
        simpa only [IntegerUnary.toSource, hs] using run

/-- Actual model signed complement after one Source child execution, with
all fuel, exact child failures and complete post-state. Ambient checkedness is
preserved; this is a full-carrier law, not metadata-width truncation. -/
theorem evalCarrier_signedComplement_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨true, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.unary .bitNot a) plan known).run initial =
        (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (evalCarrier G F n a plan known).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.unary .bitNot a) plan known).run initial =
          (.error why, post)
      | .ok (.val v) =>
        ∃ w : Solidity.PrimTy.int.Denote,
          signedComplementModel (toModel ⟨true, bits⟩ v) = some w ∧
          (evalCarrier G F fuel (.unary .bitNot a) plan known).run initial =
            (.ok (.val (ofModel ⟨true, bits⟩ w)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_unary_run .bitNot G F (n + 1) a plan known initial
    simp only [Nat.add_one] at run
    generalize h : (evalCarrier G F n a plan known).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok value => cases value with
      | val v =>
        obtain ⟨w, hm, hs⟩ := signedComplement_agrees bits F.checked v
        refine ⟨w, hm, ?_⟩
        simpa only [IntegerUnary.toSource, hs] using run

/-- Actual model unsigned bitwise operations after actual Source child execution:
all fuel, both pipeline orders, exact failures and complete post-state. Ambient
checkedness is preserved; raw-mode and translated-child correspondence are separate. -/
theorem evalCarrier_unsignedBitwise_model {E : Source.Env} {Γ : Ctx} (bits : Nat)
    (op : Bitwise) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a b : Expr E Γ (.integer ⟨false, bits⟩)) (plan : Source.FailureExecution.RuntimePlan)
    (known : Bool) (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.binary op.toInteger a b)
        plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.binary op.toInteger a b)
          plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) =>
        ∃ v : Solidity.PrimTy.uint.Denote,
          op.evalModel (toModel ⟨false, bits⟩ x) (toModel ⟨false, bits⟩ y) = some v ∧
          (evalCarrier G F fuel (.binary op.toInteger a b)
            plan known).run initial = (.ok (.val (ofModel ⟨false, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_binary_run op.toInteger G F
      n a b plan known initial
    generalize h : (carrierPair G.pipeline n
      (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hm, hs⟩ := unsignedBitwise_agrees op bits F.checked x y
          refine ⟨v, hm, ?_⟩
          simpa only [hs] using run

/-- Shift evaluation retains the actual pair order and fuel, then converts the
amount and executes the frozen operator. Every failure keeps the complete child
post-state; no metadata-fit or successful-amount premise is imposed. -/
theorem evalCarrier_shift_run {E : Source.Env} {Γ : Ctx} {t : Integer} {σ : Ty}
    (op : Shift) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer t)) (b : Expr E Γ σ) (amount : σ.erase.isAmount = true)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.shift op a b amount) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (carrierPair G.pipeline n
          (fun k => evalCarrier G F k a plan known)
          (fun k => evalCarrier G F k b plan known)).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val x, k) =>
          ((k.amount >>= fun n =>
            (Source.shiftVal F.checked op.toSource n x).map Source.RVal.val), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases known <;>
      simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
        Source.STy.containsCalldata, Bool.false_eq_true, if_false]
    all_goals
      rw [Source.Hoare.run_bind]
      generalize h : (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan _)
        (fun k => evalCarrier G F k b plan _)).run initial = result
      rcases result with ⟨result, post⟩
      cases result with
      | error why => rfl
      | ok pair =>
        rcases pair with ⟨x, k⟩
        cases x with
        | val x =>
          cases hk : k.amount with
          | error why => simp only [hk]; rfl
          | ok count =>
            simp only [hk]
            change ((Source.EM.lift (Source.shiftVal F.checked op.toSource count x) >>=
              fun v => pure (Source.RVal.val v)) : Source.EM E (eraseCtx Γ) _).run post =
              ((Source.shiftVal F.checked op.toSource count x).map Source.RVal.val, post)
            cases Source.shiftVal F.checked op.toSource count x <;> rfl

/-- Power evaluation retains the actual pair order and fuel, then converts the
amount and executes the frozen operator. Every failure keeps the complete child
post-state; no metadata-fit or successful-amount premise is imposed. -/
theorem evalCarrier_power_run {E : Source.Env} {Γ : Ctx} {t : Integer} {σ : Ty}
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer t)) (b : Expr E Γ σ) (amount : σ.erase.isAmount = true)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    (evalCarrier G F fuel (.power a b amount) plan known).run initial =
      match fuel with
      | 0 => (.error .timeout, initial)
      | n + 1 =>
        let (result, post) := (carrierPair G.pipeline n
          (fun k => evalCarrier G F k a plan known)
          (fun k => evalCarrier G F k b plan known)).run initial
        match result with
        | .error why => (.error why, post)
        | .ok (.val x, k) =>
          ((k.amount >>= fun n =>
            (Source.shiftVal F.checked .exp n x).map Source.RVal.val), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    cases known <;>
      simp only [evalCarrier, carrierStep, Source.withLibraryCalldata, Ty.erase,
        Source.STy.containsCalldata, Bool.false_eq_true, if_false]
    all_goals
      rw [Source.Hoare.run_bind]
      generalize h : (carrierPair G.pipeline n
        (fun k => evalCarrier G F k a plan _)
        (fun k => evalCarrier G F k b plan _)).run initial = result
      rcases result with ⟨result, post⟩
      cases result with
      | error why => rfl
      | ok pair =>
        rcases pair with ⟨x, k⟩
        cases x with
        | val x =>
          cases hk : k.amount with
          | error why => simp only [hk]; rfl
          | ok count =>
            simp only [hk]
            change ((Source.EM.lift (Source.shiftVal F.checked .exp count x) >>=
              fun v => pure (Source.RVal.val v)) : Source.EM E (eraseCtx Γ) _).run post =
              ((Source.shiftVal F.checked .exp count x).map Source.RVal.val, post)
            cases Source.shiftVal F.checked .exp count x <;> rfl

/-- Actual model left shift after actual unsigned Source children. This retains
all fuel/errors/post-state; independent target children are a separate obligation. -/
theorem evalCarrier_unsignedShiftLeft_model {E : Source.Env} {Γ : Ctx}
    (bits amountBits : Nat) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨false, bits⟩)) (b : Expr E Γ (.integer ⟨false, amountBits⟩))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.shift .shl a b rfl) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.shift .shl a b rfl) plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) => ∃ v : Solidity.PrimTy.uint.Denote,
        unsignedShiftLeftModel (toModel ⟨false, bits⟩ x) (toModel ⟨false, amountBits⟩ y) = some v ∧
        (evalCarrier G F fuel (.shift .shl a b rfl) plan known).run initial =
          (.ok (.val (ofModel ⟨false, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_shift_run .shl G F (n + 1) a b rfl plan known initial
    simp only [Nat.add_one] at run
    generalize h : (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hm, hs⟩ := unsignedShiftLeft_agrees bits F.checked x (toModel ⟨false, amountBits⟩ y)
          refine ⟨v, hm, ?_⟩
          simp only [unsignedCarrier_amount, Shift.toSource] at run
          change _ = ((Source.shiftVal F.checked .shl (toModel ⟨false, amountBits⟩ y).val.toNat x).map Source.RVal.val, post) at run
          rw [hs] at run; exact run

/-- Actual Source amount-expression evaluation followed by total count encoding
and actual model left shift. This does not evaluate translated target children. -/
theorem evalCarrier_unsignedShiftLeft_nat_model {E : Source.Env} {Γ : Ctx} {σ : Ty}
    (bits : Nat) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨false, bits⟩)) (b : Expr E Γ σ)
    (amount : σ.erase.isAmount = true) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial = (.error why, post)
      | .ok (.val x, k) =>
        match k.amount with
        | .error why => (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial = (.error why, post)
        | .ok count => ∃ v : Solidity.PrimTy.uint.Denote,
          unsignedShiftLeftModel (toModel ⟨false, bits⟩ x) (leftShiftAmount count) = some v ∧
          (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial =
            (.ok (.val (ofModel ⟨false, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_shift_run .shl G F (n + 1) a b amount plan known initial
    simp only [Nat.add_one] at run
    generalize h : (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, k⟩
      cases x with
      | val x =>
        cases hk : k.amount with
        | error why => simpa only [hk] using run
        | ok count =>
          simp only [hk]
          obtain ⟨v, hm, hs⟩ := unsignedShiftLeft_nat_agrees bits F.checked x count
          refine ⟨v, hm, ?_⟩
          simp only [hk, Shift.toSource] at run
          change _ = ((Source.shiftVal F.checked .shl count x).map Source.RVal.val, post) at run
          rw [hs] at run; exact run

/-- Actual model right shift with the Source arithmetic-shift spelling after actual unsigned Source children. This retains
all fuel/errors/post-state; independent target children are a separate obligation. -/
theorem evalCarrier_unsignedShiftRight_sar_model {E : Source.Env} {Γ : Ctx}
    (bits amountBits : Nat) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨false, bits⟩)) (b : Expr E Γ (.integer ⟨false, amountBits⟩))
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.shift .sar a b rfl) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.shift .sar a b rfl) plan known).run initial = (.error why, post)
      | .ok (.val x, .val y) => ∃ v : Solidity.PrimTy.uint.Denote,
        unsignedShiftRightModel (toModel ⟨false, bits⟩ x) (toModel ⟨false, amountBits⟩ y) = some v ∧
        (evalCarrier G F fuel (.shift .sar a b rfl) plan known).run initial =
          (.ok (.val (ofModel ⟨false, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_shift_run .sar G F (n + 1) a b rfl plan known initial
    simp only [Nat.add_one] at run
    generalize h : (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, y⟩
      cases x with
      | val x => cases y with
        | val y =>
          obtain ⟨v, hm, hs⟩ := unsignedShiftRight_sar_agrees bits F.checked x (toModel ⟨false, amountBits⟩ y)
          refine ⟨v, hm, ?_⟩
          simp only [unsignedCarrier_amount, Shift.toSource] at run
          change _ = ((Source.shiftVal F.checked .sar (toModel ⟨false, amountBits⟩ y).val.toNat x).map Source.RVal.val, post) at run
          rw [hs] at run; exact run

/-- Actual Source amount-expression evaluation followed by total count encoding
and actual model unsigned arithmetic right shift. This does not evaluate translated target children. -/
theorem evalCarrier_unsignedShiftRight_sar_nat_model {E : Source.Env} {Γ : Ctx} {σ : Ty}
    (bits : Nat) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨false, bits⟩)) (b : Expr E Γ σ)
    (amount : σ.erase.isAmount = true) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial = (.error why, post)
      | .ok (.val x, k) =>
        match k.amount with
        | .error why => (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial = (.error why, post)
        | .ok count => ∃ v : Solidity.PrimTy.uint.Denote,
          unsignedShiftRightModel (toModel ⟨false, bits⟩ x) (rightShiftAmount count) = some v ∧
          (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial =
            (.ok (.val (ofModel ⟨false, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_shift_run .sar G F (n + 1) a b amount plan known initial
    simp only [Nat.add_one] at run
    generalize h : (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, k⟩
      cases x with
      | val x =>
        cases hk : k.amount with
        | error why => simpa only [hk] using run
        | ok count =>
          simp only [hk]
          obtain ⟨v, hm, hs⟩ := unsignedShiftRight_sar_nat_agrees bits F.checked x count
          refine ⟨v, hm, ?_⟩
          simp only [hk, Shift.toSource] at run
          change _ = ((Source.shiftVal F.checked .sar count x).map Source.RVal.val, post) at run
          rw [hs] at run; exact run

/-- Actual Source amount-expression evaluation followed by total count encoding
and actual signed model arithmetic right shift. This does not evaluate translated target children. -/
theorem evalCarrier_signedShiftRight_nat_model {E : Source.Env} {Γ : Ctx} {σ : Ty}
    (bits : Nat) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨true, bits⟩)) (b : Expr E Γ σ)
    (amount : σ.erase.isAmount = true) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial = (.error why, post)
      | .ok (.val x, k) =>
        match k.amount with
        | .error why => (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial = (.error why, post)
        | .ok count => ∃ v : Solidity.PrimTy.int.Denote,
          signedShiftRightModel (toModel ⟨true, bits⟩ x) count = some v ∧
          (evalCarrier G F fuel (.shift .sar a b amount) plan known).run initial =
            (.ok (.val (ofModel ⟨true, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_shift_run .sar G F (n + 1) a b amount plan known initial
    simp only [Nat.add_one] at run
    generalize h : (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, k⟩
      cases x with
      | val x =>
        cases hk : k.amount with
        | error why => simpa only [hk] using run
        | ok count =>
          simp only [hk]
          obtain ⟨v, hm, hs⟩ := signedShiftRight_nat_agrees bits F.checked x count
          refine ⟨v, hm, ?_⟩
          simp only [hk, Shift.toSource] at run
          change _ = ((Source.shiftVal F.checked .sar count x).map Source.RVal.val, post) at run
          rw [hs] at run; exact run

/-- Actual Source amount-expression evaluation followed by total count encoding
and actual model signed left-shift composition. This does not evaluate translated target children. -/
theorem evalCarrier_signedShiftLeft_nat_model {E : Source.Env} {Γ : Ctx} {σ : Ty}
    (bits : Nat) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨true, bits⟩)) (b : Expr E Γ σ)
    (amount : σ.erase.isAmount = true) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial = (.error why, post)
      | .ok (.val x, k) =>
        match k.amount with
        | .error why => (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial = (.error why, post)
        | .ok count => ∃ v : Solidity.PrimTy.int.Denote,
          signedShiftLeftModel (toModel ⟨true, bits⟩ x) count = some v ∧
          (evalCarrier G F fuel (.shift .shl a b amount) plan known).run initial =
            (.ok (.val (ofModel ⟨true, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_shift_run .shl G F (n + 1) a b amount plan known initial
    simp only [Nat.add_one] at run
    generalize h : (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, k⟩
      cases x with
      | val x =>
        cases hk : k.amount with
        | error why => simpa only [hk] using run
        | ok count =>
          simp only [hk]
          obtain ⟨v, hm, hs⟩ := signedShiftLeft_nat_agrees bits F.checked x count
          refine ⟨v, hm, ?_⟩
          simp only [hk, Shift.toSource] at run
          change _ = ((Source.shiftVal F.checked .shl count x).map Source.RVal.val, post) at run
          rw [hs] at run; exact run

/-- Actual Source amount-expression evaluation followed by total count encoding
and actual model signed logical-right-shift composition. This does not evaluate translated target children. -/
theorem evalCarrier_signedLogicalShiftRight_nat_model {E : Source.Env} {Γ : Ctx} {σ : Ty}
    (bits : Nat) (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (a : Expr E Γ (.integer ⟨true, bits⟩)) (b : Expr E Γ σ)
    (amount : σ.erase.isAmount = true) (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (initial : Source.Locals E.layout (eraseCtx Γ) × Source.St E) :
    match fuel with
    | 0 => (evalCarrier G F fuel (.shift .shr a b amount) plan known).run initial = (.error .timeout, initial)
    | n + 1 =>
      let (result, post) := (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
        (fun k => evalCarrier G F k b plan known)).run initial
      match result with
      | .error why => (evalCarrier G F fuel (.shift .shr a b amount) plan known).run initial = (.error why, post)
      | .ok (.val x, k) =>
        match k.amount with
        | .error why => (evalCarrier G F fuel (.shift .shr a b amount) plan known).run initial = (.error why, post)
        | .ok count => ∃ v : Solidity.PrimTy.int.Denote,
          signedLogicalShiftRightModel (toModel ⟨true, bits⟩ x) count = some v ∧
          (evalCarrier G F fuel (.shift .shr a b amount) plan known).run initial =
            (.ok (.val (ofModel ⟨true, bits⟩ v)), post) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_one]
    have run := evalCarrier_shift_run .shr G F (n + 1) a b amount plan known initial
    simp only [Nat.add_one] at run
    generalize h : (carrierPair G.pipeline n (fun k => evalCarrier G F k a plan known)
      (fun k => evalCarrier G F k b plan known)).run initial = result at run ⊢
    rcases result with ⟨result, post⟩
    cases result with
    | error why => exact run
    | ok pair =>
      rcases pair with ⟨x, k⟩
      cases x with
      | val x =>
        cases hk : k.amount with
        | error why => simpa only [hk] using run
        | ok count =>
          simp only [hk]
          obtain ⟨v, hm, hs⟩ := signedLogicalShiftRight_nat_agrees bits F.checked x count
          refine ⟨v, hm, ?_⟩
          simp only [hk, Shift.toSource] at run
          change _ = ((Source.shiftVal F.checked .shr count x).map Source.RVal.val, post) at run
          rw [hs] at run; exact run

/-- Exact-type context embedding is administrative: it preserves fuel, actual
errors and complete global post-state, writing back only selected local slots. -/
theorem evalCarrier_embed_run {E : Source.Env} {Γ Δ : Ctx} {τ : Ty}
    (selection : Embedding Γ Δ) (inner : Expr E Γ τ)
    (G : Source.Glob E) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (outer : Source.Locals E.layout (eraseCtx Δ)) (state : Source.St E) :
    (evalCarrier G F fuel (.embed selection inner) plan known).run (outer, state) =
      let (result, (post, state')) :=
        (evalCarrier G F fuel inner plan known).run (selection.project outer, state)
      (result, (selection.writeback outer post, state')) := rfl

/-- Actual Source typing and evaluation transport through an exact mixed-context
selection, with no administrative fuel tick and no success-only restriction. -/
theorem liftTyped_embed_evalCarrier {C : Source.Ctx} {term : Source.Syn .expr}
    {τ : Source.STy} {Δ : Ctx} (d : Source.Typed C term τ)
    (selection : Embedding (C.tys.map Ty.source) Δ)
    (G : Source.Glob C.env) (F : Source.Fr) (fuel : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool)
    (outer : Source.Locals C.env.layout (eraseCtx Δ)) (state : Source.St C.env) :
    (evalCarrier G F fuel (.embed selection (liftTyped d)) plan known).run (outer, state) =
      let (result, (post, state')) := (Source.evalE G F fuel d.toR plan known).run
        ((eraseCtx_source C.tys) ▸ selection.project outer, state)
      (result, (selection.writeback outer ((eraseCtx_source C.tys).symm ▸ post), state')) := by
  have cancel {Γ Λ : Source.RCtx} (h : Γ = Λ) (v : Source.Locals C.env.layout Γ) :
      h.symm ▸ (h ▸ v) = v := by cases h; rfl
  have run := liftTyped_evalCarrier d G F fuel plan known
    ((eraseCtx_source C.tys) ▸ selection.project outer) state
  simp only [cancel] at run
  rw [evalCarrier_embed_run, run]
  rcases (Source.evalE G F fuel d.toR plan known).run
    ((eraseCtx_source C.tys) ▸ selection.project outer, state) with ⟨result, post, state'⟩
  rfl

end Solidity.Source.ModelWidthV2
