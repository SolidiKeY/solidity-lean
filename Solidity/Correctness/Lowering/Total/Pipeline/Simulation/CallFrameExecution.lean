import Solidity.Source.AssumptionV2.Recursive
import Solidity.Semantics.Run

/-! Exact result equations for one internal call, on both sides of the
loop-lowering simulation (w3l-call-frame-execution).

* `SourceCall`: the recursive Source family's call expression. Arguments run
  left to right, each converted before the next is read; the callee frame is
  entered on empty locals with the parameters and zeroed returns bound; the
  body result is delivered through the return slots; the caller's locals are
  restored at exit. Events and every other global effect travel in the state.
* `IntrinsicCall`: `Stmt.call`/`Stmt.callRec` over any body `Prog`, which is
  where the renamed, return-lowered callee sits; it runs in the frame
  `rs ++ ps`, the return slots are read below the callee's locals, and those
  locals are dropped.
* `related`: both equations composed on the path where arguments and zeroing
  succeed. The callee body enters only as the named hypothesis `body`; the
  relations are parameters. A `callRec` is the same after `callRec_run`.

The Source equations are at known calldata (`known = true`; `expression_eq`
holds for both). No link to `calleeBody`'s actual output is proved here.

Nothing here mentions a decoder or a state relation, and nothing proves
`Solidity.Goals.lowerLoopsCorrect`. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

namespace SourceCall

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γ Δ : RCtx} {α : Type}

/-- Frame exit: the callee's result and global state, on the caller's locals. -/
def exit (outer : Locals E.layout Γ) (r : Result E [] α) : Result E Γ α :=
  (r.1, (outer, r.2.2))

/-- A call expression's result from its arguments' and its callee's runs. -/
def call {ps rs : List STy} (arguments : AM E Γ (Vals E.layout ps))
    (internal : Vals E.layout ps → AM E [] (RVal E.layout (.ret rs))) (st : AssumptionV2.State E Γ) :
    Result E Γ (RVal E.layout (.ret rs)) :=
  match arguments.run st with
  | (.ok vs, after) => exit after.1 ((internal vs).run (L0 E, after.2))
  | (.error why, after) => (.error why, after)

/-- One converted argument, then the rest: the left-to-right order. -/
def argument {τ σ : STy} {τs : List STy} (first : AM E Γ (RVal E.layout σ))
    (convert : RVal E.layout σ → AM E Γ (Source.Val E.layout τ)) (rest : AM E Γ (Vals E.layout τs))
    (st : AssumptionV2.State E Γ) : Result E Γ (Vals E.layout (τ :: τs)) :=
  match first.run st with
  | (.error why, after) => (.error why, after)
  | (.ok value, s₁) =>
    match (convert value).run s₁ with
    | (.error why, after) => (.error why, after)
    | (.ok v, s₂) =>
      match rest.run s₂ with
      | (.error why, after) => (.error why, after)
      | (.ok vs, s₃) => (.ok (.cons v vs), s₃)

/-- Return-value delivery: the slots read from the frame the body left. -/
def deliver (rs : List STy) (r : Result E [] (Locals E.layout Δ)) :
    Result E [] (RVal E.layout (.ret rs)) :=
  match r with
  | (.error why, st) => (.error why, st)
  | (.ok frame, st) =>
    match retVals frame 0 rs with
    | .ok out => (.ok (mkRet rs out), st)
    | .error why => (.error (.source why), st)

/-- Frame entry: the return slots zeroed (which may halt), then the body. -/
def enter (n : Nat) (rs : List STy)
    (body : Vals E.layout rs → AssumptionV2.State E [] → Result E [] (Locals E.layout Δ)) (st : AssumptionV2.State E []) :
    Result E [] (RVal E.layout (.ret rs)) :=
  match (zeroVals n rs).run st with
  | (.ok rv, after) => deliver rs (body rv after)
  | (.error why, after) => (.error (.source why), after)

/-- A body without modifiers: normal completion restores the frame's scope,
an early `return` keeps the frame as it stands, a stray jump is stuck. -/
def bodyExit (r : Result E [] (Source.Out E.layout Γ Δ)) : Result E [] (Locals E.layout Γ) :=
  match r with
  | (.error why, st) => (.error why, st)
  | (.ok (.ret frame), st) => (.ok frame, st)
  | (.ok (.normal next), st) =>
    (match next.restore Γ with | .ok frame => .ok frame | .error why => .error (.source why), st)
  | (.ok (.brk _), st) | (.ok (.cont _), st) => (.error (.source (.stuck "break outside a loop")), st)

theorem sub_run (locals : Locals E.layout Δ) (action : AM E Δ α) (st : AssumptionV2.State E Γ) :
    (AM.sub locals action).run st = match action.run (locals, st.2) with
      | (.ok value, (next, after)) => (.ok (value, next), (st.1, after))
      | (.error why, (_, after)) => (.error why, (st.1, after)) := rfl

theorem expression_eq (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (calls : ExpressionCalls E)
    (path : List Nat) {ps rs : List STy} (d : Decl) (hs : d.fnSig E = some (ps, rs))
    (args : RConvArgs E Γ ps) :
    ExpressionStep.run G F n known calls path (.call d hs args) =
      AM.withLibraryCalldata known (.ret rs) (do
        let vs ← calls.arguments (path ++ [0]) (.converted args)
        let (r, _) ← AM.sub (L0 E) (calls.internal (path ++ [1]) d vs rs)
        return r) := rfl

/-- The call expression: arguments in the caller, the callee on empty locals,
the caller's locals back at exit, on success and on every halt. -/
theorem expression_run (G : Glob E) (F : Fr) (n : Nat) (calls : ExpressionCalls E)
    (path : List Nat) {ps rs : List STy} (d : Decl) (hs : d.fnSig E = some (ps, rs))
    (args : RConvArgs E Γ ps) (st : AssumptionV2.State E Γ) :
    (ExpressionStep.run G F n true calls path (.call d hs args)).run st =
      call (calls.arguments (path ++ [0]) (.converted args))
        (fun vs => calls.internal (path ++ [1]) d vs rs) st := by
  rw [expression_eq]
  change (calls.arguments (path ++ [0]) (.converted args) >>= _).run st = _
  rw [AM.run_bind, call]
  rcases calls.arguments (path ++ [0]) (.converted args) |>.run st with ⟨_ | vs, outer, global⟩
  · rfl
  · change (AM.sub (L0 E) (calls.internal (path ++ [1]) d vs rs) >>= _).run (outer, global) = _
    rw [AM.run_bind, sub_run]
    dsimp only
    rcases (calls.internal (path ++ [1]) d vs rs).run (L0 E, global) with ⟨_ | r, next, after⟩ <;> rfl

theorem converted_nil (F : Fr) (n : Nat) (handle : ArgumentHandler E Γ) (path : List Nat)
    (st : AssumptionV2.State E Γ) :
    (ArgumentStep.converted F n handle path .nil).run st = (.ok .nil, st) := rfl

theorem converted_cons (F : Fr) (n : Nat) (handle : ArgumentHandler E Γ) (path : List Nat)
    {σ τ : STy} {τs : List STy} (e : RExpr E Γ σ) (c : σ.implicit E.isBase E.mapFree τ = true)
    (rest : RConvArgs E Γ τs) (st : AssumptionV2.State E Γ) :
    (ArgumentStep.converted F n handle path (.cons e c rest)).run st =
      argument (handle (path ++ [0]) (.expr e))
        (fun value => AM.lift (do getV (← convRV F n τ value)))
        (handle (path ++ [1]) (.converted rest)) st := by
  change (handle (path ++ [0]) (.expr e) >>= _).run st = _
  rw [AM.run_bind, argument]
  rcases (handle (path ++ [0]) (.expr e)).run st with ⟨_ | value, s₁⟩
  · rfl
  · change (AM.lift (do getV (← convRV F n τ value)) >>= _).run s₁ = _
    rw [AM.run_bind]
    dsimp only
    rcases (AM.lift (do getV (← convRV F n τ value)) : AM E Γ _).run s₁ with ⟨_ | v, s₂⟩
    · rfl
    · change (handle (path ++ [1]) (.converted rest) >>= _).run s₂ = _
      rw [AM.run_bind]
      dsimp only
      rcases (handle (path ++ [1]) (.converted rest)).run s₂ with ⟨_ | vs, s₃⟩ <;> rfl

theorem internal_missing (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (body : BodyCall G)
    (path : List Nat) (d : Decl) {ps : List STy} (vs : Vals E.layout ps) (rs : List STy)
    (missing : G.prog.body (G.dispatchFn F.contract d) = none) (st : AssumptionV2.State E []) :
    (InternalStep.run G F n known body path d vs rs).run st =
      (.error (.source (.stuck "function without a body")), st) := by
  unfold InternalStep.run
  split
  · rfl
  · next found => rw [missing] at found; cases found

theorem internal_mismatch (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (body : BodyCall G)
    (path : List Nat) (d : Decl) {ps : List STy} (vs : Vals E.layout ps) (rs : List STy)
    {b : RBody E} (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) ≠ b.locals) (st : AssumptionV2.State E []) :
    (InternalStep.run G F n known body path d vs rs).run st =
      match (zeroVals n rs).run st with
      | (.ok _, after) => (.error (.source (.stuck "call frame")), after)
      | (.error why, after) => (.error (.source why), after) := by
  unfold InternalStep.run
  split
  · next missing => rw [found] at missing; cases missing
  · next b' found' =>
    obtain rfl : b = b' := Option.some.inj (found.symm.trans found')
    change (AM.lift (zeroVals n rs) >>= _).run st = _
    rw [AM.run_bind, AM.lift_run]
    rcases (zeroVals n rs).run st with ⟨_ | rv, after⟩
    · rfl
    · simp only [AM.inject, dif_neg frame]; rfl

/-- Frame entry, body and delivery of an internal call that reaches its body:
parameters and zeroed returns bound over empty locals, `checked` restored. -/
theorem internal_run (G : Glob E) (F : Fr) (n : Nat) (known : Bool) (body : BodyCall G)
    (path : List Nat) (d : Decl) {ps : List STy} (vs : Vals E.layout ps) (rs : List STy)
    {b : RBody E} (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (st : AssumptionV2.State E []) :
    (InternalStep.run G F n known body path d vs rs).run st =
      enter n rs (fun rv after => (body (path ++ [0]) { F with checked := true } known
        (G.dispatchFn F.contract d) b found (frame ▸ rv.onto (vs.onto (L0 E)))).run after) st := by
  unfold InternalStep.run
  split
  · next missing => rw [found] at missing; cases missing
  · next b' found' =>
    obtain rfl : b = b' := Option.some.inj (found.symm.trans found')
    change (AM.lift (zeroVals n rs) >>= _).run st = _
    rw [AM.run_bind, AM.lift_run, enter]
    rcases (zeroVals n rs).run st with ⟨_ | rv, after⟩
    · rfl
    · simp only [AM.inject, dif_pos frame]
      rw [AM.run_bind]
      rcases (body (path ++ [0]) { F with checked := true } known (G.dispatchFn F.contract d) b
        found' (frame ▸ rv.onto (vs.onto (L0 E)))).run after with ⟨_ | l', exited⟩
      · rfl
      · change (AM.lift (EM.lift (retVals l' 0 rs)) >>= _).run exited = _
        rw [AM.run_bind, deliver.eq_def]
        dsimp only
        cases retVals l' 0 rs <;> rfl

/-- The body of a callee without modifiers. -/
theorem modifiers_nil (G : Glob E) (F : Fr) (program : Program G.prog) (ops : ModifierCalls E)
    (b : RBody E) (decorated : Body b) (locals : Locals E.layout b.locals)
    (bodyPath modsPath : List Nat) (calls : List Decl) (st : AssumptionV2.State E []) :
    (ModifierStep.run G F program ops b decorated [] locals bodyPath modsPath calls).run st =
      bodyExit ((ops.items bodyPath calls b.ps.length none decorated.items locals).run st) := by
  change (ops.items bodyPath calls b.ps.length none decorated.items locals >>= _).run st = _
  rw [AM.run_bind, bodyExit.eq_def]
  rcases (ops.items bodyPath calls b.ps.length none decorated.items locals).run st with
    ⟨_ | out, after⟩
  · rfl
  · cases out with
    | normal next =>
      change AM.inject ((EM.lift (next.restore _)).run after) = (_, after)
      cases next.restore b.locals <;> rfl
    | _ => rfl

/-- The recursive family's call at fuel `n + 2`: its arguments and its callee
are the family one level down, whose body is the family two levels down. -/
theorem family_run (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (path : List Nat) (calls : List Decl) {ps rs : List STy} (d : Decl)
    (hs : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) (st : AssumptionV2.State E Γ) :
    ((family G program plan (n + 2)).expression F true path calls (.call d hs args)).run st =
      call ((family G program plan (n + 1)).converted F true (path ++ [0]) calls args)
        (fun vs => InternalStep.run G F n true ((family G program plan n).bodyCall G program calls)
          (path ++ [1]) d vs rs) st :=
  expression_run G F (n + 1) _ path d hs args st

/-- The family's body call with no modifiers is `bodyExit` of the items one
level down, so `internal_run` continues into `modifiers_nil`. -/
theorem family_body_nil (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (path : List Nat)
    (cs : List Decl) (F : Fr) (d : Decl) (b : RBody E) (found : G.prog.body d = some b)
    (none : b.mods = []) (locals : Locals E.layout b.locals) (st : AssumptionV2.State E []) :
    (((family G program plan (n + 1)).bodyCall G program cs) path F true d b found
      locals).run st = bodyExit (((family G program plan n).items F true (path ++ [0])
        (cs ++ [d]) b.ps.length .none (program.body d b found).items locals).run st) := by
  change (ModifierStep.run G F program _ b _ b.mods locals _ _ _).run st = _
  rw [none]
  exact modifiers_nil G F program _ b _ locals _ _ _ st

/-- Exhaustion: a callee whose body has no fuel times out after the zeroing,
in the state it left. `timeout` is Source's only non-terminating result. -/
theorem family_timeout (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (F : Fr) (path : List Nat)
    (calls : List Decl) (d : Decl) {ps : List STy} (vs : Vals E.layout ps) (rs : List STy)
    {b : RBody E} (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (st : AssumptionV2.State E []) :
    (InternalStep.run G F n true ((family G program plan 0).bodyCall G program calls)
      path d vs rs).run st =
      match (zeroVals n rs).run st with
      | (.ok _, after) => (.error (.source .timeout), after)
      | (.error why, after) => (.error (.source why), after) := by
  rw [internal_run G F n true _ path d vs rs found frame, enter]
  rcases (zeroVals n rs).run st with ⟨_ | rv, after⟩ <;> rfl

end SourceCall

namespace IntrinsicCall

variable {C : Contract} {Γ Γ' ps rs Γf : Ctx}

/-- Frame exit: a halt of the body is the call's; otherwise the return slots
are read below the callee's locals (`TEnv.drop hb`, return flags included),
which end here, and the caller's locals come back over the grown heap. -/
def exit (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (o₁ : Out C σ.H (rs ++ ps)) : TRes (Out C o₁.st.H Γf) → TRes (Out C σ.H Γ')
  | .error h => .error h
  | .ok o => .ok ⟨o.st.withEnv (ret.leaveT (TEnv.wk (o₁.ext.trans o.ext) Γ σ.env)
      (TEnv.take rs (TEnv.drop hb o.st.env))), o₁.ext.trans o.ext⟩

/-- A call's result from its arguments' result and its body's run. -/
def call (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (arguments : TRes (TEnv C σ.H ps))
    (body : (τ : State C (rs ++ ps)) → TRes (Out C τ.H Γf)) : TRes (Out C σ.H Γ') :=
  match arguments with
  | .error h => .error h
  | .ok a => exit ret hb σ (ret.enterT (σ.withEnv a)) (body (ret.enterT (σ.withEnv a)).st)

theorem call_run (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (body : Prog C (rs ++ ps) Γf) :
    Stmt.run σ (.call f args ret body) =
      call ret body.ext σ (args.evalT σ) (fun τ => Prog.run τ body) := by
  change TRun.call args ret body.ext body.runR σ = _
  unfold TRun.call call
  cases args.evalT σ with
  | error h => rfl
  | ok a =>
    change (Prog.run (ret.enterT (σ.withEnv a)).st body >>= _) =
      exit ret body.ext σ _ (Prog.run (ret.enterT (σ.withEnv a)).st body)
    cases Prog.run (ret.enterT (σ.withEnv a)).st body <;> rfl

/-- A recursive call keeps its frame depth `d` and runs as the call of the
frame below it. -/
theorem callRec_run (σ : State C Γ) (f : Name) (d : Nat) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') (body : Unit → Prog C (rs ++ ps) (rs ++ ps)) :
    Stmt.run σ (.callRec f d args ret body) =
      call ret (body ()).ext σ (args.evalT σ) (fun τ => Prog.run τ (body ())) :=
  call_run σ f args ret (body ())

/-- With frames left, the unrolled body is one `step` on the frame below. -/
theorem unrolled_frame (σ : State C Γ) (f : Name) (d : Nat) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ')
    (step : Nat → (Unit → Prog C (rs ++ ps) (rs ++ ps)) → Prog C (rs ++ ps) (rs ++ ps)) :
    Stmt.run σ (.callRec f (d + 1) args ret fun _ => recUnroll Prog.recBase step (d + 1)) =
      call ret (step d fun _ => recUnroll Prog.recBase step d).ext σ (args.evalT σ)
        (fun τ => Prog.run τ (step d fun _ => recUnroll Prog.recBase step d)) :=
  callRec_run σ f (d + 1) args ret _

/-- Exhaustion: the bottom frame halts `exhausted` once the arguments are
read, a result distinct from `diverge` (which `call_halt` passes through). -/
theorem unrolled_bottom (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (step : Nat → (Unit → Prog C (rs ++ ps) (rs ++ ps)) → Prog C (rs ++ ps) (rs ++ ps)) :
    Stmt.run σ (.callRec f 0 args ret fun _ => recUnroll Prog.recBase step 0) =
      match args.evalT σ with
      | .ok _ => .error .exhausted
      | .error h => .error h := by
  rw [callRec_run, call.eq_def]
  cases args.evalT σ <;> rfl

/-- Revert, panic, exhaustion and divergence of the body are the call's, each
as itself. -/
theorem call_halt (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (a : TEnv C σ.H ps) (body : (τ : State C (rs ++ ps)) → TRes (Out C τ.H Γf)) (h : THalt)
    (halted : body (ret.enterT (σ.withEnv a)).st = .error h) :
    call ret hb σ (.ok a) body = .error h := by
  rw [call, halted]; rfl

/-- One callee local on top of the frame, such as a return flag, is dropped. -/
theorem exit_flag (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (o₁ : Out C σ.H (rs ++ ps)) (o : Out C o₁.st.H Γf) {t : LTy} (flag : t.TDenote C o.st.H) :
    exit ret hb.push σ o₁ (.ok ⟨o.st.push flag, o.ext⟩) = exit ret hb σ o₁ (.ok o) := rfl

/-- No return: the caller's locals, unchanged over the grown heap. -/
theorem exit_none (hb : Ext ([] ++ ps) Γf) (σ : State C Γ) (o₁ : Out C σ.H ([] ++ ps))
    (o : Out C o₁.st.H Γf) :
    exit .none hb σ o₁ (.ok o) =
      .ok ⟨o.st.withEnv (TEnv.wk (o₁.ext.trans o.ext) Γ σ.env), o₁.ext.trans o.ext⟩ := rfl

/-- One value return into the caller's local `i`: the slot's final value. -/
theorem exit_val (p : PrimTy) (r : Var) (i : Idx Γ (.val p)) (hb : Ext ([.val p] ++ ps) Γf)
    (σ : State C Γ) (o₁ : Out C σ.H ([.val p] ++ ps)) (o : Out C o₁.st.H Γf) :
    exit (.val p r (some i)) hb σ o₁ (.ok o) =
      .ok ⟨o.st.withEnv (TEnv.set i (TEnv.take [.val p] (TEnv.drop hb o.st.env)).1
        (TEnv.wk (o₁.ext.trans o.ext) Γ σ.env)), o₁.ext.trans o.ext⟩ := rfl

/-- Several returns: every slot's final value, on the caller's locals. -/
theorem exit_rets (bs : RetBinders rs) (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (o₁ : Out C σ.H (rs ++ ps)) (o : Out C o₁.st.H Γf) :
    exit (.rets bs) hb σ o₁ (.ok o) =
      .ok ⟨o.st.withEnv (TEnv.append rs (TEnv.take rs (TEnv.drop hb o.st.env))
        (TEnv.wk (o₁.ext.trans o.ext) Γ σ.env)), o₁.ext.trans o.ext⟩ := rfl

end IntrinsicCall

open Solidity.Source Solidity.Source.AssumptionV2 in
/-- **One internal call on both sides.** After the arguments and the return
slots' zeroing succeed, the Source call expression and the intrinsic call are
`CallRel`-related as soon as the two body results are `BodyRel`-related
(`body`, the one hypothesis about the callee, discharged by w3l-sim-calls) and
`BodyRel` survives both frame exits (`leave`). Both relations are arbitrary;
`body` covers every result kind of either side, halts included. -/
theorem related {E : Env} {Γs : RCtx} {C : Contract} {Γ Γ' ps rs Γf : Ctx}
    (G : Glob E) (F : Fr) (m n : Nat) (calls : ExpressionCalls E) (bodyCall : BodyCall G)
    (path : List Nat) {sps srs : List STy} (d : Decl) (hs : d.fnSig E = some (sps, srs))
    (sargs : RConvArgs E Γs sps) (st after : AssumptionV2.State E Γs) (vs : Vals E.layout sps)
    (rv : Vals E.layout srs) (entered : AssumptionV2.State E []) {b : RBody E}
    (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (code : Prog C (rs ++ ps) Γf) (a : TEnv C σ.H ps)
    {BodyRel : Result E [] (Locals E.layout b.locals) →
      TRes (Out C (ret.enterT (σ.withEnv a)).st.H Γf) → Prop}
    {CallRel : Result E Γs (RVal E.layout (.ret srs)) → TRes (Out C σ.H Γ') → Prop}
    (internal : ∀ vs : Vals E.layout sps, calls.internal (path ++ [1]) d vs srs =
      InternalStep.run G F n true bodyCall (path ++ [1]) d vs srs)
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : srs.reverseAux (sps.reverseAux []) = b.locals)
    (sourceArgs : (calls.arguments (path ++ [0]) (.converted sargs)).run st = (.ok vs, after))
    (zeroed : (zeroVals n srs).run (L0 E, after.2) = (.ok rv, entered))
    (intrinsicArgs : args.evalT σ = .ok a)
    (body : BodyRel
      ((bodyCall (path ++ [1] ++ [0]) { F with checked := true } true (G.dispatchFn F.contract d)
        b found (frame ▸ rv.onto (vs.onto (L0 E)))).run entered)
      (Prog.run (ret.enterT (σ.withEnv a)).st code))
    (leave : ∀ sourceBody intrinsicBody, BodyRel sourceBody intrinsicBody →
      CallRel (SourceCall.exit after.1 (SourceCall.deliver srs sourceBody))
        (IntrinsicCall.exit ret code.ext σ (ret.enterT (σ.withEnv a)) intrinsicBody)) :
    CallRel ((ExpressionStep.run G F m true calls path (.call d hs sargs)).run st)
      (Stmt.run σ (.call f args ret code)) := by
  rw [SourceCall.expression_run, SourceCall.call, sourceArgs]
  dsimp only
  rw [internal, SourceCall.internal_run G F n true bodyCall (path ++ [1]) d vs srs found frame,
    SourceCall.enter, zeroed, IntrinsicCall.call_run, intrinsicArgs]
  exact leave _ _ body

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution
