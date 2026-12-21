import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution
import Solidity.Semantics.Ends

/-! Halting arguments, lookup and zeroing failures, and reference returns of
one internal call (w3l-call-frame-halting-returns), the cases `related` in
`CallFrameExecution` leaves out.

* `SourceHalt`: a halting argument at any position is the call's result, in
  the state the arguments left (the caller's frame as the arguments left it;
  events in the state); no frame is entered and no return slot zeroed.
  Positions: `argument_*` on the result function, `converted_*` on
  `ArgumentStep.converted` (the step for the rest is the handler's). A missing callee, a frame
  mismatch and a halting zeroing each give their exact payload, on the
  caller's locals.
* `IntrinsicHalt`: a halting argument (at any position of `Args`, read left
  to right) is the call's result before frame entry; it is always `revert`
  (`arguments_revert`). Frame entry cannot fail (`call_enter`). Memory and
  storage return slots (`exit_mem`, `exit_storage`, with their entries).
* `related_arguments`, `related_missing`, `related_mismatch`,
  `related_zeroing`: the composed forms, over the abstract
  `ExpressionCalls`/`BodyCall` and `CallRel` of `related`.

Exhaustion and divergence stay distinct: payloads are kept as they are and
the relations are abstract, so a Source `timeout` may stand in a `CallRel`
premise, but nothing here equates it with intrinsic `diverge`. Nothing here mentions a decoder or a state relation,
and nothing proves `Solidity.Goals.lowerLoopsCorrect`. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameHalting

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

namespace SourceHalt

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γ : RCtx}

/-- Halting arguments: their halt and the state they left; the callee is not run. -/
theorem call_arguments {ps rs : List STy} (arguments : AM E Γ (Vals E.layout ps))
    (internal : Vals E.layout ps → AM E [] (RVal E.layout (.ret rs))) (st : AssumptionV2.State E Γ)
    {why : AssumptionV2.Halt E} {after : AssumptionV2.State E Γ}
    (halted : arguments.run st = (.error why, after)) :
    SourceCall.call arguments internal st = (.error why, after) := by
  rw [SourceCall.call, halted]

section Positions

variable {τ σ : STy} {τs : List STy} (first : AM E Γ (RVal E.layout σ))
  (convert : RVal E.layout σ → AM E Γ (Source.Val E.layout τ)) (rest : AM E Γ (Vals E.layout τs))
  (st : AssumptionV2.State E Γ) {why : AssumptionV2.Halt E} {after : AssumptionV2.State E Γ}

/-- The first argument halts: nothing after it runs. -/
theorem argument_first (halted : first.run st = (.error why, after)) :
    SourceCall.argument first convert rest st = (.error why, after) := by
  rw [SourceCall.argument, halted]

/-- The first argument runs and its conversion halts. -/
theorem argument_convert {value : RVal E.layout σ} {s₁ : AssumptionV2.State E Γ}
    (ran : first.run st = (.ok value, s₁)) (halted : (convert value).run s₁ = (.error why, after)) :
    SourceCall.argument first convert rest st = (.error why, after) := by
  rw [SourceCall.argument, ran]
  dsimp only
  rw [halted]

/-- The first argument runs and is converted, then a later one halts. -/
theorem argument_rest {value : RVal E.layout σ} {v : Source.Val E.layout τ}
    {s₁ s₂ : AssumptionV2.State E Γ} (ran : first.run st = (.ok value, s₁))
    (converted : (convert value).run s₁ = (.ok v, s₂)) (halted : rest.run s₂ = (.error why, after)) :
    SourceCall.argument first convert rest st = (.error why, after) := by
  rw [SourceCall.argument, ran]
  dsimp only
  rw [converted]
  dsimp only
  rw [halted]

end Positions

section Converted

variable (F : Fr) (n : Nat) (handle : ArgumentHandler E Γ) (path : List Nat) {σ τ : STy}
  {τs : List STy} (e : RExpr E Γ σ) (c : σ.implicit E.isBase E.mapFree τ = true)
  (rest : RConvArgs E Γ τs) (st : AssumptionV2.State E Γ) {why : AssumptionV2.Halt E}
  {after : AssumptionV2.State E Γ}

/-- The converted arguments, first one halting. -/
theorem converted_first (halted : (handle (path ++ [0]) (.expr e)).run st = (.error why, after)) :
    (ArgumentStep.converted F n handle path (.cons e c rest)).run st = (.error why, after) := by
  rw [SourceCall.converted_cons]; exact argument_first _ _ _ st halted

/-- The converted arguments, first one run and its conversion halting. -/
theorem converted_convert {value : RVal E.layout σ} {s₁ : AssumptionV2.State E Γ}
    (ran : (handle (path ++ [0]) (.expr e)).run st = (.ok value, s₁))
    (halted : (AM.lift (do getV (← convRV F n τ value)) : AM E Γ _).run s₁ = (.error why, after)) :
    (ArgumentStep.converted F n handle path (.cons e c rest)).run st = (.error why, after) := by
  rw [SourceCall.converted_cons]; exact argument_convert _ _ _ st ran halted

/-- The converted arguments, first one run and converted, a later one halting. -/
theorem converted_rest {value : RVal E.layout σ} {v : Source.Val E.layout τ}
    {s₁ s₂ : AssumptionV2.State E Γ} (ran : (handle (path ++ [0]) (.expr e)).run st = (.ok value, s₁))
    (converted : (AM.lift (do getV (← convRV F n τ value)) : AM E Γ _).run s₁ = (.ok v, s₂))
    (halted : (handle (path ++ [1]) (.converted rest)).run s₂ = (.error why, after)) :
    (ArgumentStep.converted F n handle path (.cons e c rest)).run st = (.error why, after) := by
  rw [SourceCall.converted_cons]; exact argument_rest _ _ _ st ran converted halted

end Converted

/-- Halting arguments of the call expression: the call's result is their halt
in the state they left, on the caller's frame. -/
theorem expression_arguments (G : Glob E) (F : Fr) (m : Nat) (calls : ExpressionCalls E)
    (path : List Nat) {ps rs : List STy} (d : Decl) (hs : d.fnSig E = some (ps, rs))
    (args : RConvArgs E Γ ps) (st after : AssumptionV2.State E Γ) {why : AssumptionV2.Halt E}
    (halted : (calls.arguments (path ++ [0]) (.converted args)).run st = (.error why, after)) :
    (ExpressionStep.run G F m true calls path (.call d hs args)).run st = (.error why, after) := by
  rw [SourceCall.expression_run]
  exact call_arguments _ _ st halted

/-- A missing callee, after the arguments: the stuck payload on the caller's
locals and the arguments' global state; no zeroing. -/
theorem expression_missing (G : Glob E) (F : Fr) (m n : Nat) (calls : ExpressionCalls E)
    (bodyCall : BodyCall G) (path : List Nat) {ps rs : List STy} (d : Decl)
    (hs : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) (st after : AssumptionV2.State E Γ)
    (vs : Vals E.layout ps)
    (internal : calls.internal (path ++ [1]) d vs rs =
      InternalStep.run G F n true bodyCall (path ++ [1]) d vs rs)
    (ran : (calls.arguments (path ++ [0]) (.converted args)).run st = (.ok vs, after))
    (missing : G.prog.body (G.dispatchFn F.contract d) = none) :
    (ExpressionStep.run G F m true calls path (.call d hs args)).run st =
      (.error (.source (.stuck "function without a body")), after) := by
  rw [SourceCall.expression_run, SourceCall.call, ran]
  dsimp only
  rw [internal, SourceCall.internal_missing G F n true bodyCall _ d vs rs missing]
  rfl

/-- A frame mismatch after a successful zeroing: the stuck payload, the
zeroing's global state, the caller's locals. -/
theorem expression_mismatch (G : Glob E) (F : Fr) (m n : Nat) (calls : ExpressionCalls E)
    (bodyCall : BodyCall G) (path : List Nat) {ps rs : List STy} (d : Decl)
    (hs : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) (st after : AssumptionV2.State E Γ)
    (vs : Vals E.layout ps) (rv : Vals E.layout rs) (entered : AssumptionV2.State E []) {b : RBody E}
    (internal : calls.internal (path ++ [1]) d vs rs =
      InternalStep.run G F n true bodyCall (path ++ [1]) d vs rs)
    (ran : (calls.arguments (path ++ [0]) (.converted args)).run st = (.ok vs, after))
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) ≠ b.locals)
    (zeroed : (zeroVals n rs).run (L0 E, after.2) = (.ok rv, entered)) :
    (ExpressionStep.run G F m true calls path (.call d hs args)).run st =
      (.error (.source (.stuck "call frame")), (after.1, entered.2)) := by
  rw [SourceCall.expression_run, SourceCall.call, ran]
  dsimp only
  rw [internal, SourceCall.internal_mismatch G F n true bodyCall _ d vs rs found frame, zeroed]
  rfl

/-- A halting zeroing of the return slots, whether or not the frame matches:
its payload, its global state, the caller's locals; the body is not run. -/
theorem expression_zeroing (G : Glob E) (F : Fr) (m n : Nat) (calls : ExpressionCalls E)
    (bodyCall : BodyCall G) (path : List Nat) {ps rs : List STy} (d : Decl)
    (hs : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) (st after : AssumptionV2.State E Γ)
    (vs : Vals E.layout ps) (zafter : AssumptionV2.State E []) {why : Source.Halt} {b : RBody E}
    (internal : calls.internal (path ++ [1]) d vs rs =
      InternalStep.run G F n true bodyCall (path ++ [1]) d vs rs)
    (ran : (calls.arguments (path ++ [0]) (.converted args)).run st = (.ok vs, after))
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (halted : (zeroVals n rs).run (L0 E, after.2) = (.error why, zafter)) :
    (ExpressionStep.run G F m true calls path (.call d hs args)).run st =
      (.error (.source why), (after.1, zafter.2)) := by
  rw [SourceCall.expression_run, SourceCall.call, ran]
  dsimp only
  rw [internal]
  by_cases frame : rs.reverseAux (ps.reverseAux []) = b.locals
  · rw [SourceCall.internal_run G F n true bodyCall _ d vs rs found frame, SourceCall.enter, halted]
    rfl
  · rw [SourceCall.internal_mismatch G F n true bodyCall _ d vs rs found frame, halted]
    rfl

end SourceHalt

namespace IntrinsicHalt

variable {C : Contract} {Γ Γ' ps rs Γf : Ctx}

/-- Halting arguments are the call's result; no frame is entered. -/
theorem call_arguments (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (body : (τ : State C (rs ++ ps)) → TRes (Out C τ.H Γf)) (h : THalt) :
    IntrinsicCall.call ret hb σ (.error h) body = .error h := rfl

/-- Frame entry cannot fail: once the arguments are read, the call's result is
the body's, through the exit. -/
theorem call_enter (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (a : TEnv C σ.H ps) (body : (τ : State C (rs ++ ps)) → TRes (Out C τ.H Γf)) :
    IntrinsicCall.call ret hb σ (.ok a) body =
      IntrinsicCall.exit ret hb σ (ret.enterT (σ.withEnv a)) (body (ret.enterT (σ.withEnv a)).st) :=
  rfl

/-- The statement: halting arguments halt the call as themselves. -/
theorem run_arguments (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (code : Prog C (rs ++ ps) Γf) {h : THalt} (halted : args.evalT σ = .error h) :
    Stmt.run σ (.call f args ret code) = .error h := by
  rw [IntrinsicCall.call_run, halted]; rfl

/-- An intrinsic argument halts only by `revert`, with no data (a Source
argument's halt keeps its payload, e.g. `panicData`, and may also be a
refusal or a timeout). -/
theorem arguments_revert (σ : State C Γ) (args : Args C Γ ps) {h : THalt}
    (halted : args.evalT σ = .error h) : h = .revert :=
  Args.evalT_revertOnly σ args h halted

section Positions

variable (σ : State C Γ) (as : Args C Γ ps) (x : Var) {h : THalt}

/-- An earlier argument halts: the later ones are not read. -/
theorem evalT_snoc_earlier (p : PrimTy) (e : Val C Γ p) (halted : as.evalT σ = .error h) :
    (as.snoc p x e).evalT σ = .error h := by
  simp only [Args.evalT, halted]; rfl

/-- The earlier arguments are read, then this one halts. -/
theorem evalT_snoc_last (p : PrimTy) (e : Val C Γ p) {r : TEnv C σ.H ps}
    (ran : as.evalT σ = .ok r) (halted : e.evalT σ = .error h) :
    (as.snoc p x e).evalT σ = .error h := by
  simp only [Args.evalT, ran, halted]; rfl

theorem evalT_snocStorage_earlier (R : RefTy) (e : SPath C Γ (.ref R))
    (halted : as.evalT σ = .error h) : (as.snocStorage R x e).evalT σ = .error h := by
  simp only [Args.evalT, halted]; rfl

theorem evalT_snocStorage_last (R : RefTy) (e : SPath C Γ (.ref R)) {r : TEnv C σ.H ps}
    (ran : as.evalT σ = .ok r) (halted : e.resolveT σ = .error h) :
    (as.snocStorage R x e).evalT σ = .error h := by
  simp only [Args.evalT, ran, halted]; rfl

theorem evalT_snocMemory_earlier (R : RefTy) (e : MPath C Γ (.ref R))
    (halted : as.evalT σ = .error h) : (as.snocMemory R x e).evalT σ = .error h := by
  simp only [Args.evalT, halted]; rfl

theorem evalT_snocMemory_last (R : RefTy) (e : MPath C Γ (.ref R)) {r : TEnv C σ.H ps}
    (ran : as.evalT σ = .ok r) (halted : e.mvalT σ = .error h) :
    (as.snocMemory R x e).evalT σ = .error h := by
  simp only [Args.evalT, ran, halted]; rfl

end Positions

/-- A memory return enters as a fresh default object above the parameters. -/
theorem enter_mem (R : RefTy) (r : Var) (hd : (Ty.ref R).defaultOkS = true)
    (hm : (Ty.ref R).mapFree = true) (τ : State C ps) :
    (CallRet.mem (Γ := Γ) R r hd hm).enterT τ =
      ⟨(τ.allocDefaultG R hm).st.push (t := .mem R) (some (τ.allocDefaultG R hm).val),
        (τ.allocDefaultG R hm).ext⟩ := rfl

/-- A storage return enters as an unset alias above the parameters. -/
theorem enter_storage (R : RefTy) (r : Var) (τ : State C ps) :
    (CallRet.storage (Γ := Γ) R r).enterT τ =
      ⟨τ.push (t := .alias R) Option.none, List.prefix_refl _⟩ := rfl

/-- A memory return: the slot's final reference, on top of the caller's locals
over the grown heap. -/
theorem exit_mem (R : RefTy) (r : Var) (hd : (Ty.ref R).defaultOkS = true)
    (hm : (Ty.ref R).mapFree = true) (hb : Ext ([.mem R] ++ ps) Γf) (σ : State C Γ)
    (o₁ : Out C σ.H ([.mem R] ++ ps)) (o : Out C o₁.st.H Γf) :
    IntrinsicCall.exit (.mem R r hd hm) hb σ o₁ (.ok o) =
      .ok ⟨o.st.withEnv ((TEnv.take [.mem R] (TEnv.drop hb o.st.env)).1,
        TEnv.wk (o₁.ext.trans o.ext) Γ σ.env), o₁.ext.trans o.ext⟩ := rfl

/-- A storage return: the slot's final alias (unset if never assigned), on top
of the caller's locals. -/
theorem exit_storage (R : RefTy) (r : Var) (hb : Ext ([.alias R] ++ ps) Γf) (σ : State C Γ)
    (o₁ : Out C σ.H ([.alias R] ++ ps)) (o : Out C o₁.st.H Γf) :
    IntrinsicCall.exit (.storage R r) hb σ o₁ (.ok o) =
      .ok ⟨o.st.withEnv ((TEnv.take [.alias R] (TEnv.drop hb o.st.env)).1,
        TEnv.wk (o₁.ext.trans o.ext) Γ σ.env), o₁.ext.trans o.ext⟩ := rfl

end IntrinsicHalt

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γs : RCtx} {C : Contract} {Γ Γ' ps rs Γf : Ctx}

/-- **Halting arguments on both sides.** When the Source arguments halt with
`why` and the intrinsic arguments with `h`, the two calls are `CallRel`-related
as soon as those halts are: no frame, no zeroing, no body on either side. A
halt at position `k` gives `intrinsicArgs` through `IntrinsicHalt.evalT_*`, and
`sourceArgs` through `SourceHalt.converted_*` once `calls.arguments` is known
to be `ArgumentStep.converted` (a binding not stated here, as `internal` is
for the callee in `related`). -/
theorem related_arguments (G : Glob E) (F : Fr) (m : Nat) (calls : ExpressionCalls E)
    (path : List Nat) {sps srs : List STy} (d : Decl) (hs : d.fnSig E = some (sps, srs))
    (sargs : RConvArgs E Γs sps) (st after : AssumptionV2.State E Γs) {why : AssumptionV2.Halt E}
    (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (code : Prog C (rs ++ ps) Γf) {h : THalt}
    {CallRel : Result E Γs (RVal E.layout (.ret srs)) → TRes (Out C σ.H Γ') → Prop}
    (sourceArgs : (calls.arguments (path ++ [0]) (.converted sargs)).run st = (.error why, after))
    (intrinsicArgs : args.evalT σ = .error h)
    (halt : CallRel (.error why, after) (.error h)) :
    CallRel ((ExpressionStep.run G F m true calls path (.call d hs sargs)).run st)
      (Stmt.run σ (.call f args ret code)) := by
  rw [SourceHalt.expression_arguments G F m calls path d hs sargs st after sourceArgs,
    IntrinsicHalt.run_arguments σ f args ret code intrinsicArgs]
  exact halt

/-- The intrinsic side once its arguments are read: the body's result through
the exit (frame entry cannot fail). -/
theorem run_entered (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (code : Prog C (rs ++ ps) Γf) {a : TEnv C σ.H ps} (intrinsicArgs : args.evalT σ = .ok a) :
    Stmt.run σ (.call f args ret code) =
      IntrinsicCall.exit ret code.ext σ (ret.enterT (σ.withEnv a))
        (Prog.run (ret.enterT (σ.withEnv a)).st code) := by
  rw [IntrinsicCall.call_run, intrinsicArgs]; rfl

/-- **A missing callee**, composed: the Source stuck payload against the
intrinsic body's run, `CallRel`-related when `fail` says so. -/
theorem related_missing (G : Glob E) (F : Fr) (m n : Nat) (calls : ExpressionCalls E)
    (bodyCall : BodyCall G) (path : List Nat) {sps srs : List STy} (d : Decl)
    (hs : d.fnSig E = some (sps, srs)) (sargs : RConvArgs E Γs sps)
    (st after : AssumptionV2.State E Γs) (vs : Vals E.layout sps)
    (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (code : Prog C (rs ++ ps) Γf) (a : TEnv C σ.H ps)
    {CallRel : Result E Γs (RVal E.layout (.ret srs)) → TRes (Out C σ.H Γ') → Prop}
    (internal : calls.internal (path ++ [1]) d vs srs =
      InternalStep.run G F n true bodyCall (path ++ [1]) d vs srs)
    (sourceArgs : (calls.arguments (path ++ [0]) (.converted sargs)).run st = (.ok vs, after))
    (missing : G.prog.body (G.dispatchFn F.contract d) = none)
    (intrinsicArgs : args.evalT σ = .ok a)
    (fail : CallRel (.error (.source (.stuck "function without a body")), after)
      (IntrinsicCall.exit ret code.ext σ (ret.enterT (σ.withEnv a))
        (Prog.run (ret.enterT (σ.withEnv a)).st code))) :
    CallRel ((ExpressionStep.run G F m true calls path (.call d hs sargs)).run st)
      (Stmt.run σ (.call f args ret code)) := by
  rw [SourceHalt.expression_missing G F m n calls bodyCall path d hs sargs st after vs internal
    sourceArgs missing, run_entered σ f args ret code intrinsicArgs]
  exact fail

/-- **A frame mismatch**, composed, after a successful zeroing. -/
theorem related_mismatch (G : Glob E) (F : Fr) (m n : Nat) (calls : ExpressionCalls E)
    (bodyCall : BodyCall G) (path : List Nat) {sps srs : List STy} (d : Decl)
    (hs : d.fnSig E = some (sps, srs)) (sargs : RConvArgs E Γs sps)
    (st after : AssumptionV2.State E Γs) (vs : Vals E.layout sps) (rv : Vals E.layout srs)
    (entered : AssumptionV2.State E []) {b : RBody E}
    (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (code : Prog C (rs ++ ps) Γf) (a : TEnv C σ.H ps)
    {CallRel : Result E Γs (RVal E.layout (.ret srs)) → TRes (Out C σ.H Γ') → Prop}
    (internal : calls.internal (path ++ [1]) d vs srs =
      InternalStep.run G F n true bodyCall (path ++ [1]) d vs srs)
    (sourceArgs : (calls.arguments (path ++ [0]) (.converted sargs)).run st = (.ok vs, after))
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : srs.reverseAux (sps.reverseAux []) ≠ b.locals)
    (zeroed : (zeroVals n srs).run (L0 E, after.2) = (.ok rv, entered))
    (intrinsicArgs : args.evalT σ = .ok a)
    (fail : CallRel (.error (.source (.stuck "call frame")), (after.1, entered.2))
      (IntrinsicCall.exit ret code.ext σ (ret.enterT (σ.withEnv a))
        (Prog.run (ret.enterT (σ.withEnv a)).st code))) :
    CallRel ((ExpressionStep.run G F m true calls path (.call d hs sargs)).run st)
      (Stmt.run σ (.call f args ret code)) := by
  rw [SourceHalt.expression_mismatch G F m n calls bodyCall path d hs sargs st after vs rv entered
    internal sourceArgs found frame zeroed, run_entered σ f args ret code intrinsicArgs]
  exact fail

/-- **A halting zeroing**, composed: the Source halt before the body against
the intrinsic body's run. -/
theorem related_zeroing (G : Glob E) (F : Fr) (m n : Nat) (calls : ExpressionCalls E)
    (bodyCall : BodyCall G) (path : List Nat) {sps srs : List STy} (d : Decl)
    (hs : d.fnSig E = some (sps, srs)) (sargs : RConvArgs E Γs sps)
    (st after : AssumptionV2.State E Γs) (vs : Vals E.layout sps)
    (zafter : AssumptionV2.State E []) {why : Source.Halt} {b : RBody E}
    (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (code : Prog C (rs ++ ps) Γf) (a : TEnv C σ.H ps)
    {CallRel : Result E Γs (RVal E.layout (.ret srs)) → TRes (Out C σ.H Γ') → Prop}
    (internal : calls.internal (path ++ [1]) d vs srs =
      InternalStep.run G F n true bodyCall (path ++ [1]) d vs srs)
    (sourceArgs : (calls.arguments (path ++ [0]) (.converted sargs)).run st = (.ok vs, after))
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (halted : (zeroVals n srs).run (L0 E, after.2) = (.error why, zafter))
    (intrinsicArgs : args.evalT σ = .ok a)
    (fail : CallRel (.error (.source why), (after.1, zafter.2))
      (IntrinsicCall.exit ret code.ext σ (ret.enterT (σ.withEnv a))
        (Prog.run (ret.enterT (σ.withEnv a)).st code))) :
    CallRel ((ExpressionStep.run G F m true calls path (.call d hs sargs)).run st)
      (Stmt.run σ (.call f args ret code)) := by
  rw [SourceHalt.expression_zeroing G F m n calls bodyCall path d hs sargs st after vs zafter
    internal sourceArgs found halted, run_entered σ f args ret code intrinsicArgs]
  exact fail

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameHalting
