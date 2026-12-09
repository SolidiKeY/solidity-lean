import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

/-! Exact result equations for one recursive call, on both sides of the
loop-lowering simulation (w3l-recursive-call-frame-execution). The ordinary
one-call equations are `CallFrameExecution`'s exports, reused, not restated.

* `SourceRec`: the recursive Source family's call at fuel `n + 3`; fuel 3 is
  the least that enters the callee's body (its items then run at fuel `n`).
  The run never branches on the active declarations `calls` (they are only
  recorded), so a fresh callee and a re-entered one share one equation: both
  start on empty locals and the body runs under `calls ++ [callee]`.
  `family_result` is the composed equation, `level_*` the result per body
  outcome, `family_fuel_*` the exact `timeout` of each smaller fuel.
* `IntrinsicRec`: `Stmt.callRec` on an unrolled thunk. A fresh call holds
  `recDepth` frames (`fresh_run`); a re-entry from the body is the same
  statement one frame down (`CallFrameExecution.IntrinsicCall.unrolled_frame`).
  `call_halt_iff` says that a halt is the arguments' or the body's, as itself;
  `bottom_*` separate the bottom frame's `exhausted` from `diverge`.
* `related`: both sides composed on the path where arguments and zeroing
  succeed. The callee body enters only as the named hypothesis `body`.

The Source equations are at known calldata. Not covered: modifier-wrapped
bodies (only as the opaque body call), a failing scope restore or slot read
and stray jumps (`SourceCall.bodyExit`/`deliver` decide them), the event log
by name (it travels in the state), halting arguments in composed form, a run
that diverges, and any link between Source fuel and intrinsic depth. Nothing
here mentions a decoder or a state relation, or proves
`Solidity.Goals.lowerLoopsCorrect`. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.RecursiveCallFrame

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.CallFrameExecution

namespace SourceRec

open Solidity.Source Solidity.Source.AssumptionV2

variable {E : Env} {Γ Γb Δ : RCtx}

/-- One level's result from its body's: body exit, delivery, frame exit. -/
def level (outer : Locals E.layout Γ) (rs : List STy)
    (r : Result E [] (Source.Out E.layout Γb Δ)) :
    Result E Γ (RVal E.layout (.ret rs)) :=
  SourceCall.exit outer (SourceCall.deliver rs (SourceCall.bodyExit r))

/-- Frame entry of the family's callee at fuel `n + 2`, with its body call. -/
def entered (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (path : List Nat) (calls : List Decl) (d : Decl) {ps : List STy}
    (rs : List STy) {b : RBody E} (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (vs : Vals E.layout ps) :
    AM E [] (RVal E.layout (.ret rs)) :=
  fun st => SourceCall.enter (n + 1) rs (fun rv after =>
    (((family G program plan (n + 1)).bodyCall G program calls) (path ++ [0])
      { F with checked := true } true (G.dispatchFn F.contract d) b found
      (frame ▸ rv.onto (vs.onto (L0 E)))).run after) st

/-- **The recursive family's call at fuel `n + 3`**, for every active list
`calls` (fresh callee or re-entry alike): arguments at fuel `n + 2` in the
caller, return slots zeroed at fuel `n + 1`, the callee's frame on empty
locals, the caller's locals back at exit. -/
theorem family_call (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan)
    (n : Nat) (F : Fr) (path : List Nat) (calls : List Decl) {ps rs : List STy} (d : Decl)
    (hs : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps) {b : RBody E}
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (st : AssumptionV2.State E Γ) :
    ((family G program plan (n + 3)).expression F true path calls (.call d hs args)).run st =
      SourceCall.call ((family G program plan (n + 2)).converted F true (path ++ [0]) calls args)
        (entered G program plan n F (path ++ [1]) calls d rs found frame) st := by
  rw [SourceCall.family_run, SourceCall.call, SourceCall.call]
  rcases ((family G program plan (n + 2)).converted F true (path ++ [0]) calls args).run st with
    ⟨_ | vs, after⟩
  · rfl
  · dsimp only
    rw [SourceCall.internal_run G F (n + 1) true _ (path ++ [1]) d vs rs found frame]
    rfl

/-- A modifier-free callee's body call is its items two fuel levels down, run
under `calls ++ [callee]`: the declaration is pushed at every entry, so a
re-entered callee occurs once per open frame. -/
theorem entered_plain (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (F : Fr) (path : List Nat)
    (calls : List Decl) (d : Decl) {ps : List STy} (rs : List STy) {b : RBody E}
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (plain : b.mods = [])
    (vs : Vals E.layout ps) (st : AssumptionV2.State E []) :
    (entered G program plan n F path calls d rs found frame vs).run st =
      SourceCall.enter (n + 1) rs (fun rv after => SourceCall.bodyExit
        (((family G program plan n).items { F with checked := true } true (path ++ [0] ++ [0])
          (calls ++ [G.dispatchFn F.contract d]) b.ps.length .none
          (program.body (G.dispatchFn F.contract d) b found).items
          (frame ▸ rv.onto (vs.onto (L0 E)))).run after)) st := by
  change SourceCall.enter (n + 1) rs _ st = _
  congr 1
  funext rv after
  exact SourceCall.family_body_nil G program plan n (path ++ [0]) calls _ _ b found plain _ after

/-- Halting arguments: the callee is never entered. -/
theorem call_args_halt {ps rs : List STy} (arguments : AM E Γ (Vals E.layout ps))
    (internal : Vals E.layout ps → AM E [] (RVal E.layout (.ret rs)))
    (st after : AssumptionV2.State E Γ) (why : AssumptionV2.Halt E)
    (halted : arguments.run st = (.error why, after)) :
    SourceCall.call arguments internal st = (.error why, after) := by
  rw [SourceCall.call, halted]

/-- Arguments read: the callee runs on empty locals over the arguments' global
state, and the caller's locals after the arguments come back. -/
theorem call_args_ok {ps rs : List STy} (arguments : AM E Γ (Vals E.layout ps))
    (internal : Vals E.layout ps → AM E [] (RVal E.layout (.ret rs)))
    (st after : AssumptionV2.State E Γ) (vs : Vals E.layout ps)
    (read : arguments.run st = (.ok vs, after)) :
    SourceCall.call arguments internal st =
      SourceCall.exit after.1 ((internal vs).run (L0 E, after.2)) := by
  rw [SourceCall.call, read]

/-- Return slots zeroed: the frame's result is the delivered body result. -/
theorem enter_ok (n : Nat) (rs : List STy)
    (body : Vals E.layout rs → AssumptionV2.State E [] → Result E [] (Locals E.layout Δ))
    (st after : AssumptionV2.State E []) (rv : Vals E.layout rs)
    (zeroed : (zeroVals n rs).run st = (.ok rv, after)) :
    SourceCall.enter n rs body st = SourceCall.deliver rs (body rv after) := by
  rw [SourceCall.enter, zeroed]

/-- **One recursive level, composed**: with the arguments read and the return
slots zeroed, the call at fuel `n + 3` of a modifier-free callee is `level` of
its items' run at fuel `n`, in the zeroing's state and under
`calls ++ [callee]`, on the caller's locals as the arguments left them. -/
theorem family_result (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (n : Nat) (F : Fr) (path : List Nat)
    (calls : List Decl) {ps rs : List STy} (d : Decl) (hs : d.fnSig E = some (ps, rs))
    (args : RConvArgs E Γ ps) {b : RBody E}
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (plain : b.mods = [])
    (st after : AssumptionV2.State E Γ) (vs : Vals E.layout ps) (rv : Vals E.layout rs)
    (inside : AssumptionV2.State E [])
    (read : ((family G program plan (n + 2)).converted F true (path ++ [0]) calls args).run st =
      (.ok vs, after))
    (zeroed : (zeroVals (n + 1) rs).run (L0 E, after.2) = (.ok rv, inside)) :
    ((family G program plan (n + 3)).expression F true path calls (.call d hs args)).run st =
      level after.1 rs (((family G program plan n).items { F with checked := true } true
        (path ++ [1] ++ [0] ++ [0]) (calls ++ [G.dispatchFn F.contract d]) b.ps.length .none
        (program.body (G.dispatchFn F.contract d) b found).items
        (frame ▸ rv.onto (vs.onto (L0 E)))).run inside) := by
  rw [family_call G program plan n F path calls d hs args found frame,
    call_args_ok _ _ st after vs read, entered_plain G program plan n F _ calls d rs found frame
      plain, enter_ok _ _ _ _ inside rv zeroed, level]

/-- Early return: the returned frame's slots, the body's global state. -/
theorem level_return (outer : Locals E.layout Γ) (rs : List STy) (frame : Locals E.layout Γb)
    (st : AssumptionV2.State E []) :
    level (Δ := Δ) outer rs (.ok (.ret frame), st) =
      SourceCall.exit outer (SourceCall.deliver rs (.ok frame, st)) := rfl

/-- Normal completion: the frame restored to the body's scope, then as a return. -/
theorem level_normal (outer : Locals E.layout Γ) (rs : List STy) (next : Locals E.layout Δ)
    (frame : Locals E.layout Γb) (st : AssumptionV2.State E [])
    (restored : next.restore Γb = .ok frame) :
    level (Γb := Γb) outer rs (.ok (.normal next), st) =
      SourceCall.exit outer (SourceCall.deliver rs (.ok frame, st)) := by
  simp only [level, SourceCall.bodyExit, restored]

/-- Delivered slots: the return value, the callee's global state, the caller's locals. -/
theorem exit_delivered (outer : Locals E.layout Γ) (rs : List STy) (frame : Locals E.layout Γb)
    (st : AssumptionV2.State E []) (out : RVals E.layout rs) (read : retVals frame 0 rs = .ok out) :
    SourceCall.exit outer (SourceCall.deliver rs (.ok frame, st)) =
      (.ok (mkRet rs out), (outer, st.2)) := by
  simp only [SourceCall.exit, SourceCall.deliver, read]

/-- Revert, panic, refusal and `timeout` of the body are the call's, each as
itself, in the body's global state and on the caller's locals. -/
theorem level_halt (outer : Locals E.layout Γ) (rs : List STy) (why : AssumptionV2.Halt E)
    (st : AssumptionV2.State E []) :
    level (Γb := Γb) (Δ := Δ) outer rs (.error why, st) = (.error why, (outer, st.2)) := rfl

/-- Fuel 1: `timeout` at the arguments, nothing read. -/
theorem family_fuel_one (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (F : Fr) (path : List Nat) (calls : List Decl)
    {ps rs : List STy} (d : Decl) (hs : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps)
    (st : AssumptionV2.State E Γ) :
    ((family G program plan 1).expression F true path calls (.call d hs args)).run st =
      (.error (.source .timeout), st) :=
  SourceCall.expression_run G F 0 _ path d hs args st

/-- Fuel 2: the arguments run at fuel 1; the callee times out after zeroing. -/
theorem family_fuel_two (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (F : Fr) (path : List Nat) (calls : List Decl)
    {ps rs : List STy} (d : Decl) (hs : d.fnSig E = some (ps, rs)) (args : RConvArgs E Γ ps)
    {b : RBody E} (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (st : AssumptionV2.State E Γ) :
    ((family G program plan 2).expression F true path calls (.call d hs args)).run st =
      SourceCall.call ((family G program plan 1).converted F true (path ++ [0]) calls args)
        (fun _ entry => match (zeroVals 0 rs).run entry with
          | (.ok _, after) => (.error (.source .timeout), after)
          | (.error why, after) => (.error (.source why), after)) st := by
  rw [SourceCall.family_run, SourceCall.call, SourceCall.call]
  rcases ((family G program plan 1).converted F true (path ++ [0]) calls args).run st with
    ⟨_ | vs, after⟩
  · rfl
  · dsimp only
    rw [SourceCall.family_timeout G program plan 0 F (path ++ [1]) calls d vs rs found frame]
    rfl

/-- Fuel 3: a modifier-free body is entered and its items time out, in the
zeroing's state: one more fuel level than the callee's entry is needed. -/
theorem entered_fuel_three (G : Glob E) (program : Program G.prog)
    (plan : FailureExecution.RuntimePlan) (F : Fr) (path : List Nat) (calls : List Decl)
    (d : Decl) {ps : List STy} (rs : List STy) {b : RBody E}
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : rs.reverseAux (ps.reverseAux []) = b.locals) (plain : b.mods = [])
    (vs : Vals E.layout ps) (st : AssumptionV2.State E []) :
    (entered G program plan 0 F path calls d rs found frame vs).run st =
      match (zeroVals 1 rs).run st with
      | (.ok _, after) => (.error (.source .timeout), after)
      | (.error why, after) => (.error (.source why), after) := by
  rw [entered_plain G program plan 0 F path calls d rs found frame plain, SourceCall.enter]
  rcases (zeroVals 1 rs).run st with ⟨_ | rv, after⟩ <;> rfl

end SourceRec

namespace IntrinsicRec

variable {C : Contract} {Γ Γ' ps rs Γf : Ctx}

/-- A fresh recursive call: `recDepth` frames, its body the top one. -/
theorem fresh_run (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (step : Nat → (Unit → Prog C (rs ++ ps) (rs ++ ps)) → Prog C (rs ++ ps) (rs ++ ps)) :
    Stmt.run σ (.callRec f recDepth args ret fun _ => recUnroll Prog.recBase step recDepth) =
      IntrinsicCall.call ret (step 1023 fun _ => recUnroll Prog.recBase step 1023).ext σ
        (args.evalT σ)
        (fun τ => Prog.run τ (step 1023 fun _ => recUnroll Prog.recBase step 1023)) :=
  IntrinsicCall.unrolled_frame σ f 1023 args ret step

/-- A halt of a call is its arguments' or its body's, as itself: frame entry
and exit add none, and none is turned into another. -/
theorem call_halt_iff (ret : CallRet Γ rs Γ') (hb : Ext (rs ++ ps) Γf) (σ : State C Γ)
    (arguments : TRes (TEnv C σ.H ps))
    (body : (τ : State C (rs ++ ps)) → TRes (Out C τ.H Γf)) (h : THalt) :
    IntrinsicCall.call ret hb σ arguments body = .error h ↔
      arguments = .error h ∨
        ∃ a, arguments = .ok a ∧ body (ret.enterT (σ.withEnv a)).st = .error h := by
  cases arguments with
  | error g => simp [IntrinsicCall.call]
  | ok a =>
    simp only [IntrinsicCall.call, reduceCtorEq, false_or, Except.ok.injEq, exists_eq_left']
    cases body (ret.enterT (σ.withEnv a)).st <;> simp [IntrinsicCall.exit]

/-- A recursive call halts exactly as its arguments or the frame below do. -/
theorem callRec_halt_iff (σ : State C Γ) (f : Name) (d : Nat) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') (body : Unit → Prog C (rs ++ ps) (rs ++ ps)) (h : THalt) :
    Stmt.run σ (.callRec f d args ret body) = .error h ↔
      args.evalT σ = .error h ∨
        ∃ a, args.evalT σ = .ok a ∧
          Prog.run (ret.enterT (σ.withEnv a)).st (body ()) = .error h := by
  rw [IntrinsicCall.callRec_run, call_halt_iff]

/-- With the arguments read, one unrolled level is the exit of its body's run:
success, revert, panic, exhaustion and divergence alike. -/
theorem unrolled_level (σ : State C Γ) (f : Name) (d : Nat) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ')
    (step : Nat → (Unit → Prog C (rs ++ ps) (rs ++ ps)) → Prog C (rs ++ ps) (rs ++ ps))
    (a : TEnv C σ.H ps) (read : args.evalT σ = .ok a) :
    Stmt.run σ (.callRec f (d + 1) args ret fun _ => recUnroll Prog.recBase step (d + 1)) =
      IntrinsicCall.exit ret (step d fun _ => recUnroll Prog.recBase step d).ext σ
        (ret.enterT (σ.withEnv a))
        (Prog.run (ret.enterT (σ.withEnv a)).st
          (step d fun _ => recUnroll Prog.recBase step d)) := by
  rw [IntrinsicCall.unrolled_frame, read]; rfl

/-- The bottom frame is exhausted unless its arguments halt otherwise. -/
theorem bottom_exhausted_iff (σ : State C Γ) (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ')
    (step : Nat → (Unit → Prog C (rs ++ ps) (rs ++ ps)) → Prog C (rs ++ ps) (rs ++ ps)) :
    Stmt.run σ (.callRec f 0 args ret fun _ => recUnroll Prog.recBase step 0) =
        .error .exhausted ↔
      (∃ a, args.evalT σ = .ok a) ∨ args.evalT σ = .error .exhausted := by
  rw [IntrinsicCall.unrolled_bottom]
  cases args.evalT σ <;> simp

/-- The bottom frame never diverges on its own: only its arguments can. -/
theorem bottom_diverge_iff (σ : State C Γ) (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ')
    (step : Nat → (Unit → Prog C (rs ++ ps) (rs ++ ps)) → Prog C (rs ++ ps) (rs ++ ps)) :
    Stmt.run σ (.callRec f 0 args ret fun _ => recUnroll Prog.recBase step 0) = .error .diverge ↔
      args.evalT σ = .error .diverge := by
  rw [IntrinsicCall.unrolled_bottom]
  cases args.evalT σ <;> simp

/-- The elaborator's frame is one block: its locals end with it; a halt is the block's. -/
theorem frame_block_run {F Γ₁ : Ctx} (τ : State C F) (b : Prog C F Γ₁) :
    Prog.run τ (.cons (.block b) .nil) =
      (Prog.run τ b).map fun o => ⟨o.st.drop b.ext, o.ext⟩ := by
  change TRun.seq (TRun.block b.ext b.runR) TRun.nil τ = _
  unfold TRun.seq TRun.block
  change _ = (b.runR τ).map _
  cases b.runR τ <;> rfl

end IntrinsicRec

open Solidity.Source Solidity.Source.AssumptionV2 in
/-- **One recursive call on both sides**: the Source family at fuel `n + 3`
under any active list `calls`, the intrinsic `callRec` with `k + 1` frames
left (`k + 1 = recDepth` for a fresh call). After the arguments and the
zeroing succeed, the results are `CallRel`-related as soon as the callee
body's results are `BodyRel`-related (`body`, discharged by w3l-sim-calls,
whose intrinsic side holds the re-entry with `k` frames left) and `BodyRel`
survives both frame exits (`leave`). `n` and `k` are independent. -/
theorem related {E : Env} {Γs : RCtx} {C : Contract} {Γ Γ' ps rs : Ctx}
    (G : Glob E) (program : Program G.prog) (plan : FailureExecution.RuntimePlan) (n k : Nat)
    (F : Fr) (path : List Nat) (calls : List Decl) {sps srs : List STy} (d : Decl)
    (hs : d.fnSig E = some (sps, srs)) (sargs : RConvArgs E Γs sps)
    (st after : AssumptionV2.State E Γs) (vs : Vals E.layout sps) (rv : Vals E.layout srs)
    (entered : AssumptionV2.State E []) {b : RBody E}
    (σ : State C Γ) (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (step : Nat → (Unit → Prog C (rs ++ ps) (rs ++ ps)) → Prog C (rs ++ ps) (rs ++ ps))
    (a : TEnv C σ.H ps)
    {BodyRel : Result E [] (Locals E.layout b.locals) →
      TRes (Out C (ret.enterT (σ.withEnv a)).st.H (rs ++ ps)) → Prop}
    {CallRel : Result E Γs (RVal E.layout (.ret srs)) → TRes (Out C σ.H Γ') → Prop}
    (found : G.prog.body (G.dispatchFn F.contract d) = some b)
    (frame : srs.reverseAux (sps.reverseAux []) = b.locals)
    (sourceArgs : ((family G program plan (n + 2)).converted F true (path ++ [0]) calls
      sargs).run st = (.ok vs, after))
    (zeroed : (zeroVals (n + 1) srs).run (L0 E, after.2) = (.ok rv, entered))
    (intrinsicArgs : args.evalT σ = .ok a)
    (body : BodyRel
      ((((family G program plan (n + 1)).bodyCall G program calls) (path ++ [1] ++ [0])
        { F with checked := true } true (G.dispatchFn F.contract d) b found
        (frame ▸ rv.onto (vs.onto (L0 E)))).run entered)
      (Prog.run (ret.enterT (σ.withEnv a)).st (step k fun _ => recUnroll Prog.recBase step k)))
    (leave : ∀ sourceBody intrinsicBody, BodyRel sourceBody intrinsicBody →
      CallRel (SourceCall.exit after.1 (SourceCall.deliver srs sourceBody))
        (IntrinsicCall.exit ret (step k fun _ => recUnroll Prog.recBase step k).ext σ
          (ret.enterT (σ.withEnv a)) intrinsicBody)) :
    CallRel (((family G program plan (n + 3)).expression F true path calls
        (.call d hs sargs)).run st)
      (Stmt.run σ (.callRec f (k + 1) args ret fun _ => recUnroll Prog.recBase step (k + 1))) :=
  CallFrameExecution.related G F (n + 2) (n + 1)
    ((family G program plan (n + 2)).expressionCalls F true calls)
    ((family G program plan (n + 1)).bodyCall G program calls) path d hs sargs st after vs rv
    entered σ f args ret (step k fun _ => recUnroll Prog.recBase step k) a (fun _ => rfl) found
    frame sourceArgs zeroed intrinsicArgs body leave

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.RecursiveCallFrame
