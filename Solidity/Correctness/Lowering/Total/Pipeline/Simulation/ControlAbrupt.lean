import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Source.AssumptionV2.Execution
import Solidity.Lowering.V08.AbiObservations

/-! Exact abrupt-statement executions for the loop-lowering simulation
(w3l-control-abrupt-execution), decoder- and relation-independent: operands
enter only as named evaluation hypotheses. `Src`: Source `require`, `require(c,
m)`, `assert`, `revert`, `revert(m)`, `revertError`, the rethrow (`revertRaw`'s
Source form) and assumption refusal. `Tgt`: the statements `Arms.lean` emits
(`hoistStmt`, `elabStmt1`). `requireMsg`/`revertMsg` become `require`/`revert`,
or carry `Error(m)` where retained. `requireReason c m` captures `c`, then a
non-literal `m` into a memory local, then runs `ite c [] [revertReason x]`: both
sides read `c`, then `m`, then test (`Src.requireMsg_eq`, `Tgt.capture_then`).
The self-call `assert` is `ite c [] [revertData Panic(1)]`; `revertReason`,
`revertRaw`, `revertErr` are captures then `revertData`, or `revert`.
`requireErr c E args` is `requireReason c E(args)` for an unknown `E`,
`ite c (eval?) [revertErr E args]` in a self-call, else `require c` or
`ite c [eval args] [eval args, revert]` (`Tgt.requireWith_fail`); the Source has
no `require(c, E(args))` (`Src.require_reason_stringy`). `Agree` states
`Simulation.Final`'s error clause with the named counterexamples
`requireMsg_unretained` and `revertErr_unretained`. -/

namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlAbrupt

namespace Src
open Solidity.Source EM

variable {E : Env} {Γ : RCtx}

theorem run_bind_ok {α β : Type} {m : EM E Γ α} {k : α → EM E Γ β}
    {x x' : EMState E Γ} {a : α} (h : m.run x = (.ok a, x')) :
    (m >>= k).run x = (k a).run x' := by
  rw [ExceptT.run_bind]; show StateT.bind _ _ x = _; simp only [StateT.bind, h]; rfl

theorem run_bind_err {α β : Type} {m : EM E Γ α} {k : α → EM E Γ β}
    {x x' : EMState E Γ} {e : Halt} (h : m.run x = (.error e, x')) :
    (m >>= k).run x = (.error e, x') := by
  rw [ExceptT.run_bind]; show StateT.bind _ _ x = _; simp only [StateT.bind, h]; rfl

/-- One step of a builtin that is neither `addmod` nor `mulmod`. -/
local macro "unfold_builtin" : tactic => `(tactic| simp only [evalBuiltin, evalArgs, reduceCtorEq,
  decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true, if_false, bind_assoc])

variable (G : Glob E) (F : Fr) (n : Nat) (plan : FailureExecution.RuntimePlan) (ck : Bool)

/-- `require(c)`: the condition is read, then the run continues or reverts
with empty data; a failing read is the result. -/
theorem require_eq (c : RExpr E Γ .bool) {x x' : EMState E Γ} {rv : RVal E.layout .bool}
    {b : Bool} (hc : (evalE G F (n + 1) c plan ck).run x = (.ok rv, x'))
    (hv : rv.get = .ok (.bool b)) :
    (evalBuiltin G F (n + 3) .require (.cons c .nil) (.tuple []) plan ck).run x =
      if b then (.ok RVal.unit, x') else (.error (.revert []), x') := by
  unfold_builtin; rw [run_bind_ok hc]
  cases b <;> simp [hv, getV, EM.lift, EM.halt] <;> rfl

/-- A failing condition read is the result of `require(c)` and `assert(c)`. -/
theorem check_operand (c : RExpr E Γ .bool) {x x' : EMState E Γ} {h : Halt}
    (hc : (evalE G F (n + 1) c plan ck).run x = (.error h, x')) :
    (evalBuiltin G F (n + 3) .require (.cons c .nil) (.tuple []) plan ck).run x = (.error h, x') ∧
    (evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple []) plan ck).run x = (.error h, x') := by
  constructor <;> (unfold_builtin; rw [run_bind_err hc])

/-- `require(c, m)`: both operands are read, left to right, before the test;
a false condition reverts with `Error(bytes of m)`. -/
theorem requireMsg_eq {τ : STy} (c : RExpr E Γ .bool) (m : RExpr E Γ τ)
    {x x₁ x₂ : EMState E Γ} {rv : RVal E.layout .bool} {mv : RVal E.layout τ} {b : Bool}
    (hc : (evalE G F (n + 2) c plan ck).run x = (.ok rv, x₁))
    (hm : (evalE G F (n + 1) m plan ck).run x₁ = (.ok mv, x₂))
    (hv : rv.get = .ok (.bool b)) :
    (evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x =
      if b then (.ok RVal.unit, x₂)
      else ((do halt (.revert (errorData (← bytesOfRV F (n + 3) mv))) :
        EM E Γ (RVal E.layout (.tuple []))).run x₂) := by
  unfold_builtin; rw [run_bind_ok hc, run_bind_ok hm]
  cases b <;> simp [hv, getV, EM.lift] <;> rfl

/-- The failing `require(c, m)` with the reason's bytes read. -/
theorem requireMsg_fail {τ : STy} (c : RExpr E Γ .bool) (m : RExpr E Γ τ)
    {x x₁ x₂ x₃ : EMState E Γ} {rv : RVal E.layout .bool} {mv : RVal E.layout τ} {bs : Roadmap.Bytes}
    (hc : (evalE G F (n + 2) c plan ck).run x = (.ok rv, x₁))
    (hm : (evalE G F (n + 1) m plan ck).run x₁ = (.ok mv, x₂))
    (hv : rv.get = .ok (.bool false)) (hb : (bytesOfRV F (n + 3) mv).run x₂ = (.ok bs, x₃)) :
    (evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x =
      (.error (.revert (errorData bs)), x₃) := by
  rw [requireMsg_eq G F n plan ck c m hc hm hv, if_neg Bool.false_ne_true, run_bind_ok hb]; rfl

/-- A failing read of `c` ends `require(c, m)` before `m` is read; a failing
read of `m` ends it even when `c` holds. -/
theorem requireMsg_operand {τ : STy} (c : RExpr E Γ .bool) (m : RExpr E Γ τ)
    {x x₁ x₂ : EMState E Γ} {rv : RVal E.layout .bool} {h : Halt} :
    ((evalE G F (n + 2) c plan ck).run x = (.error h, x₁) →
      (evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x = (.error h, x₁)) ∧
    ((evalE G F (n + 2) c plan ck).run x = (.ok rv, x₁) → (evalE G F (n + 1) m plan ck).run x₁ = (.error h, x₂) →
      (evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple []) plan ck).run x = (.error h, x₂)) :=
  ⟨fun hc => by unfold_builtin; rw [run_bind_err hc],
    fun hc hm => by unfold_builtin; rw [run_bind_ok hc, run_bind_err hm]⟩

/-- `assert(c)`: a false condition is `Panic(0x01)`'s revert. -/
theorem assert_eq (c : RExpr E Γ .bool) {x x' : EMState E Γ} {rv : RVal E.layout .bool}
    {b : Bool} (hc : (evalE G F (n + 1) c plan ck).run x = (.ok rv, x'))
    (hv : rv.get = .ok (.bool b)) :
    (evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple []) plan ck).run x =
      if b then (.ok RVal.unit, x') else (.error (.revert (panicData .assert)), x') := by
  unfold_builtin; rw [run_bind_ok hc]
  cases b <;> simp [hv, getV, EM.lift, Source.panic] <;> rfl

/-- `revert(m)`: the reason read, then `Error(bytes)`. -/
theorem revertMsg_eq {τ : STy} (m : RExpr E Γ τ) {x x₁ x₂ : EMState E Γ}
    {mv : RVal E.layout τ} {bs : Roadmap.Bytes}
    (hm : (evalE G F (n + 1) m plan ck).run x = (.ok mv, x₁))
    (hb : (bytesOfRV F (n + 2) mv).run x₁ = (.ok bs, x₂)) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x =
      (.error (.revert (errorData bs)), x₂) := by
  unfold_builtin; rw [run_bind_ok hm]; simp only [pure_bind]; rw [run_bind_ok hb]; rfl

theorem revertMsg_operand {τ : STy} (m : RExpr E Γ τ) {x x₁ : EMState E Γ} {h : Halt}
    (hm : (evalE G F (n + 1) m plan ck).run x = (.error h, x₁)) :
    (evalBuiltin G F (n + 3) .revert (.cons m .nil) (.tuple []) plan ck).run x =
      (.error h, x₁) := by
  unfold_builtin; rw [run_bind_err hm]

/-- A unit builtin read as an expression is the builtin, whatever the
calldata mode: the unit type holds no calldata. -/
theorem evalE_builtin {σs : List STy} (b : Builtin) (args : RArgs E Γ σs)
    (h : b.callTy E.isBase E.mapFree σs = some (.tuple [])) :
    evalE G F (n + 1) (.builtin b args h) plan ck = evalBuiltin G F n b args (.tuple []) plan ck := by
  cases ck <;> rfl

/-- The statement `b(args);`: the builtin runs on the statement's locals, the
caller's locals come back, and the builtin's halt is the statement's. -/
theorem stmt_builtin {R : List STy} {M : Bool} {k : SCtx} {σs : List STy} (nps : Nat)
    (ph : Option (Ph E)) (b : Builtin) (args : RArgs E Γ σs)
    (h : b.callTy E.isBase E.mapFree σs = some (.tuple [])) (l : Locals E.layout Γ) (lo : Locals E.layout [])
    {s s' : St E} {l' : Locals E.layout Γ} {r : Except Halt (RVal E.layout (.tuple []))}
    (hb : (evalBuiltin G F n b args (.tuple []) plan ck).run (l, s) = (r, (l', s'))) :
    (execS G F (n + 2) nps ph (.expr (.builtin b args h) : RStmt E R M k Γ Γ) l plan ck).run
        (lo, s) =
      ((match r with | .ok _ => .ok (.normal l') | .error e => .error e), (lo, s')) := by
  simp only [execS, evalE_builtin]
  have hs := run_sub l (evalBuiltin G F n b args (.tuple []) plan ck) lo s
  rw [hb] at hs
  cases r with
  | ok a => rw [run_bind_ok hs]; rfl
  | error e => rw [run_bind_err hs]

/-- `revert E(a, b);` (`RStmt.revertError`): the arguments read and
converted in the statement's scope, ABI-encoded, then the selector of `E`
(through the glob's selector) and the encoding as revert data. -/
theorem revertError_eq {R : List STy} {M : Bool} {k : SCtx} {ps : List STy} (nps : Nat)
    (ph : Option (Ph E)) (er : Decl) (h : er.paramTys E = some ps) (args : RConvArgs E Γ ps)
    (l l₁ : Locals E.layout Γ) (lo : Locals E.layout []) {s s₁ : St E} {vs : Vals E.layout ps}
    {x₂ : EMState E []} {data : Roadmap.Bytes}
    (ha : (evalConvArgs G F n args plan ck).run (l, s) = (.ok vs, (l₁, s₁)))
    (hd : (encodeVals (Γ := []) F n false vs.toR).run (lo, s₁) = (.ok data, x₂)) :
    (execS G F (n + 1) nps ph (.revertError er h args : RStmt E R M k Γ Γ) l plan ck).run (lo, s) =
      (.error (.revert (G.selector (sigOf E.layout er.name ps) ++ data)), x₂) := by
  have hs := run_sub l (evalConvArgs G F n args plan ck) lo s; rw [ha] at hs
  simp only [execS]; rw [run_bind_ok hs]; simp only []; rw [run_bind_ok hd]; rfl

theorem revertError_operand {R : List STy} {M : Bool} {k : SCtx} {ps : List STy} (nps : Nat)
    (ph : Option (Ph E)) (er : Decl) (h : er.paramTys E = some ps) (args : RConvArgs E Γ ps)
    (l l₁ : Locals E.layout Γ) (lo : Locals E.layout []) {s s₁ : St E} {e : Halt}
    (ha : (evalConvArgs G F n args plan ck).run (l, s) = (.error e, (l₁, s₁))) :
    (execS G F (n + 1) nps ph (.revertError er h args : RStmt E R M k Γ Γ) l plan ck).run (lo, s) =
      (.error e, (lo, s₁)) := by
  have hs := run_sub l (evalConvArgs G F n args plan ck) lo s; rw [ha] at hs
  simp only [execS]; rw [run_bind_err hs]

/-- `revertRaw(m)` in the Source, the rethrow of a memory buffer: its bytes,
read from the heap, are the revert data. -/
theorem rethrow_eq {R : List STy} {M : Bool} {k : SCtx} (nps : Nat) (ph : Option (Ph E))
    (i : Source.Idx Γ (.bytes .memory)) (l : Locals E.layout Γ) {q : (STy.bytes .memory).loc? = some .memory} {a : Nat}
    {x x' : EMState E []} {bs : Roadmap.Bytes} (hl : l.get i = .memRef q a)
    (hb : (heapBytes a : EM E [] _).run x = (.ok bs, x')) :
    (execS G F (n + 1) nps ph (.rethrow i : RStmt E R M k Γ Γ) l plan ck).run x =
      (.error (.revert bs), x') := by
  simp only [execS, hl]; rw [run_bind_ok hb]; rfl

/-- A two-operand Source `require` takes a string reason only: there is no
Source `require(c, E(args))`. -/
theorem require_reason_stringy {ib : DeclName → DeclName → Bool} {mf : DeclName → Bool}
    {c m r : STy} (h : Builtin.require.callTy ib mf [c, m] = some r) : m.isStringy := by
  simp only [Builtin.callTy] at h; split at h <;> simp_all

/-- An assumption guard (`AM.check`, any evaluator and site) read as false is
a refusal recording the states before and after the read, by its `refused`
constructor, not a Source halt. No Source `assume(false)` statement is bound here. -/
theorem assume_refused {Γ : RCtx} (evaluate : RExpr E Γ .bool → AssumptionV2.AM E Γ Bool)
    (point : AssumptionV2.Point E Γ) (before after : AssumptionV2.State E Γ)
    (h : (evaluate point.site.guard.expression).run before = (.ok false, after)) :
    (AssumptionV2.AM.check evaluate point).run before =
      (.error (.refused ⟨Γ, point, before, after⟩), after) := by
  unfold AssumptionV2.AM.check
  simp only [ExceptT.run, ExceptT.mk]
  rw [show evaluate point.site.guard.expression before = (.ok false, after) from h]

end Src

namespace Tgt
open IntrinsicExhaustionSites

variable {C : Contract} {Γ : Ctx}

/-- `require(c)` and `assert(c)` as emitted outside a self-call: the condition
read once, then the unchanged state, or the empty revert and the code-less panic. -/
theorem check_eq (c : Val C Γ .bool) (s : State C Γ) {v : PrimTy.bool.Denote} (hc : c.evalT s = .ok v) :
    Stmt.run s (.require c) = (if boolT v then .ok ⟨s, List.prefix_refl _⟩ else .error .revert) ∧
    Stmt.run s (.assert c) = if boolT v then .ok ⟨s, List.prefix_refl _⟩ else .error .panic :=
  ⟨by show TRun.require c s = _; simp only [TRun.require, hc, bind, Except.bind]; split <;> rfl,
    by show TRun.assert c s = _; simp only [TRun.assert, hc, bind, Except.bind]; split <;> rfl⟩

/-- A failing condition read is the result of `require` and `assert`. -/
theorem check_operand (c : Val C Γ .bool) (s : State C Γ) {h : THalt} (hc : c.evalT s = .error h) :
    Stmt.run s (.require c) = .error h ∧ Stmt.run s (.assert c) = .error h :=
  ⟨by show TRun.require c s = _; simp only [TRun.require, hc, bind, Except.bind],
    by show TRun.assert c s = _; simp only [TRun.assert, hc, bind, Except.bind]⟩

/-- `assume(false);`: exhaustion, never divergence. -/
theorem assumeFalse_eq (s : State C Γ) :
    Stmt.run s (.assumeFalse : Stmt C Γ Γ) = .error .exhausted ∧
      Stmt.run s (.assumeFalse : Stmt C Γ Γ) ≠ .error .diverge :=
  ⟨assumeFalse_exhausted s, by rw [assumeFalse_exhausted s]; exact fun h => nomatch h⟩

/-- Revert data as emitted (`Stmt.revertData`): the parts read in order, then
a revert with their bytes. -/
theorem revertData_eq (d : List (RevPart C Γ)) (s : State C Γ) {bss : List (List UInt8)}
    (hd : d.mapM (·.evalT s) = .ok bss) :
    Stmt.run s (.revertData d) = .error (THalt.ofData bss.flatten) := by
  show TRun.revertData d s = _; simp only [TRun.revertData, hd, bind, Except.bind]

theorem revertData_operand (d : List (RevPart C Γ)) (s : State C Γ) {h : THalt}
    (hd : d.mapM (·.evalT s) = .error h) : Stmt.run s (.revertData d) = .error h := by
  show TRun.revertData d s = _; simp only [TRun.revertData, hd, bind, Except.bind]

/-- The guard `if (c) { T } else { P }` (`requireMsg`, `requireReason`,
`requireErr` and the self-frame `assert`): the taken branch's run, its
locals popped. -/
theorem ite_eq {Δ Ω : Ctx} (c : Val C Γ .bool) (T : Prog C Γ Δ) (P : Prog C Γ Ω) (s : State C Γ)
    {v : PrimTy.bool.Denote} (hc : c.evalT s = .ok v) :
    Stmt.run s (.ite c T P) = if boolT v then (Prog.run s T).map (fun o => ⟨o.st.drop T.ext, o.ext⟩)
      else (Prog.run s P).map fun o => ⟨o.st.drop P.ext, o.ext⟩ := by
  show TRun.ite c _ (Prog.runR T) _ (Prog.runR P) s = _
  simp only [TRun.ite, hc, bind, Except.bind]

theorem guard_operand {Δ Ω : Ctx} (c : Val C Γ .bool) (T : Prog C Γ Δ) (P : Prog C Γ Ω)
    (s : State C Γ) {h : THalt} (hc : c.evalT s = .error h) : Stmt.run s (.ite c T P) = .error h := by
  show TRun.ite c _ (Prog.runR T) _ (Prog.runR P) s = _
  simp only [TRun.ite, hc, bind, Except.bind]

/-- A failing guard whose branch is one revert-data statement halts with its data. -/
theorem guard_revertData_fail (c : Val C Γ .bool) (d : List (RevPart C Γ)) (s : State C Γ)
    {v : PrimTy.bool.Denote} (hc : c.evalT s = .ok v) (hv : boolT v = false)
    {bss : List (List UInt8)} (hd : d.mapM (·.evalT s) = .ok bss) :
    Stmt.run s (.ite c .nil (.cons (.revertData d) .nil)) = .error (THalt.ofData bss.flatten) := by
  rw [ite_eq c .nil _ s hc, hv, if_neg Bool.false_ne_true]
  show (TRun.seq (TRun.revertData d) _ s).map _ = _
  simp only [TRun.seq, TRun.revertData, hd, bind, Except.bind, Except.map]

/-- Operand captures before a failure statement (`revertErr`, memory
reasons): a failing capture is the halt, else the failure runs on the
captured state. -/
theorem capture_then {Δ Ω : Ctx} (cap : Stmt C Γ Δ) (fail : Stmt C Δ Ω) (s : State C Γ)
    {h : THalt} :
    (Stmt.run s cap = .error h → Prog.run s (.cons cap (.cons fail .nil)) = .error h) ∧
    ∀ o, Stmt.run s cap = .ok o → Stmt.run o.st fail = .error h →
      Prog.run s (.cons cap (.cons fail .nil)) = .error h := by
  refine ⟨fun hc => ?_, fun o hc hf => ?_⟩ <;> show TRun.seq (Stmt.runR cap) _ s = _ <;>
    simp only [TRun.seq] <;> rw [show Stmt.runR cap s = _ from hc]
  show (TRun.seq (Stmt.runR fail) _ o.st).map _ = _
  simp only [TRun.seq]; rw [show Stmt.runR fail o.st = _ from hf]; rfl

/-- `requireWith c args` failing (`requireErr` outside a self-call): the
arguments read, then the data-less revert; a failing read is the halt. -/
theorem requireWith_fail {Δ Ω : Ctx} (c : Val C Γ .bool) (T : Prog C Γ Δ) (ev : Stmt C Γ Ω)
    (s : State C Γ) {v : PrimTy.bool.Denote} (hc : c.evalT s = .ok v) (hv : boolT v = false) :
    (∀ o, Stmt.run s ev = .ok o →
      Stmt.run s (.ite c T (.cons ev (.cons .revert .nil))) = .error .revert) ∧
    ∀ h, Stmt.run s ev = .error h → Stmt.run s (.ite c T (.cons ev (.cons .revert .nil))) = .error h := by
  rw [ite_eq c T _ s hc, hv, if_neg Bool.false_ne_true]
  exact ⟨fun o he => by rw [((capture_then ev .revert s).2 o he rfl)]; rfl,
    fun h he => by rw [((capture_then ev .revert s).1 he)]; rfl⟩

/-- The abrupt forms end: none diverges or exhausts except `assume(false)`. -/
theorem abrupt_ends (c : Val C Γ .bool) (d : List (RevPart C Γ)) (s : State C Γ) :
    (Stmt.run s (.require c)).Ends ∧ (Stmt.run s (.assert c)).Ends ∧
      (Stmt.run s (.revert : Stmt C Γ Γ)).Ends ∧ (Stmt.run s (.revertData d)).Ends :=
  ⟨require_ends c s, assert_ends c s, ⟨nofun, nofun⟩, atomicNonproducer_ends (.revertData d) trivial s⟩

end Tgt

namespace Agree
open Solidity.Source
open Solidity.Lowering.V08 (panicData_transport errorData_transport)

/-- The error clause of `Simulation.Final`: a target halt matches Source
revert data `d` when it carries `d`, or when it is the code-less panic and
`d` is some panic's data. Neither side's state is read (rollback). -/
@[reducible] def HaltAgrees (d : Roadmap.Bytes) (h : THalt) : Prop :=
  h = THalt.ofData d ∨ (h = .panic ∧ ∃ c, d = panicData c)

theorem final_error_iff {s : SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}
    (rel : Simulation.StateRelation s.env C) (m : Lowering.V07.ContextMap s.before Γ)
    (m' : Lowering.V07.ContextMap s.after Δ) (emb : Thin Γ Δ) (G : Source.Glob s.env) (F : Source.Fr)
    (d : Roadmap.Bytes) (st : Source.Locals s.env.layout [] × Source.St s.env) (h : THalt) :
    Simulation.Final rel m m' emb G F (.error (.revert d), st) (.error h : TRes (Out C H Δ)) ↔
      HaltAgrees d h := Iff.rfl

/-- The plain revert agrees exactly with empty data. -/
theorem revert_iff (d : Roadmap.Bytes) : HaltAgrees d .revert ↔ d = [] := by
  cases d <;> simp [THalt.ofData] <;> exact Or.inl rfl

/-- `assert` outside a self-call: `Panic(0x01)` against the code-less panic. -/
theorem assert_panic : HaltAgrees (panicData .assert) .panic := Or.inr ⟨rfl, _, rfl⟩

/-- `assert` in a self-call: the emitted `Panic(0x01)` bytes are the Source's. -/
theorem assert_self : HaltAgrees (panicData .assert) (THalt.ofData (Semantics.encodePanic 1)) :=
  Or.inl (by rw [panicData_transport]; rfl)

/-- A retained reason (`revert("m")`, `require(c, "m")` where a `try` reads it):
`Error(m)`'s bytes on both sides, for the same bytes. -/
theorem reason (bs : Roadmap.Bytes) (hb : bs.length < 2 ^ 256) :
    HaltAgrees (errorData bs) (THalt.ofData (Semantics.encodeError bs)) :=
  Or.inl (by rw [errorData_transport bs hb])

/-- **Counterexample `requireMsg_unretained`.** Where no `try` reads the data
the producer emits `require(c, "m")` and `revert("m")` as the data-less
revert (`Arms.lean`, `requireMsg`/`revertMsg` without `retainFailureData`),
while the Source reverts with `Error(m)`: the payloads disagree for every
message, so `Simulation.Final` fails on this pair. Recorded, not weakened. -/
theorem requireMsg_unretained (bs : Roadmap.Bytes) : ¬ HaltAgrees (errorData bs) .revert := by
  rw [revert_iff]; simp [errorData, errorSelector]

/-- **Counterexample `revertErr_unretained`.** Likewise a custom error emitted
without its data disagrees whenever the Source data is nonempty. -/
theorem revertErr_unretained (sel data : Roadmap.Bytes) (hs : sel ≠ []) :
    ¬ HaltAgrees (sel ++ data) .revert := by
  rw [revert_iff]; intro h; exact hs (List.append_eq_nil_iff.mp h).1

end Agree

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlAbrupt
