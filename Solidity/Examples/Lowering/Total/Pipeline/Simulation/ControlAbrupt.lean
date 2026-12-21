import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.AllocBytes
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Source.AssumptionV2.Execution

/-! Controls for the abrupt-statement executions: literal operands on the
Source side, emitted statements on the target side. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlAbrupt

open Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ControlAbrupt
open Solidity.Source

variable {E : Env} {Γ : RCtx} (G : Glob E) (F : Fr) (n : Nat) (x : EMState E Γ)

/-- `require` passing and failing, without and with a message, and
`assert(false)` with `Panic(0x01)`. -/
example (bs : Roadmap.Bytes) :
    (evalBuiltin G F (n + 3) .require (.cons (.bool true) .nil) (.tuple [])).run x =
      (.ok RVal.unit, x) ∧
    (evalBuiltin G F (n + 3) .require (.cons (.bool false) .nil) (.tuple [])).run x =
      (.error (.revert []), x) ∧
    (evalBuiltin G F (n + 4) .require (.cons (.bool true) (.cons (.str bs) .nil)) (.tuple [])).run x =
      (.ok RVal.unit, x) ∧
    (evalBuiltin G F (n + 4) .require (.cons (.bool false) (.cons (.str bs) .nil)) (.tuple [])).run x =
      (.error (.revert (errorData bs)), x) ∧
    (evalBuiltin G F (n + 3) .assert (.cons (.bool false) .nil) (.tuple [])).run x =
      (.error (.revert (panicData .assert)), x) ∧ PanicCode.assert.code = 0x01 :=
  ⟨(Src.require_eq G F n none true (.bool true) (b := true) rfl rfl).trans rfl,
    (Src.require_eq G F n none true (.bool false) (b := false) rfl rfl).trans rfl,
    (Src.requireMsg_eq G F n none true (.bool true) (.str bs) (b := true) rfl rfl rfl).trans rfl,
    Src.requireMsg_fail G F n none true (.bool false) (.str bs) rfl rfl rfl rfl,
    (Src.assert_eq G F n none true (.bool false) (b := false) rfl rfl).trans rfl, rfl⟩

/-- A reverting operand: `require(true, revert())` reverts while reading the
reason, although the condition holds. -/
example (h : Builtin.revert.callTy E.isBase E.mapFree [] = some (.tuple [])) :
    (evalBuiltin G F (n + 6) .require
      (.cons (.bool true) (.cons (.builtin .revert .nil h) .nil)) (.tuple [])).run x =
      (.error (.revert []), x) :=
  (Src.requireMsg_operand G F (n + 2) none true (.bool true) _).2 rfl rfl

/-- A custom-error revert without arguments: the selector, then no words. -/
example {R : List STy} {M : Bool} {k : SCtx} (er : Decl) (h : er.paramTys E = some [])
    (l : Locals E.layout Γ) (lo : Locals E.layout []) (s : St E) :
    (execS G F (n + 2) 0 none (.revertError er h .nil : RStmt E R M k Γ Γ) l).run (lo, s) =
      (.error (.revert (G.selector (sigOf E.layout er.name []) ++ [])), (lo, s)) :=
  Src.revertError_eq G F (n + 1) none true 0 none er h .nil l l lo rfl rfl

/-- `revert()`, `revert("m")`, `revert(revert())`, and the statement
`require(false);` with the caller's locals restored. -/
example (bs : Roadmap.Bytes) (h : Builtin.revert.callTy E.isBase E.mapFree [] = some (.tuple []))
    {R : List STy} {M : Bool} {k : SCtx} (hr : Builtin.require.callTy E.isBase E.mapFree [.bool] =
      some (.tuple [])) (l : Locals E.layout Γ) (lo : Locals E.layout []) (s : St E) :
    (evalBuiltin G F (n + 2) .revert (.nil : RArgs E Γ []) (.tuple [])).run x = (.error (.revert []), x) ∧
    (evalBuiltin G F (n + 3) .revert (.cons (.str bs) .nil) (.tuple [])).run x =
      (.error (.revert (errorData bs)), x) ∧
    (evalBuiltin G F (n + 5) .revert (.cons (.builtin .revert .nil h) .nil) (.tuple [])).run x =
      (.error (.revert []), x) ∧
    (execS G F (n + 5) 0 none (.expr (.builtin .require (.cons (.bool false) .nil) hr) :
      RStmt E R M k Γ Γ) l).run (lo, s) = (.error (.revert []), (lo, s)) :=
  ⟨rfl, Src.revertMsg_eq G F n none true (.str bs) rfl rfl,
    Src.revertMsg_operand G F (n + 2) none true _ rfl,
    Src.stmt_builtin G F (n + 3) none true 0 none .require _ hr l lo
      ((Src.require_eq G F n none true (.bool false) (b := false) rfl rfl).trans rfl)⟩

/-- Failing condition, argument and guard reads are the results. -/
example {τ : STy} (c : RExpr E Γ .bool) (m : RExpr E Γ τ) {x' : EMState E Γ} {e : Halt}
    (hc : (evalE G F (n + 1) c).run x = (.error e, x'))
    (hc₂ : (evalE G F (n + 2) c).run x = (.error e, x')) {R : List STy} {M : Bool} {k : SCtx}
    {ps : List STy} (er : Decl) (h : er.paramTys E = some ps) (args : RConvArgs E Γ ps)
    (l l₁ : Locals E.layout Γ) (lo : Locals E.layout []) {s s₁ : St E}
    (ha : (evalConvArgs G F n args).run (l, s) = (.error e, (l₁, s₁))) :
    (evalBuiltin G F (n + 3) .require (.cons c .nil) (.tuple [])).run x = (.error e, x') ∧
    (evalBuiltin G F (n + 3) .assert (.cons c .nil) (.tuple [])).run x = (.error e, x') ∧
    (evalBuiltin G F (n + 4) .require (.cons c (.cons m .nil)) (.tuple [])).run x = (.error e, x') ∧
    (execS G F (n + 1) 0 none (.revertError er h args : RStmt E R M k Γ Γ) l).run (lo, s) =
      (.error e, (lo, s₁)) :=
  ⟨(Src.check_operand G F n none true c hc).1, (Src.check_operand G F n none true c hc).2,
    (Src.requireMsg_operand G F n none true c m (rv := .val (.bool true)) (x₂ := x)).1 hc₂,
    Src.revertError_operand G F n none true 0 none er h args l l₁ lo ha⟩

/-- `revertRaw(m)` (the rethrow) reverts with the buffer's bytes; a Source
`require` reason is a string, never `E(args)`. -/
example {R : List STy} {M : Bool} {k : SCtx} (i : Source.Idx Γ (.bytes .memory))
    (l : Locals E.layout Γ) (q) (hl : l.get i = .memRef q 7) (x : EMState E []) {bs x'}
    (hb : (heapBytes 7 : EM E [] _).run x = (.ok bs, x')) :
    (execS G F (n + 1) 0 none (.rethrow i : RStmt E R M k Γ Γ) l).run x = (.error (.revert bs), x') ∧
    ¬ ∃ r, Builtin.require.callTy E.isBase E.mapFree [.bool, .int .u256] = some r :=
  ⟨Src.rethrow_eq G F n none true 0 none i l hl hb, fun ⟨_, h⟩ => nomatch Src.require_reason_stringy h⟩

/-- `assume(false)` read in the assumption semantics is a refusal. -/
example (ev : RExpr E Γ .bool → AssumptionV2.AM E Γ Bool) (p : AssumptionV2.Point E Γ)
    (b a : AssumptionV2.State E Γ) (h : (ev p.site.guard.expression).run b = (.ok false, a)) :
    (AssumptionV2.AM.check ev p).run b = (.error (.refused ⟨Γ, p, b, a⟩), a) :=
  Src.assume_refused ev p b a h

section Target
variable {C : Contract} {Γ : Ctx} (t : State C Γ)

/-- The emitted `require`, passing and failing, `assert` and `revert`. -/
example : Stmt.run t (.require (.simple (.bool true))) = .ok ⟨t, List.prefix_refl _⟩ ∧
    Stmt.run t (.require (.simple (.bool false))) = .error .revert ∧
    Stmt.run t (.assert (.simple (.bool false))) = .error .panic ∧
    Stmt.run t (.revert : Stmt C Γ Γ) = .error .revert :=
  ⟨((Tgt.check_eq _ t (v := true) rfl).1.trans rfl), ((Tgt.check_eq _ t (v := false) rfl).1.trans rfl), ((Tgt.check_eq _ t (v := false) rfl).2.trans rfl), rfl⟩

/-- The emitted custom-error data, selector first. -/
example (sig : String) : Stmt.run t (.revertData [.sel sig]) =
    .error (THalt.ofData (Semantics.selectorBytes (Semantics.customSelector sig))) := by
  rw [Tgt.revertData_eq _ t (bss := [_]) rfl]; rfl

/-- The self-call `assert(false)` guard halts with `Panic(0x01)`, agreeing with the Source. -/
example : Stmt.run t (.ite (.simple (.bool false)) .nil
      (.cons (.revertData [.bytes (Semantics.encodePanic 1)]) .nil)) =
      .error (THalt.ofData (Semantics.encodePanic 1)) ∧
    Agree.HaltAgrees (panicData .assert) (THalt.ofData (Semantics.encodePanic 1)) :=
  ⟨(Tgt.guard_revertData_fail _ _ t (v := false) rfl rfl (bss := [Semantics.encodePanic 1]) rfl).trans
    (by rw [List.flatten_cons, List.flatten_nil, List.append_nil]), Agree.assert_self⟩

/-- `assume(false)` exhausts; it does not diverge. -/
example : Stmt.run t (.assumeFalse : Stmt C Γ Γ) ≠ .error .diverge := (Tgt.assumeFalse_eq t).2

/-- Failing operand reads; a capture before a failure; the forms end. -/
example (c : Val C Γ .bool) (d : List (RevPart C Γ)) {h : THalt} (hc : c.evalT t = .error h)
    (hd : d.mapM (·.evalT t) = .error h) :
    Stmt.run t (.require c) = .error h ∧ Stmt.run t (.assert c) = .error h ∧
    Stmt.run t (.ite c .nil (.cons (.revertData d) .nil)) = .error h ∧
    Stmt.run t (.revertData d) = .error h ∧
    Prog.run t (.cons (.require (.simple (.bool true))) (.cons .revert .nil)) = .error .revert ∧
    (Stmt.run t (.revertData d)).Ends :=
  ⟨(Tgt.check_operand c t hc).1, (Tgt.check_operand c t hc).2, Tgt.guard_operand c _ _ t hc,
    Tgt.revertData_operand d t hd,
    (Tgt.capture_then _ _ t).2 _ (((Tgt.check_eq _ t (v := true) rfl).1.trans rfl)) rfl,
    (Tgt.abrupt_ends c d t).2.2.2⟩

/-- `requireErr` outside a self-call (`requireWith`): a passing guard runs the
arguments, a failing one reverts after them; the rethrown bytes agree. -/
example (ev : Stmt C Γ Γ) (o) (he : Stmt.run t ev = .ok o) (bs : Roadmap.Bytes) :
    Stmt.run t (.ite (.simple (.bool true)) (.cons ev .nil) (.cons ev (.cons .revert .nil))) =
      (Prog.run t (.cons ev .nil)).map (fun o => ⟨o.st.drop (Prog.cons ev .nil).ext, o.ext⟩) ∧
    Stmt.run t (.ite (.simple (.bool false)) (.cons ev .nil) (.cons ev (.cons .revert .nil))) =
      .error .revert ∧ Agree.HaltAgrees bs (THalt.ofData bs) :=
  ⟨(Tgt.ite_eq _ _ _ t (v := true) rfl).trans rfl,
    (Tgt.requireWith_fail _ _ ev t (v := false) rfl rfl).1 o he, Or.inl rfl⟩

end Target

/-- Agreement: a retained reason, the code-less panic; a nonempty custom error
dropped by the producer disagrees, so `Simulation.Final` fails. -/
example {sp : Correctness.Lowering.Total.SourceProgram} {C : Contract} {Γ Δ : Ctx} {H : HTy}
    (rel : Correctness.Lowering.Total.Simulation.StateRelation sp.env C)
    (m : Lowering.V07.ContextMap sp.before Γ) (m' : Lowering.V07.ContextMap sp.after Δ)
    (emb : Thin Γ Δ) (G : Glob sp.env) (F : Fr) (st : Locals sp.env.layout [] × St sp.env) :
    Agree.HaltAgrees (errorData [0x6d]) (THalt.ofData (Semantics.encodeError [0x6d])) ∧
    Agree.HaltAgrees (panicData .assert) .panic ∧ ¬ Agree.HaltAgrees (errorData [0x6d]) .revert ∧
    ¬ Correctness.Lowering.Total.Simulation.Final rel m m' emb G F
      (.error (.revert ([0x01] ++ [])), st) (.error .revert : TRes (Out C H Δ)) :=
  ⟨Agree.reason _ (by decide), Agree.assert_panic, Agree.requireMsg_unretained _,
    fun h => Agree.revertErr_unretained [0x01] [] nofun ((Agree.final_error_iff ..).1 h)⟩

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.ControlAbrupt
