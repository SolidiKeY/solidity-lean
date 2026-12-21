import Solidity.Source.AssumptionV2.Recursive
import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-! Exact result equations (halts and states included) of one `try` and one
`send`: intrinsic (`TRun.tryCall`, `TRun.send`) and recursive Source
(`StatementStep.tryCall`, `send`, `PaymentStep.run`). The callee's outcome and
the clause bodies are hypotheses or scrutinees; no relation, decoder or
agreement of the sides is assumed. `Stmt.catchData` clauses are not covered here. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement

open Solidity.Semantics (lookupBy)

section Intrinsic
variable {C : Contract} {Γ ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx}
  (call : ExtCall C Γ) (rets : Binders ρ)
  (h₁ : Ext (ρ ++ Γ) Γ₁) (ok : TStep C (ρ ++ Γ) Γ₁)
  (h₂ : Ext Γ Γ₂) (err : TStep C Γ Γ₂) (code : CodeBinder κ)
  (h₃ : Ext (κ ++ Γ) Γ₃) (pnc : TStep C (κ ++ Γ) Γ₃)
  (h₄ : Ext Γ Γ₄) (other : TStep C Γ Γ₄) (sargs : Args C Γ ps)
  (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool) (σ : State C Γ)

/-- The state a `Panic` clause starts in: the code bound, if it is named. -/
abbrev panicState (c : Semantics.Word) : State C (κ ++ Γ) :=
  σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env)

local notation "TRY" => TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ

/-- No code at address `0`: the caller reverts, no clause runs. -/
theorem try_zero (hz : (call.addr.evalT σ).1 = 0) : TRY = .error .revert := by
  simp only [TRun.tryCall, hz, if_true]

variable (hz : (call.addr.evalT σ).1 ≠ 0)
include hz
section World
variable (hf : (self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1)) = false)
include hf

/-- An external callee with no entry: the caller reverts. -/
theorem try_world_none (hx : lookupBy (call.keyT σ) σ.tx.ext = none) : TRY = .error .revert := by
  simp only [TRun.tryCall, hz, hf, hx, if_false, Bool.false_eq_true]

/-- External success data that the return locals do not decode: the decoder's halt. -/
theorem try_world_undecoded {vs : List Semantics.Word} {e : THalt}
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.ok vs))
    (hd : rets.decodeT (C := C) (H := σ.H) vs = .error e) : TRY = .error e := by
  simp only [TRun.tryCall, hz, hf, hx, hd, if_false, Bool.false_eq_true, error_bind]

/-- External success: the return locals bound, the success clause's result, scope closed. -/
theorem try_world_ok {vs rest : List Semantics.Word} {r : TEnv C σ.H ρ}
    {res : TRes (Out C σ.H Γ₁)} (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.ok vs))
    (hd : rets.decodeT (C := C) (H := σ.H) vs = .ok (r, rest))
    (hb : ok (σ.withEnv (TEnv.append ρ r σ.env)) = res) :
    TRY = res.map fun o => ⟨o.st.drop ((Ext.append Γ ρ).trans h₁), o.ext⟩ := by
  simp only [TRun.tryCall, hz, hf, hx, hd, ← hb, if_false, Bool.false_eq_true, ok_bind]; rfl

/-- An external `Error(string)`: the `Error` clause from the caller's state. -/
theorem try_world_error {m : List UInt8} {res : TRes (Out C σ.H Γ₂)}
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.error m)) (hb : err σ = res) :
    TRY = res.map fun o => ⟨o.st.drop h₂, o.ext⟩ := by
  simp only [TRun.tryCall, hz, hf, hx, ← hb, if_false, Bool.false_eq_true]

/-- An external `Panic(uint256)`: the `Panic` clause with the entry's code. -/
theorem try_world_panic {c : Semantics.Word} {res : TRes (Out C σ.H Γ₃)}
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.panic c))
    (hb : pnc (panicState code σ c) = res) :
    TRY = res.map fun o => ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩ := by
  simp only [TRun.tryCall, hz, hf, hx, ← hb, if_false, Bool.false_eq_true]; rfl

/-- Any other external failure: the fallback clause from the caller's state. -/
theorem try_world_other {d : List UInt8} {res : TRes (Out C σ.H Γ₄)}
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.other d)) (hb : other σ = res) :
    TRY = res.map fun o => ⟨o.st.drop h₄, o.ext⟩ := by
  simp only [TRun.tryCall, hz, hf, hx, ← hb, if_false, Bool.false_eq_true]
end World
/-- Which clause a failed self frame selects. -/
inductive SelfCatch : THalt → Type where
  | bare : SelfCatch .revert
  | error {d m} (h : Semantics.decodeError d = some m) : SelfCatch (.revertWith d)
  | panicData {d c} (h : Semantics.decodeError d = none) (hp : Semantics.decodePanic d = some c) :
      SelfCatch (.revertWith d)
  | otherData {d} (h : Semantics.decodeError d = none) (hp : Semantics.decodePanic d = none) :
      SelfCatch (.revertWith d)
  | panic : SelfCatch .panic

omit hz in
/-- The exact result of the clause a failed self frame selects. -/
def selfCatchResult {e : THalt} : SelfCatch e → TRes (Out C σ.H Γ)
  | .bare | .otherData _ _ => (other σ).map fun o => ⟨o.st.drop h₄, o.ext⟩
  | .error _ => (err σ).map fun o => ⟨o.st.drop h₂, o.ext⟩
  | .panicData (c := c) _ _ => (pnc (panicState code σ c)).map fun o =>
      ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩
  | .panic => (pnc (panicState code σ (TRun.selfPanicCode call σ))).map fun o =>
      ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩

variable (hf : (self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1)) = true)
include hf
/-- The own callee returns: the success clause from its final state, extensions composed. -/
theorem try_self_ok {o : Out C σ.H (ρ ++ Γ)} {res : TRes (Out C o.st.H Γ₁)}
    (hc : TRun.call sargs (.rets rets.toRet) hs sbody σ = .ok o) (hb : ok o.st = res) :
    TRY = res.map fun o' => ⟨o'.st.drop ((Ext.append Γ ρ).trans h₁), o.ext.trans o'.ext⟩ := by
  simp only [TRun.tryCall, hz, hf, hc, ← hb, if_false, if_true]

/-- The own callee's caught halt: the selected clause, from the caller's state. -/
theorem try_self_caught {e : THalt} (k : SelfCatch e)
    (hc : TRun.call sargs (.rets rets.toRet) hs sbody σ = .error e) :
    TRY = selfCatchResult call h₂ err code h₃ pnc h₄ other σ k := by
  cases k <;> simp only [TRun.tryCall, selfCatchResult, if_false, if_true, *]

/-- Exhaustion or divergence of the own callee (self frame only) halts the caller, kept as it is. -/
theorem try_self_halt {e : THalt} (he : e = .exhausted ∨ e = .diverge)
    (hc : TRun.call sargs (.rets rets.toRet) hs sbody σ = .error e) : TRY = .error e := by
  rcases he with rfl | rfl <;> simp only [TRun.tryCall, hz, hf, hc, if_false, if_true]

omit hz hf
/-- A halting `TRun.seq` prefix (the producer's operand captures) halts before the next step. -/
theorem prefix_halt {Γ₀ : Ctx} (pre : TStep C Γ₀ Γ) (next : TStep C Γ Γ) (τ : State C Γ₀)
    {e : THalt} (hp : pre τ = .error e) : TRun.seq pre next τ = .error e := by
  simp only [TRun.seq, hp]

variable (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) (full : Bool)

/-- The run does not read `full`: forwarding all the gas has no modelled effect here. -/
theorem send_runR : (Stmt.send pv r a full).runR σ = TRun.send pv r a σ := by
  rw [Stmt.runR_eq]; rfl

/-- **Intrinsic `send`, complete.** Receiver, then amount, then the payment (never a halt). -/
theorem send_eq : TRun.send pv r a σ =
    (r.evalT σ >>= fun addr => a.evalT σ >>= fun amt => pure (sendT σ pv addr amt)) := rfl

/-- The result local is exactly `canPay`; only an accepted payment books `pay`'s change. -/
theorem sendT_st (addr amt : PrimTy.uint.Denote) :
    (sendT σ pv addr amt).st =
      (if σ.canPay addr amt then σ.pay addr amt.1 else σ).setLocal pv (σ.canPay addr amt) := by
  unfold sendT; generalize σ.canPay addr amt = b; cases b <;> rfl
end Intrinsic

section Source
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap Solidity.Source.EM

variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx} {α : Type}

/-- A pure Source result, lifted: the state is untouched. -/
theorem lift_pure_run (r : Source.R α) (st : AssumptionV2.State E Γ) :
    (AM.lift (EM.lift r)).run st = AM.inject (r, st) := by cases r <;> rfl

/-- A callee's scope: its locals are dropped, its global state and halt kept. -/
theorem sub_run (locals : Locals E.layout Δ) (action : AM E Δ α) (outer : Locals E.layout Γ)
    (s : St E) : (AM.sub locals action).run (outer, s) =
      match action.run (locals, s) with
      | (.ok value, (next, after)) => (.ok (value, next), (outer, after))
      | (.error why, (_, after)) => (.error why, (outer, after)) := rfl

variable (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat)
  (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)

/-- The entry: selector of the declared function, then the encoded arguments; the
missing-code revert; then the address call from an empty scope with no value. -/
def sourceEnter (decl : Decl) {ps : List STy} (a : Address) (vs : Vals E.layout ps) :
    AM E Γ Outcome := do
  let ps := match decl.fnSig E with | some (ps, _) => ps | none => []
  let input := G.selector (sigOf E.layout decl.name ps) ++ (← AM.lift (encodeVals F n false vs.toR))
  if (← AM.lift (instanceAt G a)).isNone && !G.hasCode (← AM.lift st).events a then AM.halt (.revert [])
  let (out, _) ← AM.sub (L0 E) (ops.address F (path ++ [2]) calls a ⟨0, by decide⟩ input
    (decl.fnMut == some .view || decl.fnMut == some .pure))
  pure out

/-- The callee's outcome: receiver, then arguments, then the entry. -/
def sourceCallee {dn : DeclName} {ps : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
    (args : RConvArgs E Γ ps) : AM E Γ Outcome := do
  let a ← match ← AM.lift (getV (← ops.expression F (path ++ [0]) calls target)) with
    | .contract x => pure x
  let vs ← ops.converted F (path ++ [1]) calls args
  sourceEnter G ops F n path calls decl a vs

/-- The clause an outcome selects, its body and the scope close. -/
def sourceClause {rs : List STy} (ok : Items E R M k (rs.reverseAux Γ) Δ) (cbind : Bool)
    (cat : Items E R M k (catchCtx cbind Γ) Θ) (out : Outcome) (l1 : Locals E.layout Γ) :
    AM E [] (Source.Out E.layout Γ Γ) :=
  match out with
  | .success data => do
    if data.length < 32 * rs.length then AM.halt (.revert [])
    let vs ← AM.lift (EM.lift (decodeVals E.layout data rs 0))
    let o ← ops.items F (path ++ [3]) calls nps ph ok (vs.onto l1)
    AM.lift (do lift (← lift (o.up Γ)).close)
  | .revert data =>
    match cbind, cat with
    | true, cat => do
      let r ← AM.lift (allocRef (Data.bytes (D := E.layout) (l := .memory) data))
      let o ← ops.items F (path ++ [4]) calls nps ph cat (.cons r l1)
      AM.lift (do lift (← lift (o.up Γ)).close)
    | false, cat => do
      let o ← ops.items F (path ++ [4]) calls nps ph cat l1
      AM.lift (EM.lift o.close)

variable {dn : DeclName} {ps rs : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
  (args : RConvArgs E Γ ps) (ok : Items E R M k (rs.reverseAux Γ) Δ) (cbind : Bool)
  (cat : Items E R M k (catchCtx cbind Γ) Θ) (locals : Locals E.layout Γ)

/-- **Source `try`, complete.** A halt of the callee phase (operand, refusal, timeout,
missing code) is the statement's; otherwise the selected clause runs. -/
theorem source_try_run (outer : Locals E.layout []) (s : St E) :
    (StatementStep.tryCall G ops F n nps ph path calls target decl args ok cbind cat locals).run
        (outer, s) =
      match (sourceCallee G ops F n path calls target decl args).run (locals, s) with
      | (.ok out, (l1, s1)) => (sourceClause ops F nps ph path calls ok cbind cat out l1).run (outer, s1)
      | (.error why, (_, s1)) => (.error why, (outer, s1)) := by
  show (AM.sub locals (sourceCallee G ops F n path calls target decl args) >>= fun r =>
    sourceClause ops F nps ph path calls ok cbind cat r.1 r.2).run (outer, s) = _
  rw [AM.run_bind, sub_run]
  rcases (sourceCallee G ops F n path calls target decl args).run (locals, s) with ⟨_ | _, l1, s1⟩ <;> rfl
theorem getV_run {τ : STy} (rv : RVal E.layout τ) (st : AssumptionV2.State E Γ) :
    (AM.lift (getV rv)).run st = AM.inject (rv.get, st) := lift_pure_run rv.get st

/-- **Order.** Receiver first (its halt precedes any argument), arguments, then the entry. -/
theorem sourceCallee_run (st : AssumptionV2.State E Γ) :
    (sourceCallee G ops F n path calls target decl args).run st =
      match (ops.expression F (path ++ [0]) calls target).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok rv, st1) =>
        match rv.get with
        | .error why => (.error (.source why), st1)
        | .ok (.contract a) =>
          match (ops.converted F (path ++ [1]) calls args).run st1 with
          | (.error why, st2) => (.error why, st2)
          | (.ok vs, st2) => (sourceEnter G ops F n path calls decl a vs).run st2 := by
  simp only [sourceCallee, AM.run_bind, getV_run]
  rcases (ops.expression F (path ++ [0]) calls target).run st with ⟨res, st1⟩
  cases res with
  | error why => rfl
  | ok rv =>
    cases hv : rv.get with
    | error why => simp only [AM.inject, hv]
    | ok v =>
      cases v <;> try contradiction
      simp only [AM.inject, hv, pure_bind, AM.run_bind]
      rcases (ops.converted F (path ++ [1]) calls args).run st1 with ⟨_ | _, st2⟩ <;> rfl

/-- The calldata of the entry: the declared function's selector, then the arguments. -/
def sourceInput (decl : Decl) (data : Bytes) : Bytes :=
  G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps, _) => ps | none => [])) ++ data

/-- **The external call's outcome**: the entry's result and global state, the
statement's locals; no instance and no code reverts with no data, uncalled. -/
theorem sourceEnter_run (a : Address) (vs : Vals E.layout ps) (st : AssumptionV2.State E Γ) :
    (sourceEnter G ops F n path calls decl a vs).run st =
      match (encodeVals F n false vs.toR).run st with
      | (.error why, st1) => (.error (.source why), st1)
      | (.ok data, st1) =>
        match (instanceAt G a).run st1 with
        | (.error why, st2) => (.error (.source why), st2)
        | (.ok inst, st2) =>
          if inst.isNone && !G.hasCode st2.2.events a then (.error (.source (.revert [])), st2)
          else match (ops.address F (path ++ [2]) calls a ⟨0, by decide⟩ (sourceInput G decl data)
              (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E, st2.2) with
            | (.ok out, (_, s3)) => (.ok out, (st2.1, s3))
            | (.error why, (_, s3)) => (.error why, (st2.1, s3)) := by
  simp only [sourceEnter, AM.run_bind, AM.lift_run]
  rcases (encodeVals F n false vs.toR).run st with ⟨res, st1⟩
  cases res with
  | error why => rfl
  | ok data =>
    simp only [AM.inject]
    rcases (instanceAt G a).run st1 with ⟨res, l2, s2⟩
    cases res with
    | error why => rfl
    | ok inst =>
      have hst : ExceptT.run (EM.st (E := E) (Γ := Γ)) (l2, s2) = (.ok s2, (l2, s2)) := rfl
      by_cases hc : (inst.isNone && !G.hasCode s2.events a) = true
      · simp only [hst, hc, if_true]; rfl
      · simp only [hst, hc, if_false, Bool.false_eq_true]
        show (AM.sub (L0 E) (ops.address F (path ++ [2]) calls a ⟨0, by decide⟩
          (sourceInput G decl data) (decl.fnMut == some .view || decl.fnMut == some .pure)) >>=
            fun r => pure r.1).run (l2, s2) = _
        rw [AM.run_bind, sub_run]
        rcases (ops.address F (path ++ [2]) calls a ⟨0, by decide⟩ (sourceInput G decl data)
          (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E, s2) with ⟨_ | _, l3, s3⟩ <;> rfl

variable (l1 : Locals E.layout Γ) (st : AssumptionV2.State E [])

/-- Scope close: abrupt outcomes restored, a normal one closed; a failed restore halts. -/
theorem close_up_run {Γ₁ Γ₂ : RCtx} (o : Source.Out E.layout Γ₁ Γ₂) :
    (AM.lift (do lift (← lift (o.up Γ)).close) : AM E [] (Source.Out E.layout Γ Γ)).run st =
      AM.inject (o.up Γ >>= Source.Out.close, st) := by
  cases h : o.up Γ with
  | error why => rfl
  | ok x => exact lift_pure_run x.close st

/-- **Success clause.** Short data reverts; return locals decoded and bound; body; close. -/
theorem sourceClause_success_run (data : Bytes) :
    (sourceClause ops F nps ph path calls ok cbind cat (.success data) l1).run st =
      if data.length < 32 * rs.length then (.error (.source (.revert [])), st) else
      match decodeVals E.layout data rs 0 with
      | .error why => (.error (.source why), st)
      | .ok vs =>
        match (ops.items F (path ++ [3]) calls nps ph ok (vs.onto l1)).run st with
        | (.error why, st1) => (.error why, st1)
        | (.ok o, st1) => AM.inject (o.up Γ >>= Source.Out.close, st1) := by
  by_cases hl : data.length < 32 * rs.length
  · simp only [sourceClause, hl, if_true]; rfl
  · simp only [sourceClause, hl, if_false, AM.run_bind, lift_pure_run, close_up_run]
    cases decodeVals E.layout data rs 0 with
    | error why => rfl
    | ok vs =>
      have hp : ExceptT.run (pure PUnit.unit : AM E [] PUnit) st = (.ok ⟨⟩, st) := rfl
      simp only [AM.inject, hp]
      rcases (ops.items F (path ++ [3]) calls nps ph ok (vs.onto l1)).run st with ⟨_ | _, st1⟩ <;> rfl

/-- **Catch binding the data**: allocated as `bytes memory` and bound; body; close. -/
theorem sourceClause_bound_run (cat : Items E R M k (catchCtx true Γ) Θ) (data : Bytes) :
    (sourceClause ops F nps ph path calls ok true cat (.revert data) l1).run st =
      match (allocRef (Data.bytes (D := E.layout) (l := .memory) data)).run st with
      | (.error why, st1) => (.error (.source why), st1)
      | (.ok r, st1) =>
        match (ops.items F (path ++ [4]) calls nps ph cat (.cons r l1)).run st1 with
        | (.error why, st2) => (.error why, st2)
        | (.ok o, st2) => AM.inject (o.up Γ >>= Source.Out.close, st2) := by
  simp only [sourceClause, AM.run_bind, close_up_run]
  simp only [AM.lift_run]
  rcases (allocRef (Data.bytes (D := E.layout) (l := .memory) data)).run st with ⟨res, st1⟩
  cases res with
  | error why => rfl
  | ok r =>
    simp only [AM.inject]
    rcases (ops.items F (path ++ [4]) calls nps ph cat (.cons r l1)).run st1 with ⟨_ | _, st2⟩ <;> rfl

/-- **Fallback catch clause.** Nothing is bound; the body, then the close. -/
theorem sourceClause_plain_run (cat : Items E R M k (catchCtx false Γ) Θ) (data : Bytes) :
    (sourceClause ops F nps ph path calls ok false cat (.revert data) l1).run st =
      match (ops.items F (path ++ [4]) calls nps ph cat l1).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok o, st1) => AM.inject (o.close, st1) := by
  simp only [sourceClause, AM.run_bind, lift_pure_run]
  rcases (ops.items F (path ++ [4]) calls nps ph cat l1).run st with ⟨_ | _, st1⟩ <;> rfl

variable {Γ : RCtx} (xcalls : ExpressionCalls E) (known : Bool) (a : RExpr E Γ (.address true))
  (v : RExpr E Γ (.int IntTy.u256)) (st : AssumptionV2.State E Γ)

/-- **Source `send`, complete.** `true` exactly on a successful payment, `false` (no
halt) on a reverted one; a halt of the payment is the expression's. -/
theorem source_send_run :
    (ExpressionStep.run G F n known xcalls path (.send a v)).run st =
      match (xcalls.pay path a v).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok (.success _), st1) => (.ok (.val (.bool true)), st1)
      | (.ok (.revert _), st1) => (.ok (.val (.bool false)), st1) := by
  have h : ExpressionStep.run G F n known xcalls path (.send a v) = (do
      match ← xcalls.pay path a v with
      | .success _ => return .val (.bool true)
      | .revert _ => return .val (.bool false)) := by cases known <;> rfl
  rw [h, AM.run_bind]
  rcases (xcalls.pay path a v).run st with ⟨res, st1⟩
  rcases res with why | (_ | _) <;> rfl

/-- **Order of a payment.** Address (its halt precedes the amount), amount, then the
address call with empty calldata from an empty scope. -/
theorem source_pay_run :
    (PaymentStep.run xcalls path a v).run st =
      match (xcalls.arguments (path ++ [0]) (.expr a)).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok ra, st1) =>
        match ra.get with
        | .error why => (.error (.source why), st1)
        | .ok (.address x) =>
          match (xcalls.arguments (path ++ [1]) (.expr v)).run st1 with
          | (.error why, st2) => (.error why, st2)
          | (.ok rw, st2) =>
            match rw.get with
            | .error why => (.error (.source why), st2)
            | .ok (.int i _) =>
              match (xcalls.address (path ++ [2]) x ⟨i.toNat % 2 ^ 256, Nat.mod_lt _ (by decide)⟩
                  [] false).run (L0 E, st2.2) with
              | (.ok out, (_, s3)) => (.ok out, (st2.1, s3))
              | (.error why, (_, s3)) => (.error why, (st2.1, s3)) := by
  simp only [PaymentStep.run, AM.run_bind, getV_run]
  rcases (xcalls.arguments (path ++ [0]) (.expr a)).run st with ⟨res, st1⟩
  cases res with
  | error why => rfl
  | ok ra =>
    cases hv : ra.get with
    | error why => simp only [AM.inject, hv]
    | ok x =>
      cases x <;> try contradiction
      simp only [AM.inject, hv, pure_bind, AM.run_bind, getV_run]
      rcases (xcalls.arguments (path ++ [1]) (.expr v)).run st1 with ⟨res, st2⟩
      cases res with
      | error why => rfl
      | ok rw =>
        cases hw : rw.get with
        | error why => simp only [hw]
        | ok w =>
          cases w <;> try contradiction
          simp only [hw, AM.run_bind]
          rcases st2 with ⟨l2, s2⟩
          simp only [sub_run]
          generalize ExceptT.run (xcalls.address _ _ _ _ _) (L0 E, s2) = r
          rcases r with ⟨_ | _, l3, s3⟩ <;> rfl

end Source
end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement
