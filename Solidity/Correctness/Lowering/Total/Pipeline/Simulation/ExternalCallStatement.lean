import Solidity.Source.AssumptionV2.Recursive
import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites

/-! Exact result equations of one `try` statement and one `send`, on the
intrinsic executor (`TRun.tryCall`, `TRun.send`) and on the recursive Source
family (`StatementStep.tryCall`, the `send` expression, `PaymentStep.run`).
Every equation is of whole results, halts and states included. The callee's
outcome and the clause bodies are named hypotheses or the scrutinee of the
equation; no relation, decoder or agreement between the sides is assumed.
Neither executor models gas: `Stmt.send`'s `full` is not read by the run. -/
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

/-- The run's own test for the frame of the contract's own callee. -/
abbrev selfFrame : Bool := self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1)

/-- The state a `Panic` clause starts in: the code bound, if it is named. -/
abbrev panicState (c : Semantics.Word) : State C (κ ++ Γ) :=
  σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env)

local notation "TRY" => TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ

/-- No code at address `0`: the caller reverts, no clause runs. -/
theorem try_zero (hz : (call.addr.evalT σ).1 = 0) : TRY = .error .revert := by
  simp only [TRun.tryCall, hz, if_true]

/-- An external callee with no entry: the caller reverts. -/
theorem try_world_none (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = false)
    (hx : lookupBy (call.keyT σ) σ.tx.ext = none) : TRY = .error .revert := by
  simp only [selfFrame] at hf
  simp only [TRun.tryCall, hz, hf, hx, if_false, Bool.false_eq_true]

/-- An external success whose data does not decode at the return locals halts
as the decoder does (a revert); no clause runs. -/
theorem try_world_undecoded {vs : List Semantics.Word} {e : THalt}
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = false)
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.ok vs))
    (hd : rets.decodeT (C := C) (H := σ.H) vs = .error e) : TRY = .error e := by
  simp only [selfFrame] at hf
  simp only [TRun.tryCall, hz, hf, hx, hd, if_false, Bool.false_eq_true, error_bind]

/-- An external success: the return locals bound in order, the success
clause's exact result, its scope closed. -/
theorem try_world_ok {vs rest : List Semantics.Word} {r : TEnv C σ.H ρ}
    {res : TRes (Out C σ.H Γ₁)}
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = false)
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.ok vs))
    (hd : rets.decodeT (C := C) (H := σ.H) vs = .ok (r, rest))
    (hb : ok (σ.withEnv (TEnv.append ρ r σ.env)) = res) :
    TRY = res.map fun o => ⟨o.st.drop ((Ext.append Γ ρ).trans h₁), o.ext⟩ := by
  simp only [selfFrame] at hf
  simp only [TRun.tryCall, hz, hf, hx, hd, ← hb, if_false, Bool.false_eq_true, ok_bind]; rfl

/-- An external `Error(string)`: the `Error` clause from the caller's state. -/
theorem try_world_error {m : List UInt8} {res : TRes (Out C σ.H Γ₂)}
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = false)
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.error m)) (hb : err σ = res) :
    TRY = res.map fun o => ⟨o.st.drop h₂, o.ext⟩ := by
  simp only [selfFrame] at hf
  simp only [TRun.tryCall, hz, hf, hx, ← hb, if_false, Bool.false_eq_true]

/-- An external `Panic(uint256)`: the `Panic` clause with the entry's code. -/
theorem try_world_panic {c : Semantics.Word} {res : TRes (Out C σ.H Γ₃)}
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = false)
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.panic c))
    (hb : pnc (panicState code σ c) = res) :
    TRY = res.map fun o => ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩ := by
  simp only [selfFrame] at hf
  simp only [TRun.tryCall, hz, hf, hx, ← hb, if_false, Bool.false_eq_true]; rfl

/-- Any other external failure: the fallback clause from the caller's state. -/
theorem try_world_other {d : List UInt8} {res : TRes (Out C σ.H Γ₄)}
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = false)
    (hx : lookupBy (call.keyT σ) σ.tx.ext = some (.other d)) (hb : other σ = res) :
    TRY = res.map fun o => ⟨o.st.drop h₄, o.ext⟩ := by
  simp only [selfFrame] at hf
  simp only [TRun.tryCall, hz, hf, hx, ← hb, if_false, Bool.false_eq_true]

/-- The contract's own callee returns: the success clause from the callee's
final state, the heap extensions composed. -/
theorem try_self_ok {o : Out C σ.H (ρ ++ Γ)} {res : TRes (Out C o.st.H Γ₁)}
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = true)
    (hc : TRun.call sargs (.rets rets.toRet) hs sbody σ = .ok o) (hb : ok o.st = res) :
    TRY = res.map fun o' => ⟨o'.st.drop ((Ext.append Γ ρ).trans h₁), o.ext.trans o'.ext⟩ := by
  simp only [selfFrame] at hf
  simp only [TRun.tryCall, hz, hf, hc, ← hb, if_false, if_true]

/-- Which clause a failed self frame selects, and the state it starts in. -/
inductive SelfCatch : THalt → Type where
  | bare : SelfCatch .revert
  | error {d m} (h : Semantics.decodeError d = some m) : SelfCatch (.revertWith d)
  | panicData {d c} (h : Semantics.decodeError d = none) (hp : Semantics.decodePanic d = some c) :
      SelfCatch (.revertWith d)
  | otherData {d} (h : Semantics.decodeError d = none) (hp : Semantics.decodePanic d = none) :
      SelfCatch (.revertWith d)
  | panic : SelfCatch .panic

/-- The exact result of the clause a failed self frame selects. -/
def selfCatchResult {e : THalt} : SelfCatch e → TRes (Out C σ.H Γ)
  | .bare | .otherData _ _ => (other σ).map fun o => ⟨o.st.drop h₄, o.ext⟩
  | .error _ => (err σ).map fun o => ⟨o.st.drop h₂, o.ext⟩
  | .panicData (c := c) _ _ => (pnc (panicState code σ c)).map fun o =>
      ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩
  | .panic => (pnc (panicState code σ (TRun.selfPanicCode call σ))).map fun o =>
      ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩

/-- The contract's own callee fails with a caught halt: the selected clause,
from the caller's state (the frame's effects are not kept). -/
theorem try_self_caught {e : THalt} (k : SelfCatch e)
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = true)
    (hc : TRun.call sargs (.rets rets.toRet) hs sbody σ = .error e) :
    TRY = selfCatchResult call h₂ err code h₃ pnc h₄ other σ k := by
  simp only [selfFrame] at hf
  cases k <;> simp only [TRun.tryCall, selfCatchResult, if_false, if_true, *]

/-- Exhaustion or divergence of the contract's own callee halts the caller
alike, each kept as it is: no clause catches either. -/
theorem try_self_halt {e : THalt} (he : e = .exhausted ∨ e = .diverge)
    (hz : (call.addr.evalT σ).1 ≠ 0) (hf : selfFrame call self σ = true)
    (hc : TRun.call sargs (.rets rets.toRet) hs sbody σ = .error e) : TRY = .error e := by
  simp only [selfFrame] at hf
  rcases he with rfl | rfl <;> simp only [TRun.tryCall, hz, hf, hc, if_false, if_true]

/-- A failing operand prefix halts before the call is made. -/
theorem prefix_halt {Γ₀ : Ctx} (pre : TStep C Γ₀ Γ) (next : TStep C Γ Γ) (τ : State C Γ₀)
    {e : THalt} (hp : pre τ = .error e) : TRun.seq pre next τ = .error e := by
  simp only [TRun.seq, hp]

variable (pv : Idx Γ (.val .bool)) (r a : Val C Γ .uint) (full : Bool)

/-- The run of `send` does not read `full`: forwarding all the gas has no
modelled effect on this side. -/
theorem send_runR : (Stmt.send pv r a full).runR σ = TRun.send pv r a σ := by
  rw [Stmt.runR_eq]; rfl

/-- Receiver first, then the amount; then the payment, which never halts. -/
theorem send_ok {addr amt : PrimTy.uint.Denote} (hr : r.evalT σ = .ok addr)
    (ha : a.evalT σ = .ok amt) : TRun.send pv r a σ = .ok (sendT σ pv addr amt) := by
  simp only [TRun.send, hr, ha, ok_bind]; rfl

/-- A failing receiver halts `send` before the amount is read. -/
theorem send_receiver_halt {e : THalt} (hr : r.evalT σ = .error e) :
    TRun.send pv r a σ = .error e := by
  simp only [TRun.send, hr, error_bind]

theorem send_amount_halt {addr : PrimTy.uint.Denote} {e : THalt} (hr : r.evalT σ = .ok addr)
    (ha : a.evalT σ = .error e) : TRun.send pv r a σ = .error e := by
  simp only [TRun.send, hr, ha, ok_bind, error_bind]

/-- The payment: the result local is exactly `canPay`; an accepted payment
books `pay`'s ledger change, a refused one books nothing. -/
theorem sendT_st (addr amt : PrimTy.uint.Denote) :
    (sendT σ pv addr amt).st =
      (if σ.canPay addr amt then σ.pay addr amt.1 else σ).setLocal pv (σ.canPay addr amt) := by
  unfold sendT
  generalize σ.canPay addr amt = b
  cases b <;> rfl

end Intrinsic

section Source

open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap Solidity.Source.EM

variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx} {α : Type}

/-- A pure Source result, lifted: the state is untouched. -/
theorem lift_pure_run (r : Source.R α) (st : AssumptionV2.State E Γ) :
    (AM.lift (EM.lift r)).run st = AM.inject (r, st) := by
  cases r <;> rfl

/-- A callee's scope: its locals are dropped, its global state and halt kept. -/
def subResult (outer : Locals E.layout Γ) : Result E Δ α → Result E Γ (α × Locals E.layout Δ)
  | (.ok value, (next, after)) => (.ok (value, next), (outer, after))
  | (.error why, (_, after)) => (.error why, (outer, after))

theorem sub_run (locals : Locals E.layout Δ) (action : AM E Δ α) (outer : Locals E.layout Γ)
    (s : St E) : (AM.sub locals action).run (outer, s) = subResult outer (action.run (locals, s)) :=
  rfl

variable (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat)
  (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)

/-- The call as entered, receiver and arguments evaluated: the selector of the
declared function before the encoded arguments, the missing-code revert, then
the address call from an empty scope with no value. -/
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

/-- The Source `try` is its callee phase in the statement's scope, then the clause. -/
theorem source_try_eq :
    StatementStep.tryCall G ops F n nps ph path calls target decl args ok cbind cat locals =
      (AM.sub locals (sourceCallee G ops F n path calls target decl args) >>= fun r =>
        sourceClause ops F nps ph path calls ok cbind cat r.1 r.2) := rfl

/-- **Source `try`, complete.** A halt of the callee phase (a failing operand,
a refusal, a timeout, the missing-code revert) is the statement's, with the
state reached; otherwise the selected clause runs from the returned locals. -/
theorem source_try_run (outer : Locals E.layout []) (s : St E) :
    (StatementStep.tryCall G ops F n nps ph path calls target decl args ok cbind cat locals).run
        (outer, s) =
      match (sourceCallee G ops F n path calls target decl args).run (locals, s) with
      | (.ok out, (l1, s1)) => (sourceClause ops F nps ph path calls ok cbind cat out l1).run (outer, s1)
      | (.error why, (_, s1)) => (.error why, (outer, s1)) := by
  rw [source_try_eq, AM.run_bind, sub_run]
  rcases (sourceCallee G ops F n path calls target decl args).run (locals, s) with ⟨res, l1, s1⟩
  cases res <;> rfl

theorem getV_run {τ : STy} (rv : RVal E.layout τ) (st : AssumptionV2.State E Γ) :
    (AM.lift (getV rv)).run st = AM.inject (rv.get, st) := lift_pure_run rv.get st

/-- **Evaluation order of the callee phase.** The receiver first; a failing
receiver halts before any argument is read; then the arguments, then the entry. -/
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
      rcases (ops.converted F (path ++ [1]) calls args).run st1 with ⟨res, st2⟩
      cases res <;> rfl

/-- The calldata of the entry: the declared function's selector, then the arguments. -/
def sourceInput (decl : Decl) (data : Bytes) : Bytes :=
  G.selector (sigOf E.layout decl.name (match decl.fnSig E with | some (ps, _) => ps | none => [])) ++ data

/-- **The external call's outcome.** The address call's result and global
state are the entry's; its locals are the statement's. A missing instance at
an address without code reverts with no data before any call. -/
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
          (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E, s2) with ⟨res, l3, s3⟩
        cases res <;> rfl

variable (l1 : Locals E.layout Γ) (st : AssumptionV2.State E [])

/-- A clause's scope close: the abrupt outcomes restored to the statement's
locals, a normal one closed to them; a failing restore is a Source halt. -/
theorem close_up_run {Γ₁ Γ₂ : RCtx} (o : Source.Out E.layout Γ₁ Γ₂) :
    (AM.lift (do lift (← lift (o.up Γ)).close) : AM E [] (Source.Out E.layout Γ Γ)).run st =
      AM.inject (o.up Γ >>= Source.Out.close, st) := by
  cases h : o.up Γ with
  | error why => rfl
  | ok x => exact lift_pure_run x.close st

/-- **Success clause.** Short data reverts with none; the return locals are
decoded in order and bound above the statement's; then the body and the close. -/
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
      rcases (ops.items F (path ++ [3]) calls nps ph ok (vs.onto l1)).run st with ⟨res, st1⟩
      cases res <;> rfl

/-- **Catch clause binding the data.** The raw revert data is allocated as
`bytes memory` and bound; then the body and the close. -/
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
    rcases (ops.items F (path ++ [4]) calls nps ph cat (.cons r l1)).run st1 with ⟨res, st2⟩
    cases res <;> rfl

/-- **Fallback catch clause.** Nothing is bound; the body, then the close. -/
theorem sourceClause_plain_run (cat : Items E R M k (catchCtx false Γ) Θ) (data : Bytes) :
    (sourceClause ops F nps ph path calls ok false cat (.revert data) l1).run st =
      match (ops.items F (path ++ [4]) calls nps ph cat l1).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok o, st1) => AM.inject (o.close, st1) := by
  simp only [sourceClause, AM.run_bind, lift_pure_run]
  rcases (ops.items F (path ++ [4]) calls nps ph cat l1).run st with ⟨res, st1⟩
  cases res <;> rfl

variable {Γ : RCtx} (xcalls : ExpressionCalls E) (known : Bool) (a : RExpr E Γ (.address true))
  (v : RExpr E Γ (.int IntTy.u256)) (st : AssumptionV2.State E Γ)

/-- **Source `send`, complete.** The result is `true` exactly on a successful
payment; a reverted payment is `false` with the payment's state, and never a
halt; a halt of the payment (operand, refusal, timeout) is the expression's. -/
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

/-- **Evaluation order of a payment.** The address, then the amount, then the
address call with empty calldata from an empty scope; a failing address
operand halts before the amount is read. -/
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
          rcases r with ⟨res, l3, s3⟩
          cases res <;> rfl

end Source

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement
