import Solidity.Correctness.Lowering.Checker.Contract
import Solidity.Lowering.V07.Scalar
import Solidity.Semantics.RunFuel
import Solidity.Backend.AbiWorld.PublicCompilerTotal

/-!
# Lowering-by-simulation vocabulary

The diagram vocabulary `loweringBySimulation` (`Goals/LoweringSim.lean`) is
stated over; no goal here.
-/

namespace Solidity.Goals.Shrink

namespace Lowering

open Solidity.Correctness.Lowering.Checker (Snapshot Input Output ElaborationReceipt)
open Solidity.Lowering.V07 (ContextMap IntValueRel integerPrim)

variable [FreshNames]

/-- The production lowering exactly as callers sequence it: a function body
(`calleeBody`, Arms.lean:828-829) lowers its loops, then its returns, into the
return slots; a standalone loop (Arms.lean:1522, 1926) lowers loops without. -/
def lowerAt : Option (List String) → List RawStmt → ElabM (List RawStmt)
  | none, raw => lowerLoops none raw
  | some rs, raw => do
    let lowered ← lowerLoops (some rs) raw
    ElabM.lift (lowerReturns rs lowered)

def returnSlots (d : FunDecl) (ρ : List (String × String)) : List String :=
  d.rets.map fun (n, _) => (Semantics.lookupBy n ρ).getD n

/-- What `calleeBody` does after lowering (Arms.lean:830-841). -/
def callerTail (C : Contract) (d : FunDecl) (ρ : List (String × String)) (ctor selfFrame : Bool)
    (Γf : ECtx) (body : List RawStmt) : ElabM (List RawStmt) := do
  let frame := if C.evalOrder.modifierFrames then some (d, ρ) else none
  let body ← wrapMods C body frame (d.mods.map fun m => { m with args := m.args.map (·.rename ρ) })
  let body := (if ctor then C.inits.map fun (x, e) => RawStmt.assign (.name x) e else []) ++ body
  let selfValue := (← read).selfValue
  let body := if selfFrame then body.map (RawStmt.selfFrame selfValue) else body
  ElabM.lift (freshenBlocks (C.vars.map (·.1)) (Γf.map (·.1)) body)

/-- **The callers are bound**: the actual function-body producer is renaming,
then `lowerAt`, then the rest of `calleeBody`. -/
def CallerBound : Prop :=
  ∀ (C : Contract) (d : FunDecl) (ρ : List (String × String)) (ctor selfFrame : Bool) (Γf : ECtx),
    calleeBody C d ρ ctor selfFrame Γf = (do
      let body ← renameStmts ρ d.body
      let body ← lowerAt (some (returnSlots d ρ)) body
      callerTail C d ρ ctor selfFrame Γf body)

/-- Where production lowering runs: a standalone loop (Arms.lean:1522, 1926:
`elabStmtsP (← lowerLoops none [s])`) or an inlined callee's body
(`inlinedBody`, Arms.lean:846-865: `calleeBody`, locals reset to `Γf`, body
elaborated under the callee scope); the shared-memo branch of `inlinedBody`
reuses an earlier body and runs no lowering (the earlier run's association). -/
inductive Site where
  | loop
  | callee (d : FunDecl) (ρ : List (String × String)) (ctor selfFrame : Bool) (Γf : ECtx)
      (funs : List (Name × FunDecl)) (k₀ : Nat)
  /-- A recursive callee's frame body (Arms.lean:1063-1075): `calleeBody`, then
  `(elabStmtsP body).runFrom sc'` from `(Γf, k₁)` with an empty memo, `sc'` the
  callee scope over the scope `outer` read then, with the frame `rf` pushed. -/
  | recursive (d : FunDecl) (ρ : List (String × String)) (ctor selfFrame : Bool) (Γf : ECtx)
      (funs : List (Name × FunDecl)) (k₀ : Nat) (outer : ElabScope) (rf : RecFrame)

structure Body where
  E : Source.Env
  returns : List Source.STy
  modifier : Bool
  control : Source.SCtx
  ctx : Source.RCtx
  input : Input E returns modifier control ctx
  site : Site

structure Emitted where
  C : Contract
  Γ : Ctx
  output : Output C Γ

/-- The actual producer at the site ran on the input, from its scope and full
state, to the output's raw statements and state. -/
def Lowered (b : Body) (u : Emitted) : Prop :=
  match b.site with
  | .loop =>
    b.input.returnSlots = none ∧
    (((lowerAt none b.input.raw).run b.input.scope).run b.input.before.locals).run
      b.input.before.memo = .ok ((u.output.raw, u.output.afterLower.locals), u.output.afterLower.memo)
  | .callee d ρ ctor selfFrame Γf _ _ | .recursive d ρ ctor selfFrame Γf _ _ _ _ =>
    b.input.raw = d.body ∧ b.input.returnSlots = some (returnSlots d ρ) ∧
    (((calleeBody u.C d ρ ctor selfFrame Γf).run b.input.scope).run b.input.before.locals).run
      b.input.before.memo = .ok ((u.output.raw, u.output.afterLower.locals), u.output.afterLower.memo)

/-- The scope `inlinedBody` elaborates a callee's body under (Arms.lean:858-860). -/
def calleeScope (sc : ElabScope) (funs : List (Name × FunDecl)) (selfFrame : Bool) (k₀ k₁ : Nat) :
    ElabScope :=
  { sc with funs := funs, top := false, selfFrame := selfFrame, unchecked := false,
            inlined := (k₀, k₁) :: sc.inlined }

/-- The elaboration of a loop starts from the memo and locals after lowering, in the input's scope.
That of a callee starts from that memo, its locals `Γf` and the fresh counter after lowering, in
the `calleeScope` of the input's scope; that of a recursive one from an empty memo, `Γf` and that
counter, in the `calleeScope` of `outer` with `rf` pushed. -/
def Threaded (b : Body) (u : Emitted) : Prop :=
  match b.site with
  | .loop => u.output.beforeElab.memo = u.output.afterLower.memo ∧
    u.output.elabScope = b.input.scope ∧ u.output.beforeElab.locals = u.output.afterLower.locals
  | .recursive _ _ _ selfFrame Γf funs k₀ outer rf =>
    u.output.beforeElab.memo = {} ∧
    u.output.beforeElab.locals = (Γf, u.output.afterLower.locals.2) ∧
    u.output.elabScope = { calleeScope outer funs selfFrame k₀ u.output.afterLower.locals.2 with
      recs := rf :: outer.recs }
  | .callee _ _ _ selfFrame Γf funs k₀ =>
    u.output.beforeElab.memo = u.output.afterLower.memo ∧
    u.output.beforeElab.locals = (Γf, u.output.afterLower.locals.2) ∧
    u.output.elabScope = calleeScope b.input.scope funs selfFrame k₀ u.output.afterLower.locals.2

/-- **Production association**: producer and elaboration, the state threaded between them. -/
def Production (b : Body) (u : Emitted) : Prop :=
  Lowered b u ∧ ElaborationReceipt u.output ∧ Threaded b u

/-- Freshness: a conclusion of `Diagram.Simulates`, not a premise of it. -/
def LowerFresh (b : Body) (u : Emitted) : Prop :=
  b.input.before.locals.2 ≤ u.output.afterLower.locals.2 ∧
  (b.site = .loop → u.output.afterLower.locals.1 = b.input.before.locals.1 ∧
    u.output.afterLower.memo = b.input.before.memo)

/-- t0's accepted fragment (`Goals/Total.lean`), read on the emitted program. -/
def Accepted (u : Emitted) : Prop :=
  Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk [] u.output.program.2

def sourceRun (b : Body) (G : Source.Glob b.E) (F : Source.Fr) (n nps : Nat)
    (ph : Option (Source.Ph b.E)) (s : Source.EMState b.E b.ctx) :=
  (Source.execS G F n nps ph b.input.resolved s.1).run (.nil, s.2)

/-- Halts correspond: a revert keeps its data; a panic's data is the target's
`panic` (lossy: the intrinsic halt records no code; the session-level `Cert`
compares the exact data). A stuck or timed-out source matches nothing, nor does
a target `exhausted` (`storage.full`, `assumeFalse`, payments: Run.lean,
RunAccel.lean, PaymentWorld.lean): the backward clause obliges the prover to
show associated fragment programs never reach one; it is not assumed. -/
def HaltMatch : Source.Halt → THalt → Prop
  | .revert d, h => h = THalt.ofData d ∨ (h = .panic ∧ ∃ c, d = Source.panicData c)
  | .stuck _, _ => False
  | .timeout, _ => False

/-- **The one simulation**: fuel transport, association and invariant. -/
structure Diagram where
  fuel : Nat → Nat
  Assoc : (b : Body) → (u : Emitted) → ContextMap b.ctx u.Γ → Prop
  valRel : {D : Source.Layout} → {C : Contract} → {H : HTy} →
    (τ : Source.STy) → (u : LTy) → Source.Val D τ → u.TDenote C H → Prop
  globRel : {E : Source.Env} → {C : Contract} → {Γ : Ctx} → Source.St E → State C Γ → Prop

/-- Final matching of a source result and a target result. A `break`/`continue`
escaping the body, a stuck run or a timeout match nothing. -/
def Diagram.Final (D : Diagram) {E : Source.Env} {srcΓ : Source.RCtx} {C : Contract} {Γ Γ' : Ctx}
    {H : HTy} (m : ContextMap srcΓ Γ) (emb : Thin Γ Γ')
    (src : Except Source.Halt (Source.Out E.layout srcΓ srcΓ) ×
      (Source.Locals E.layout [] × Source.St E))
    (tgt : TRes (Out C H Γ')) : Prop :=
  match src.1, tgt with
  | .ok (.normal ls), .ok o =>
    (m.wk emb).Related (fun τ u => D.valRel τ u) ls o.st.env ∧ D.globRel src.2.2 o.st
  | .ok (.ret ls), .ok o =>
    (m.wk emb).Related (fun τ u => D.valRel τ u) ls o.st.env ∧ D.globRel src.2.2 o.st
  | .error h, .error t => HaltMatch h t
  | _, _ => False

/-- **The diagram's obligations**: value reflection, monotone fuel and, for every accepted
production run it associates with a resolved source (none if `Assoc` is empty; coverage is
`Diagram.Total`), freshness, a matching target state for every source state, and run clauses
from related initial states only: a Source result other than a timeout is matched at the
transported fuel and stays the same at larger horizons, and a target run that does not end in
`.diverge` is matched by the Source run at some horizon. -/
def Diagram.Simulates (D : Diagram) : Prop :=
  (∀ {Dl : Source.Layout} {C : Contract} {H : HTy} (v : Source.Val Dl .bool) (b : Bool),
    D.valRel (C := C) (H := H) .bool (.val .bool) v b → v = .bool b) ∧
  (∀ {Dl : Source.Layout} {C : Contract} {H : HTy} (t : Source.IntTy) (v : Source.Val Dl (.int t))
    (x : (integerPrim t).Denote), D.valRel (C := C) (H := H) (.int t) (.val (integerPrim t)) v x →
      IntValueRel t v x) ∧
  (∀ n n', n ≤ n' → D.fuel n ≤ D.fuel n') ∧
  ∀ (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ),
    Production b u → Accepted u → D.Assoc b u m →
    LowerFresh b u ∧
    (∀ src : Source.EMState b.E b.ctx, ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env ∧ D.globRel src.2 tgt) ∧
    ∃ emb : Thin u.Γ u.output.program.1,
    ∀ (G : Source.Glob b.E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph b.E))
      (src : Source.EMState b.E b.ctx) (tgt : State u.C u.Γ),
      m.Related (fun τ v => D.valRel τ v) src.1 tgt.env → D.globRel src.2 tgt →
      (∀ n, (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        D.Final m emb (sourceRun b G F n nps ph src) (u.output.program.2.runF (D.fuel n) tgt)) ∧
      (∀ n n', n ≤ n' → (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        sourceRun b G F n' nps ph src = sourceRun b G F n nps ph src) ∧
      (∀ n, u.output.program.2.runF n tgt ≠ .error .diverge →
        ∃ j, D.Final m emb (sourceRun b G F j nps ph src) (u.output.program.2.runF n tgt))

/-- The same production input. The rest of `Body` may differ: the Source environment, contexts,
return types, modifier flag and the resolution. -/
def Body.SameInput (b' b : Body) : Prop :=
  b'.site = b.site ∧ b'.input.raw = b.input.raw ∧ b'.input.returnSlots = b.input.returnSlots ∧
    b'.input.scope = b.input.scope ∧ b'.input.before = b.input.before

/-- **Coverage of t0's fragment**. The resolved source is existential
(`Goals/LoweringSim.lean`, "Limitations"). -/
def Diagram.Total (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted), Production b u → Accepted u →
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, D.Assoc b' u m

/-- The production fresh-name policy: the default instance (AST.lean,
`.ofPrefixes "se" "sp" "ie" "mv"`), which every file without its own uses. -/
def productionNames : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

end Lowering

end Solidity.Goals.Shrink
