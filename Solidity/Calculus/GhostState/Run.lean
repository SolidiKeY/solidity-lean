import Solidity.Calculus.GhostState.Syntax

/-!
# The run of an annotated program

The typed run (`Semantics/Run.lean`) with the ghost state threaded through
it: each combinator of `TRun` that runs a body, on bodies that take and
return a ghost state beside the runtime one.  A ghost statement updates the
ghost state from the runtime state it stands in and leaves that alone.

A halt carries no ghost state, so whatever undoes the runtime state undoes
the ghost state with it: the `catch` clause of a self-call that reverted
starts from the ghost state the `try` started in.
-/

namespace Solidity.GhostState

open Solidity.Semantics (lookupBy)

variable {C : Contract} {F : GCtx}

/-- A step of runtime and ghost state together. -/
abbrev GStep (C : Contract) (F : GCtx) (Γ : Ctx) (Δ : GCtx) (Γ' : Ctx) (Δ' : GCtx) : Type :=
  (σ : State C Γ) → GSt F Δ → TRes (Out C σ.H Γ' × GSt F Δ')

namespace GRun

variable {Γ : Ctx} {Δ : GCtx}

/-- A scope's runtime and ghost locals popped, from a step over the heap
extension `e`. -/
def leave {Γ₁ : Ctx} {Δ₁ : GCtx} {H H' : HTy} (h : Ext Γ Γ₁) (k : GExt Δ Δ₁) (e : H <+: H')
    (o : Out C H' Γ₁ × GSt F Δ₁) : Out C H Γ × GSt F Δ :=
  (⟨o.1.st.drop h, e.trans o.1.ext⟩, o.2.drop k)

/-- A step with no ghost code. -/
def code {Γ' : Ctx} (s : TStep C Γ Γ') : GStep C F Γ Δ Γ' Δ := fun σ g => (s σ).map (·, g)

def nil : GStep C F Γ Δ Γ Δ := fun σ g => .ok (⟨σ, List.prefix_refl _⟩, g)

def seq {Γ₁ Γ₂ : Ctx} {Δ₁ Δ₂ : GCtx} (s : GStep C F Γ Δ Γ₁ Δ₁) (P : GStep C F Γ₁ Δ₁ Γ₂ Δ₂) :
    GStep C F Γ Δ Γ₂ Δ₂ := fun σ g => do
  let (o, g₁) ← s σ g
  let (o', g₂) ← P o.st g₁
  pure (⟨o'.st, o.ext.trans o'.ext⟩, g₂)

/-- A ghost statement: the runtime state is the one it stands in. -/
def ghost {Δ₁ : GCtx} (s : GhostStmt (Read C Γ) F Δ Δ₁) : GStep C F Γ Δ Γ Δ₁ := fun σ g =>
  .ok (⟨σ, List.prefix_refl _⟩, s.run (Read.eval σ) g)

def ite {Γ₁ Γ₂ : Ctx} {Δ₁ Δ₂ : GCtx} (c : Val C Γ .bool) (h₁ : Ext Γ Γ₁) (k₁ : GExt Δ Δ₁)
    (thn : GStep C F Γ Δ Γ₁ Δ₁) (h₂ : Ext Γ Γ₂) (k₂ : GExt Δ Δ₂) (els : GStep C F Γ Δ Γ₂ Δ₂) :
    GStep C F Γ Δ Γ Δ := fun σ g => do
  let v ← c.evalT σ
  if boolT v then (thn σ g).map (leave h₁ k₁ (List.prefix_refl _))
  else (els σ g).map (leave h₂ k₂ (List.prefix_refl _))

def loop {Γ₁ : Ctx} {Δ₁ : GCtx} (c : Val C Γ .bool) (h : Ext Γ Γ₁) (k : GExt Δ Δ₁)
    (body : GStep C F Γ Δ Γ₁ Δ₁) : GStep C F Γ Δ Γ Δ := fun σ g =>
  TLoop.run
    (fun o : Out C σ.H Γ × GSt F Δ => (body o.1.st o.2).map (leave h k o.1.ext))
    (fun o => c.evalT o.1.st) (⟨σ, List.prefix_refl _⟩, g)

def block {Γ₁ : Ctx} {Δ₁ : GCtx} (h : Ext Γ Γ₁) (k : GExt Δ Δ₁) (body : GStep C F Γ Δ Γ₁ Δ₁) :
    GStep C F Γ Δ Γ Δ := fun σ g => (body σ g).map (leave h k (List.prefix_refl _))

/-- A call: the callee takes the ghost fields and hands them back; the
caller's ghost locals wait for it. -/
def call {Γ' ps rs Γf : Ctx} {Δf : GCtx} (args : Args C Γ ps) (ret : CallRet Γ rs Γ')
    (hb : Ext (rs ++ ps) Γf) (body : GStep C F (rs ++ ps) [] Γf Δf) : GStep C F Γ Δ Γ' Δ :=
  fun σ g => do
    let a ← args.evalT σ
    let o₁ := ret.enterT (σ.withEnv a)
    let (o, g₁) ← body o₁.st ⟨g.fields, ()⟩
    let e : σ.H <+: o.st.H := o₁.ext.trans o.ext
    pure (⟨o.st.withEnv
      (ret.leaveT (TEnv.wk e Γ σ.env) (TEnv.take rs (TEnv.drop hb o.st.env))), e⟩,
      ⟨g₁.fields, g.locals⟩)

def callReceiver {ps Γf : Ctx} {Δf : GCtx} {E : Ty} (args : Args C Γ ps) (r : Var)
    (h : Ext ([.alias (.array E)] ++ ps) Γf)
    (body : GStep C F ([.alias (.array E)] ++ ps) [] Γf Δf) (op : ReceiverOp C Γ E) :
    GStep C F Γ Δ Γ Δ := fun σ g => do
  let (o, g₁) ← call args (.storage (.array E) r) h body σ g
  let o' ← TRun.receiverOp (op.wk (.drop .refl)) (.alias .here) o.st
  pure (⟨o'.st.drop (.push .refl), o.ext.trans o'.ext⟩, g₁)

def callReceiverPush {ps Γf Γv : Ctx} {Δf Δv : GCtx} {E : Ty} (args : Args C Γ ps) (r : Var)
    (hb : Ext ([.alias (.array E)] ++ ps) Γf)
    (body : GStep C F ([.alias (.array E)] ++ ps) [] Γf Δf)
    (he : Ext Γ Γv) (k : GExt Δ Δv) (code : GStep C F Γ Δ Γv Δv) (value : Src C Γv E) :
    GStep C F Γ Δ Γ Δ := fun σ g => do
  let (a, g₁) ← call args (.storage (.array E) r) hb body σ g
  let ref ← SPath.resolveT a.st (.alias .here)
  let (b, g₂) ← code (a.st.drop (.push .refl)) g₁
  let v ← value.valueT b.st
  if b.st.storage.full ref then .error .exhausted else
  let st ← TRes.ofOpt (b.st.storage.push ref fun _ => some v.strip)
  pure (⟨(b.st.withStorage st).drop he, a.ext.trans b.ext⟩, g₂.drop k)

def tryCall {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} {Δ₁ Δ₂ Δ₃ Δ₄ Δf : GCtx} (call : ExtCall C Γ)
    (rets : Binders ρ)
    (h₁ : Ext (ρ ++ Γ) Γ₁) (k₁ : GExt Δ Δ₁) (ok : GStep C F (ρ ++ Γ) Δ Γ₁ Δ₁)
    (h₂ : Ext Γ Γ₂) (k₂ : GExt Δ Δ₂) (err : GStep C F Γ Δ Γ₂ Δ₂) (code : CodeBinder κ)
    (h₃ : Ext (κ ++ Γ) Γ₃) (k₃ : GExt Δ Δ₃) (pnc : GStep C F (κ ++ Γ) Δ Γ₃ Δ₃)
    (h₄ : Ext Γ Γ₄) (k₄ : GExt Δ Δ₄) (other : GStep C F Γ Δ Γ₄ Δ₄) (sargs : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) (sbody : GStep C F (ρ ++ ps) [] Γf Δf) (self : Bool) :
    GStep C F Γ Δ Γ Δ := fun σ g =>
  let onErr := (err σ g).map (leave h₂ k₂ (List.prefix_refl _))
  let onOther := (other σ g).map (leave h₄ k₄ (List.prefix_refl _))
  let onPanic := fun c : Semantics.Word =>
    (pnc (σ.withEnv (TEnv.append κ (code.decodeT (H := σ.H) c) σ.env)) g).map
      (leave ((Ext.append Γ κ).trans h₃) k₃ (List.prefix_refl _))
  if (call.addr.evalT σ).1 = 0 then .error .revert else
  if self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1) then
    match GRun.call sargs (.rets rets.toRet) hs sbody σ g with
    | .ok (o, g₁) => (ok o.st g₁).map (leave ((Ext.append Γ ρ).trans h₁) k₁ o.ext)
    | .error .revert => onOther
    | .error (.revertWith d) =>
      match Semantics.decodeError d with
      | some _ => onErr
      | none =>
        match Semantics.decodePanic d with
        | some c => onPanic c
        | none => onOther
    | .error .panic => onPanic (TRun.selfPanicCode call σ)
    | .error e => .error e
  else
  match lookupBy (call.keyT σ) σ.tx.ext with
  | none => .error .revert
  | some (.ok vs) => do
    let (r, _) ← rets.decodeT (H := σ.H) vs
    (ok (σ.withEnv (TEnv.append ρ r σ.env)) g).map
      (leave ((Ext.append Γ ρ).trans h₁) k₁ (List.prefix_refl _))
  | some (.error _) => onErr
  | some (.panic c) => onPanic c
  | some (.other _) => onOther

def catchData {ρ ps Γf Γ₁ : Ctx} {Δ₁ : GCtx} (c : ExtCall C Γ) (rets : Binders ρ)
    (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool)
    (kind : CatchKind) (h : Ext (.mem bytesR :: Γ) Γ₁) (k : GExt Δ Δ₁)
    (body : GStep C F (.mem bytesR :: Γ) Δ Γ₁ Δ₁) : GStep C F Γ Δ Γ Δ := fun σ g => do
  let d ← TRun.catchBytes c rets sargs hs sbody self σ
  match kind.decode d with
  | none => .error .revert
  | some bs =>
    let b ← TRun.litBytesT bs TRun.nil σ
    (body b.st g).map (leave ((Ext.push .refl).trans h) k b.ext)

end GRun

mutual

/-- The run of an annotated statement. -/
def GStmt.run : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → GStmt C F Γ Δ Γ' → GStep C F Γ Δ Γ' Δ
  | _, _, _, .code s => GRun.code s.runR
  | _, _, _, .ite c thn els =>
    GRun.ite c thn.erase.ext thn.gext thn.run els.erase.ext els.gext els.run
  | _, _, _, .loop _ c body => GRun.loop c body.erase.ext body.gext body.run
  | _, _, _, .block body => GRun.block body.erase.ext body.gext body.run
  | _, _, _, .call _ args ret body => GRun.call args ret body.erase.ext body.run
  | _, _, _, .callRec _ _ args ret body => GRun.call args ret (body ()).erase.ext (body ()).run
  | _, _, _, .tryCall call rets ok err code pnc other sargs sbody self =>
    GRun.tryCall call rets ok.erase.ext ok.gext ok.run err.erase.ext err.gext err.run code
      pnc.erase.ext pnc.gext pnc.run other.erase.ext other.gext other.run sargs
      sbody.erase.ext sbody.run self
  | _, _, _, .callReceiver _ args r body op =>
    GRun.callReceiver args r body.erase.ext body.run op
  | _, _, _, .callReceiverPush _ args r body code value =>
    GRun.callReceiverPush args r body.erase.ext body.run code.erase.ext code.gext code.run value
  | _, _, _, .catchData c rets sargs sbody self kind _ body =>
    GRun.catchData c rets sargs sbody.ext sbody.runR self kind body.erase.ext body.gext body.run

/-- **The run of an annotated program** from a runtime and a ghost state. -/
def GProg.run : {Γ : Ctx} → {Δ : GCtx} → {Γ' : Ctx} → {Δ' : GCtx} → GProg C F Γ Δ Γ' Δ' →
    GStep C F Γ Δ Γ' Δ'
  | _, _, _, _, .nil => GRun.nil
  | _, _, _, _, .stmt s P => GRun.seq s.run P.run
  | _, _, _, _, .ghost s P => GRun.seq (GRun.ghost s) P.run

end

end Solidity.GhostState
