import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalCallStatement

/-! Local composition of external world-call phases. The predicates below range
 over complete results, including the state at a failure. No whole-try relation
 or canonical source/intrinsic decoder is assumed. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalWorldTryCompose

open ExternalCallStatement
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Roadmap Solidity.Source.EM

/-- Raw source revert bytes must justify the preclassified world entry. In
particular the `other` case preserves the original bytes, not a re-encoding. -/
def PayloadAgree (raw : Bytes) : Semantics.ExtResult → Prop
  | .ok _ => False
  | .error reason => Semantics.decodeError raw = some reason
  | .panic code => Semantics.decodeError raw = none ∧ Semantics.decodePanic raw = some code
  | .other data => raw = data ∧ Semantics.decodeError raw = none ∧ Semantics.decodePanic raw = none

section Source
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
  (G : Glob E) (ops : StatementCalls E) (F : Fr) (n nps : Nat)
  (ph : Option (Continuation E)) (path : List Nat) (calls : List Decl)
  {dn : DeclName} {ps rs : List STy} (target : RExpr E Γ (.contract dn)) (decl : Decl)
  (args : RConvArgs E Γ ps)

/-- Encoding, code lookup and actual address execution compose independently.
The last premise is about the actual call with empty locals, zero value, exact
selector/argument order and mutability flag; its callee locals are discarded. -/
theorem enter_compose (a : Address) (vs : Vals E.layout ps) (st : AssumptionV2.State E Γ)
    (Q : (Except (AssumptionV2.Halt E) Outcome × AssumptionV2.State E Γ) → Prop)
    (hencode : ∀ why st1, (encodeVals F n false vs.toR).run st = (.error why, st1) →
      Q (.error (.source why), st1))
    (hinstance : ∀ data st1 why st2,
      (encodeVals F n false vs.toR).run st = (.ok data, st1) →
      (instanceAt G a).run st1 = (.error why, st2) → Q (.error (.source why), st2))
    (hmissing : ∀ data st1 inst st2,
      (encodeVals F n false vs.toR).run st = (.ok data, st1) →
      (instanceAt G a).run st1 = (.ok inst, st2) →
      (inst.isNone && !G.hasCode st2.2.events a) = true → Q (.error (.source (.revert [])), st2))
    (haddress : ∀ data st1 inst st2 result next after,
      (encodeVals F n false vs.toR).run st = (.ok data, st1) →
      (instanceAt G a).run st1 = (.ok inst, st2) →
      (inst.isNone && !G.hasCode st2.2.events a) ≠ true →
      (ops.address F (path ++ [2]) calls a ⟨0, by decide⟩ (sourceInput G decl data)
        (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E, st2.2) =
        (result, (next, after)) → Q (result, (st2.1, after))) :
    Q ((sourceEnter G ops F n path calls decl a vs).run st) := by
  rw [sourceEnter_run]
  cases he : (encodeVals F n false vs.toR).run st with | mk encoded st1 =>
    cases encoded with
    | error why => exact hencode why st1 he
    | ok data =>
      simp only []
      cases hi : (instanceAt G a).run st1 with | mk found st2 =>
        cases found with
        | error why => exact hinstance data st1 why st2 he hi
        | ok inst =>
          simp only []
          split
          · next hm => exact hmissing data st1 inst st2 he hi hm
          · next hm =>
            cases ha : (ops.address F (path ++ [2]) calls a ⟨0, by decide⟩ (sourceInput G decl data)
              (decl.fnMut == some .view || decl.fnMut == some .pure)).run (L0 E, st2.2) with
            | mk result state =>
              rcases state with ⟨next, after⟩
              cases result <;> exact haddress data st1 inst st2 _ next after he hi hm ha

/-- Receiver evaluation and extraction precede argument conversion. Entry
agreements can be supplied by `enter_compose`; every operand failure retains
its actual intermediate locals and global state. -/
theorem callee_compose (st : AssumptionV2.State E Γ)
    (Q : (Except (AssumptionV2.Halt E) Outcome × AssumptionV2.State E Γ) → Prop)
    (hreceiver : ∀ why st1,
      (ops.expression F (path ++ [0]) calls target).run st = (.error why, st1) → Q (.error why, st1))
    (hvalue : ∀ rv st1 why,
      (ops.expression F (path ++ [0]) calls target).run st = (.ok rv, st1) →
      rv.get = .error why → Q (.error (.source why), st1))
    (hargs : ∀ rv st1 a why st2,
      (ops.expression F (path ++ [0]) calls target).run st = (.ok rv, st1) →
      rv.get = .ok (.contract a) →
      (ops.converted F (path ++ [1]) calls args).run st1 = (.error why, st2) → Q (.error why, st2))
    (hentry : ∀ rv st1 a vs st2,
      (ops.expression F (path ++ [0]) calls target).run st = (.ok rv, st1) →
      rv.get = .ok (.contract a) →
      (ops.converted F (path ++ [1]) calls args).run st1 = (.ok vs, st2) →
      Q ((sourceEnter G ops F n path calls decl a vs).run st2)) :
    Q ((sourceCallee G ops F n path calls target decl args).run st) := by
  rw [sourceCallee_run]
  cases hr : (ops.expression F (path ++ [0]) calls target).run st with | mk result st1 =>
    cases result with
    | error why => exact hreceiver why st1 hr
    | ok rv =>
      simp only []
      cases hv : rv.get with
      | error why => exact hvalue rv st1 why hr hv
      | ok value =>
        cases value <;> try contradiction
        simp only []
        cases ha : (ops.converted F (path ++ [1]) calls args).run st1 with | mk result st2 =>
          cases result with
          | error why => exact hargs rv st1 _ why st2 hr hv ha
          | ok vs => exact hentry rv st1 _ vs st2 hr hv ha

variable (ok : Items E R M k (rs.reverseAux Γ) Δ) (cbind : Bool)
  (cat : Items E R M k (catchCtx cbind Γ) Θ) (l1 : Locals E.layout Γ)
  (st : AssumptionV2.State E [])
  (Q : AssumptionV2.Result E [] (Source.Out E.layout Γ Γ) → Prop)

/-- Return decoding is local: short data, decoder failure and the selected
body's complete result are separate obligations, including the scope close. -/
theorem success_compose (data : Bytes)
    (hshort : data.length < 32 * rs.length → Q (.error (.source (.revert [])), st))
    (hdecode : ∀ why, ¬ data.length < 32 * rs.length →
      decodeVals E.layout data rs 0 = .error why → Q (.error (.source why), st))
    (hbody : ∀ vs, ¬ data.length < 32 * rs.length →
      decodeVals E.layout data rs 0 = .ok vs →
      Q (match (ops.items F (path ++ [3]) calls nps ph ok (vs.onto l1)).run st with
        | (.error why, st1) => (.error why, st1)
        | (.ok o, st1) => AM.inject (o.up Γ >>= Source.Out.close, st1))) :
    Q ((sourceClause ops F nps ph path calls ok cbind cat (.success data) l1).run st) := by
  rw [sourceClause_success_run]
  split
  · next hs => exact hshort hs
  · next hs =>
    cases hd : decodeVals E.layout data rs 0 with
    | error why => exact hdecode why hs hd
    | ok vs => exact hbody vs hs hd

/-- Raw-data catch allocation is observable: allocation failure retains its
state; a successful allocation binds the precise reference before the body. -/
theorem bound_compose (cat : Items E R M k (catchCtx true Γ) Θ) (data : Bytes)
    (halloc : ∀ why st1,
      (allocRef (Data.bytes (D := E.layout) (l := .memory) data)).run st = (.error why, st1) →
      Q (.error (.source why), st1))
    (hbody : ∀ ref st1,
      (allocRef (Data.bytes (D := E.layout) (l := .memory) data)).run st = (.ok ref, st1) →
      Q (match (ops.items F (path ++ [4]) calls nps ph cat (.cons ref l1)).run st1 with
        | (.error why, st2) => (.error why, st2)
        | (.ok o, st2) => AM.inject (o.up Γ >>= Source.Out.close, st2))) :
    Q ((sourceClause ops F nps ph path calls ok true cat (.revert data) l1).run st) := by
  rw [sourceClause_bound_run]
  cases ha : (allocRef (Data.bytes (D := E.layout) (l := .memory) data)).run st with
  | mk result st1 =>
    cases result with
    | error why => exact halloc why st1 ha
    | ok ref => exact hbody ref st1 ha

/-- A plain catch has no allocation or data binding; the selected body's
close still preserves abrupt outcomes and close failures. -/
theorem plain_compose (cat : Items E R M k (catchCtx false Γ) Θ) (data : Bytes)
    (hbody : Q (match (ops.items F (path ++ [4]) calls nps ph cat l1).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok o, st1) => AM.inject (o.close, st1))) :
    Q ((sourceClause ops F nps ph path calls ok false cat (.revert data) l1).run st) := by
  rw [sourceClause_plain_run]
  exact hbody

/-- Callee/selected-clause composition with an arbitrary target result and
relation. `callee_compose` and `enter_compose` establish its local callee
hypotheses; the three clause helpers establish the selected-clause hypothesis.
Unmatched outcomes remain obligations, not exclusions on accepted requests. -/
theorem try_compose {T : Type} (t : T)
    (Rel : AssumptionV2.Result E [] (Source.Out E.layout Γ Γ) → T → Prop)
    (locals : Locals E.layout Γ) (outer : Locals E.layout []) (before : St E)
    (hhalt : ∀ why next after,
      (sourceCallee G ops F n path calls target decl args).run (locals, before) =
        (.error why, (next, after)) → Rel (.error why, (outer, after)) t)
    (hselected : ∀ out next after,
      (sourceCallee G ops F n path calls target decl args).run (locals, before) =
        (.ok out, (next, after)) →
      Rel ((sourceClause ops F nps ph path calls ok cbind cat out next).run (outer, after)) t) :
    Rel ((StatementStep.tryCall G ops F n nps ph path calls target decl args ok cbind cat locals).run
      (outer, before)) t := by
  rw [source_try_run]
  cases hc : (sourceCallee G ops F n path calls target decl args).run (locals, before) with
  | mk result state =>
    rcases state with ⟨next, after⟩
    cases result with
    | error why => exact hhalt why next after hc
    | ok out => exact hselected out next after hc

end Source
section World
open Solidity.Semantics (lookupBy)
variable {C : Contract} {Γi ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Solidity.Ctx}
  (call : ExtCall C Γi) (rets : Binders ρ)
  (h₁ : Ext (ρ ++ Γi) Γ₁) (ok : TStep C (ρ ++ Γi) Γ₁)
  (h₂ : Ext Γi Γ₂) (err : TStep C Γi Γ₂) (code : CodeBinder κ)
  (h₃ : Ext (κ ++ Γi) Γ₃) (pnc : TStep C (κ ++ Γi) Γ₃)
  (h₄ : Ext Γi Γ₄) (other : TStep C Γi Γ₄) (sargs : Args C Γi ps)
  (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool) (σ : Solidity.State C Γi)

/-- The world-only outcome matrix. Error/Panic/Other entries are already
classified; `PayloadAgree` is a separate source-byte obligation. -/
def worldResult : TRes (Solidity.Out C σ.H Γi) :=
  if (call.addr.evalT σ).1 = 0 then .error .revert else
  match lookupBy (call.keyT σ) σ.tx.ext with
  | none => .error .revert
  | some (.ok vs) => match rets.decodeT (C := C) (H := σ.H) vs with
    | .error e => .error e
    | .ok (r, _) => (ok (σ.withEnv (TEnv.append ρ r σ.env))).map fun o =>
      ⟨o.st.drop ((Ext.append Γi ρ).trans h₁), o.ext⟩
  | some (.error _) => (err σ).map fun o => ⟨o.st.drop h₂, o.ext⟩
  | some (.panic c) => (pnc (panicState code σ c)).map fun o =>
    ⟨o.st.drop ((Ext.append Γi κ).trans h₃), o.ext⟩
  | some (.other _) => (other σ).map fun o => ⟨o.st.drop h₄, o.ext⟩

/-- All target world cases, derived from the existing intrinsic equations.
The zero-address test precedes lookup; decoder failures never enter a catch. -/
theorem world_run
    (hf : (self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1)) = false) :
    TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ =
      worldResult call rets h₁ ok h₂ err code h₃ pnc h₄ other σ := by
  unfold worldResult
  split
  · next hz => exact try_zero call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz
  · next hz =>
    cases hx : lookupBy (call.keyT σ) σ.tx.ext with
    | none => exact try_world_none call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf hx
    | some result =>
      cases result with
      | ok vs =>
        simp only []
        cases hd : rets.decodeT (C := C) (H := σ.H) vs with
        | error e => exact try_world_undecoded call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf hx hd
        | ok pair =>
          rcases pair with ⟨r, rest⟩
          exact try_world_ok call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf hx hd rfl
      | error reason => exact try_world_error call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf hx rfl
      | panic c => exact try_world_panic call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf hx rfl
      | other data => exact try_world_other call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hz hf hx rfl

end World

/-- Success-byte/word decoding is supplied independently by the parent.
Revert agreement instead uses the existing raw Error/Panic decoders. -/
def OutcomeAgree (returns : Bytes → List Semantics.Word → Prop) :
    Outcome → Semantics.ExtResult → Prop
  | .success data, .ok words => returns data words
  | .revert raw, entry => PayloadAgree raw entry
  | _, _ => False

section Compose
variable {E : Env} {R : List STy} {M : Bool} {k : SCtx} {Γ Δ Θ : RCtx}
  (ops : StatementCalls E) (F : Fr) (nps : Nat) (ph : Option (Continuation E))
  (path : List Nat) (calls : List Decl) {rs : List STy}
  (okS : Items E R M k (rs.reverseAux Γ) Δ) (cbind : Bool)
  (cat : Items E R M k (catchCtx cbind Γ) Θ)

/-- Local selected-body matrix. Short success, decoding, allocation and close
failures are included; this predicate never mentions the whole try or clause. -/
def ClauseAgree {T : Type}
    (Rel : AssumptionV2.Result E [] (Source.Out E.layout Γ Γ) → T → Prop)
    (out : Outcome) (locals : Locals E.layout Γ) (st : AssumptionV2.State E []) (t : T) : Prop :=
  match out with
  | .success data =>
    if data.length < 32 * rs.length then Rel (.error (.source (.revert [])), st) t else
    match decodeVals E.layout data rs 0 with
    | .error why => Rel (.error (.source why), st) t
    | .ok vs => Rel (match (ops.items F (path ++ [3]) calls nps ph okS (vs.onto locals)).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok o, st1) => AM.inject (o.up Γ >>= Source.Out.close, st1)) t
  | .revert data => match cbind, cat with
    | true, cat =>
      match (allocRef (Data.bytes (D := E.layout) (l := .memory) data)).run st with
      | (.error why, st1) => Rel (.error (.source why), st1) t
      | (.ok ref, st1) => Rel (match (ops.items F (path ++ [4]) calls nps ph cat (.cons ref locals)).run st1 with
        | (.error why, st2) => (.error why, st2)
        | (.ok o, st2) => AM.inject (o.up Γ >>= Source.Out.close, st2)) t
    | false, cat => Rel (match (ops.items F (path ++ [4]) calls nps ph cat locals).run st with
      | (.error why, st1) => (.error why, st1)
      | (.ok o, st1) => AM.inject (o.close, st1)) t

/-- Discharge a selected clause from its local matrix. -/
theorem clause_agree {T : Type}
    (Rel : AssumptionV2.Result E [] (Source.Out E.layout Γ Γ) → T → Prop)
    (out : Outcome) (locals : Locals E.layout Γ) (st : AssumptionV2.State E []) (t : T)
    (h : ClauseAgree ops F nps ph path calls okS cbind cat Rel out locals st t) :
    Rel ((sourceClause ops F nps ph path calls okS cbind cat out locals).run st) t := by
  cases out with
  | success data =>
    apply success_compose ops F nps ph path calls okS cbind cat locals st (fun result => Rel result t) data
    · intro hs; simpa only [ClauseAgree, hs, if_true] using h
    · intro why hs hd; simpa only [ClauseAgree, hs, if_false, hd] using h
    · intro vs hs hd; simpa only [ClauseAgree, hs, if_false, hd] using h
  | revert data =>
    cases cbind
    · exact plain_compose ops F nps ph path calls okS locals st (fun result => Rel result t) cat data h
    · apply bound_compose ops F nps ph path calls okS locals st (fun result => Rel result t) cat data
      · intro why st1 ha; simpa only [ClauseAgree, ha] using h
      · intro ref st1 ha; simpa only [ClauseAgree, ha] using h

variable (G : Glob E) (n : Nat) {dn : DeclName} {psS : List STy}
  (target : RExpr E Γ (.contract dn)) (decl : Decl) (args : RConvArgs E Γ psS)
  (locals : Locals E.layout Γ) (outer : Locals E.layout []) (before : St E)
  {C : Contract} {Γi ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Solidity.Ctx}
  (call : ExtCall C Γi) (rets : Binders ρ)
  (h₁ : Ext (ρ ++ Γi) Γ₁) (ok : TStep C (ρ ++ Γi) Γ₁)
  (h₂ : Ext Γi Γ₂) (err : TStep C Γi Γ₂) (code : CodeBinder κ)
  (h₃ : Ext (κ ++ Γi) Γ₃) (pnc : TStep C (κ ++ Γi) Γ₃)
  (h₄ : Ext Γi Γ₄) (other : TStep C Γi Γ₄) (sargs : Args C Γi ps)
  (hs : Ext (ρ ++ ps) Γf) (sbody : TStep C (ρ ++ ps) Γf) (self : Bool) (σ : Solidity.State C Γi)
  (Rel : AssumptionV2.Result E [] (Source.Out E.layout Γ Γ) → TRes (Solidity.Out C σ.H Γi) → Prop)

local notation "W" => worldResult call rets h₁ ok h₂ err code h₃ pnc h₄ other σ
local notation "CALLEE" => ExceptT.run (sourceCallee G ops F n path calls target decl args) (locals, before)
local notation "CLAUSE" => ClauseAgree ops F nps ph path calls okS cbind cat Rel

/-- Two-sided world try composition, total in the outcome pairings. Operand,
encoding and callee failures are supplied via the phase lemmas. Successful
callee outcomes use the explicit selected-body matrix. A payload or return
mismatch stays a separate obligation, with no request exclusion. -/
theorem compose_total (returns : Bytes → List Semantics.Word → Prop)
    (hf : (self && decide ((call.addr.evalT σ).1 = σ.tx.selfAddress.1)) = false)
    (hhalt : ∀ why next after, CALLEE = (.error why, (next, after)) →
      Rel (.error why, (outer, after)) W)
    (hzero : ∀ out next after, CALLEE = (.ok out, (next, after)) →
      (call.addr.evalT σ).1 = 0 → CLAUSE out next (outer, after) (.error .revert))
    (hmissing : ∀ out next after, CALLEE = (.ok out, (next, after)) →
      (call.addr.evalT σ).1 ≠ 0 → Semantics.lookupBy (call.keyT σ) σ.tx.ext = none →
      CLAUSE out next (outer, after) (.error .revert))
    (hmatched : ∀ out next after entry, CALLEE = (.ok out, (next, after)) →
      (call.addr.evalT σ).1 ≠ 0 → Semantics.lookupBy (call.keyT σ) σ.tx.ext = some entry →
      OutcomeAgree returns out entry → CLAUSE out next (outer, after) W)
    (hunmatched : ∀ out next after entry, CALLEE = (.ok out, (next, after)) →
      (call.addr.evalT σ).1 ≠ 0 → Semantics.lookupBy (call.keyT σ) σ.tx.ext = some entry →
      ¬ OutcomeAgree returns out entry → CLAUSE out next (outer, after) W) :
    Rel ((StatementStep.tryCall G ops F n nps ph path calls target decl args okS cbind cat locals).run
      (outer, before))
      (TRun.tryCall call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ) := by
  rw [world_run call rets h₁ ok h₂ err code h₃ pnc h₄ other sargs hs sbody self σ hf]
  apply try_compose G ops F n nps ph path calls target decl args okS cbind cat W Rel locals outer before hhalt
  intro out next after hc
  apply clause_agree ops F nps ph path calls okS cbind cat Rel out next (outer, after) W
  by_cases hz : (call.addr.evalT σ).1 = 0
  · simpa only [worldResult, hz, if_true] using hzero out next after hc hz
  · cases hx : Semantics.lookupBy (call.keyT σ) σ.tx.ext with
    | none => simpa only [worldResult, hz, if_false, hx] using hmissing out next after hc hz hx
    | some entry =>
      by_cases ha : OutcomeAgree returns out entry
      · exact hmatched out next after entry hc hz hx ha
      · exact hunmatched out next after entry hc hz hx ha

end Compose

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.ExternalWorldTryCompose
