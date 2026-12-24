import Solidity.Goals.LoweringSessionV2

/-!
# Refute-first: the lowered session, executable

`IntrinsicSession.run` cannot be evaluated: it runs bodies by the noncomputable `Prog.run`.
Here it is mirrored with the fuelled `Prog.runF`, at a bound with no resource failure.
`sessionF_sound`: whenever the fuel suffices, `sessionF` gives the events of `run`.
-/

namespace Solidity.Tools.RefuteFirst.Session

open Solidity Solidity.Goals.Shrink.Lowering Solidity.Correctness.Lowering.Total
open Solidity.Roadmap (SessionEnv Event Outcome)
open Solidity.ContractWorld (World Handle Entry Context)
open Solidity.Semantics.IntrinsicSession
open Solidity.Lowering.V08.EnvironmentProjection (liftWord liftAddress requestContext)

/-! ## The frames and the session, with fuel -/

section Fuel

variable {K : Type} [DecidableEq K] {contracts : K → Contract}

/-- `World.callFrame` at the fuel `n`. -/
def callFrameF (n : Nat) (w : World contracts) {k : K} {α : Type} (r : Handle k)
    (entry : Entry (contracts k) α) (ctx : Context) :
    TRes (World contracts × State (contracts k) entry.locals) := do
  if w.isLibrary k || (ctx.isStatic && !(ContractWorld.emptyBody entry.body)) then .error .revert else do
    let st ← TRes.ofOpt (w.storage? r)
    let σ ← w.enter r.address ctx st entry.payable
    let o ← entry.body.runF n σ
    let next ← w.finish r.address o.st
    pure (next, o.st)

theorem callFrameF_approx (n : Nat) (w : World contracts) {k : K} {α : Type} (r : Handle k)
    (entry : Entry (contracts k) α) (ctx : Context) :
    TRes.Approx (callFrameF n w r entry ctx) (w.callFrame r entry ctx) := by
  unfold callFrameF World.callFrame
  split
  · exact .refl _
  · exact .bind (.refl _) fun _ => .bind (.refl _) fun σ =>
      .bind (Prog.runF_approx n entry.body σ) fun _ => .refl _

/-- `World.call` at the fuel `n`. -/
def callF (n : Nat) (w : World contracts) {k : K} {α : Type} (r : Handle k)
    (entry : Entry (contracts k) α) (ctx : Context) : TRes (World contracts × α) := do
  let (next, σ) ← callFrameF n w r entry ctx
  let result ← entry.result σ
  pure (next, result)

theorem callF_approx (n : Nat) (w : World contracts) {k : K} {α : Type} (r : Handle k)
    (entry : Entry (contracts k) α) (ctx : Context) :
    TRes.Approx (callF n w r entry ctx) (w.call r entry ctx) :=
  .bind (callFrameF_approx n w r entry ctx) fun _ => .refl _

omit [DecidableEq K] in
/-- `World.create` at the fuel `n`. -/
def createF (n : Nat) (w : World contracts) (k : K) (self : ContractWorld.Address)
    (ctor : Prog (contracts k) [] []) (ctx : Context) : TRes (World contracts × Handle k) :=
  if w.isLibrary k then .error .revert else do
    if (w.accounts self).isSome || decide (self = ctx.sender) || ctx.isStatic then .error .revert else do
      let σ ← w.enter self ctx (Storage.init (contracts k))
        (((contracts k).ctor.map (·.payable)).getD false)
      let o ← ctor.runF n σ
      let next ← w.finish self o.st
      pure (next, ⟨self⟩)

omit [DecidableEq K] in
theorem createF_approx (n : Nat) (w : World contracts) (k : K) (self : ContractWorld.Address)
    (ctor : Prog (contracts k) [] []) (ctx : Context) :
    TRes.Approx (createF n w k self ctor ctx) (w.create k self ctor ctx) := by
  unfold createF World.create
  split
  · exact .refl _
  · show TRes.Approx _ (ite _ _ _)
    split
    · exact .refl _
    · exact .bind (.refl _) fun σ => .bind (Prog.runF_approx n ctor σ) fun _ => .refl _

omit [DecidableEq K] in
/-- A transaction over an approximation is the transaction, unless it ran out of fuel. -/
theorem transact_eq {α : Type} (w : World contracts) {f g : World contracts → TRes (World contracts × α)}
    (h : ∀ v, TRes.Approx (f v) (g v)) (done : (w.transact f).2 ≠ .error .diverge) :
    w.transact f = w.transact g := by
  unfold World.transact at done ⊢
  rcases h w.resetTransient with e | e
  · rw [e] at done; exact absurd rfl done
  · rw [e]

end Fuel

section Run

variable {contracts : List Contract} (main : Nat) (roles : Fin contracts.length → ContractWorld.Role)
  (ctor : (k : Fin contracts.length) → Roadmap.Bytes → Option (Prog contracts[k] [] []))
  (entry : (k : Fin contracts.length) → Roadmap.Bytes → Option (Entry contracts[k] Roadmap.Bytes))
  (F : Roadmap.Fixed) (e : SessionEnv) (n : Nat)

/-- What a step shows: its events, its world, and whether the session stops. -/
abbrev Shown (contracts : List Contract) := List Event × World (catalog contracts) × Bool

/-- A step without the frames it recorded. -/
def shown (s : StepOut (catalog contracts)) : Shown contracts := (s.events, s.world, s.stops)

/-- Whether a result is out of fuel. -/
def starved {α : Type} : TRes α → Bool
  | .error .diverge => true
  | _ => false

theorem starved_ne {α : Type} {r : TRes α} (h : starved r = false) : r ≠ .error .diverge := by
  rintro rfl; cases h

/-- `IntrinsicSession.deploy` with no resource failure, at the fuel `n`; none out of fuel. -/
def deployF : Option (Shown contracts) :=
  let w := initial roles e
  let this := F.createAddress e.deployer e.deployNonce
  let done out address := Event.deploy e.deployer e.deployValue e.deployArgs out address
  if hk : main < contracts.length then
    match ctor ⟨main, hk⟩ e.deployArgs with
    | none => some ([done (.revert []) none], w, false)
    | some body =>
      let res := w.transact fun v => createF n v ⟨main, hk⟩ (liftAddress this) body (deployContext wire e)
      if starved res.2 then none else some <|
        match res.2 with
        | .ok _ => ([done (.success []) (some this)], res.1, false)
        | .error h =>
          if ContractWorld.catchable h then ([done (.revert h.data) none], res.1, false)
          else ([], w, true)
  else some ([done (.revert []) none], w, false)

/-- `IntrinsicSession.request` with no resource failure, at the fuel `n`. -/
def requestF (h : List Event) (w : World (catalog contracts)) (q : Roadmap.Request) :
    Option (Shown contracts) :=
  let done := Event.tx q.sender q.target q.value q.timestamp q.input
  if ¬ Funded F e h q then some ([], w, false) else
  match w.accounts (liftAddress q.target) with
  | none => some ([done (.success [])], w, false)
  | some ⟨k, _⟩ =>
    match entry k q.input with
    | none => some ([done (.revert [])], w, false)
    | some en =>
      let res := (w.atTime (liftWord q.timestamp)).transact fun v =>
        callF n v (⟨liftAddress q.target⟩ : Handle k) en (requestContext q (responses wire e h))
      if starved res.2 then none else some <|
        match outcomeOf res.2 with
        | some out => ([done out], res.1, false)
        | none => ([], w, true)

variable {roles ctor entry F e n} {r : Bound}

theorem deployF_sound (ok : r.NoFail) {s : Shown contracts}
    (h : deployF main roles ctor F e n = some s) :
    shown (deploy main roles ctor F wire r e) = s := by
  unfold deployF at h
  unfold deploy
  simp only [ok.1, Bool.false_eq_true, if_false]
  split at h
  · rename_i hk
    simp only [hk, dif_pos]
    split at h
    · rename_i eq; rw [eq]; cases h; rfl
    · rename_i body eq
      rw [eq]
      simp only at h ⊢
      split at h
      · cases h
      · rename_i fed
        have fed := starved_ne (Bool.eq_false_iff.2 fed)
        rw [transact_eq _ (fun v => createF_approx n v _ _ _ _) fed] at h
        cases h
        generalize World.transact _ _ = res
        rcases res with ⟨w', h | a⟩
        · by_cases c : ContractWorld.catchable h = true <;>
            simp only [shown, c, if_true, if_false, Bool.false_eq_true]
        · rfl
  · rename_i hk
    simp only [hk, dif_neg, not_false_eq_true]
    cases h; rfl

theorem requestF_sound (ok : r.NoFail) {hist : List Event} {i : Nat} {w : World (catalog contracts)}
    {q : Roadmap.Request} {s : Shown contracts} (h : requestF entry F e n hist w q = some s) :
    shown (request entry F wire r e hist i w q) = s := by
  unfold requestF at h
  unfold request
  simp only [ok.2, Bool.false_eq_true, if_false]
  split at h
  · rename_i no; rw [if_pos no]; cases h; rfl
  · rename_i yes
    rw [if_neg yes]
    split at h
    · rename_i eq; rw [eq]; cases h; rfl
    · rename_i k a eq
      rw [eq]
      simp only at h ⊢
      split at h
      · rename_i eq; rw [eq]; cases h; rfl
      · rename_i en eq
        rw [eq]
        simp only at h ⊢
        split at h
        · cases h
        · rename_i fed
          have fed := starved_ne (Bool.eq_false_iff.2 fed)
          rw [transact_eq _ (fun v => callF_approx n v _ _ _) fed] at h
          cases h
          generalize World.transact _ _ = res
          cases outcomeOf res.2 <;> rfl

variable (entry F e n)

/-- `IntrinsicSession.step` with no resource failure, at the fuel `n`. -/
def stepF (h : List Event) (w : World (catalog contracts)) : Roadmap.Action → Option (Shown contracts)
  | .request q => requestF entry F e n h w q
  | .credit t v => some (shown (credit w t v))

/-- The events of `IntrinsicSession.go`, `k` more actions. -/
def goF (hist : List Event) (i : Nat) (w : World (catalog contracts)) : Nat → Option (List Event)
  | 0 => some hist
  | k + 1 =>
    match e.requests hist i with
    | none => some hist
    | some a => do
      let (evs, w', stops) ← stepF entry F e n hist w a
      if stops then some hist else goF (hist ++ evs) (i + 1) w' k

variable (roles ctor)

/-- **The events of a session run** of `horizon` actions, at the fuel `n`. -/
def sessionF (horizon : Nat) : Option (List Event) := do
  let (evs, w, stops) ← deployF main roles ctor F e n
  if stops then some [] else goF entry F e n evs 0 w horizon

variable {roles ctor entry F e n}

theorem goF_sound (ok : r.NoFail) : ∀ (k : Nat) {hist : List Event} {i : Nat}
    {w : World (catalog contracts)} {evs : List Event}, goF entry F e n hist i w k = some evs →
    (go entry F wire r e hist i w k).pfx.events = evs
  | 0, _, _, _, _, h => by cases h; rfl
  | k + 1, hist, i, w, evs, h => by
    unfold goF at h
    unfold go
    split at h
    · rename_i eq; rw [eq]; cases h; rfl
    · rename_i a eq
      rw [eq]
      simp only at h ⊢
      cases hs : stepF entry F e n hist w a with
      | none => rw [hs] at h; cases h
      | some s =>
        rw [hs] at h
        have same : shown (step entry F wire r e hist i w a) = s := by
          cases a with
          | request q => exact requestF_sound ok hs
          | credit t v => exact Option.some.inj hs
        subst same
        simp only [shown, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · rename_i st; rw [if_pos st]; cases h; rfl
        · rename_i st; rw [if_neg st]; exact goF_sound ok k h

/-- **`sessionF` computes the events of `run`** at every bound with no resource failure. -/
theorem sessionF_sound (ok : r.NoFail) {evs : List Event}
    (h : sessionF main roles ctor entry F e n r.horizon = some evs) :
    (run main roles ctor entry F wire .fresh e r).pfx.events = evs := by
  unfold sessionF at h
  cases hd : deployF main roles ctor F e n with
  | none => rw [hd] at h; cases h
  | some s =>
    rw [hd] at h
    have same := deployF_sound main ok hd
    subst same
    simp only [shown, Option.bind_eq_bind, Option.bind_some] at h
    unfold run
    split at h
    · rename_i st; simp only [st, if_true]; cases h; rfl
    · rename_i st; simp only [st]; exact goF_sound ok _ h

end Run

end Solidity.Tools.RefuteFirst.Session
