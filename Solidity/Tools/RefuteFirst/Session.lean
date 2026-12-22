import Solidity.Tools.RefuteFirst.Elab
import Solidity.Goals.LoweringSessionV2

/-!
# Refute-first: the session lift

`SessionLiftV3 D` says that a contract and the Source program its spelling elaborates to
show the same session: every event of the Source session is one of the lowered session, in
order (`AgreesV3`). Both sides run here on a random contract of scalar variables and
functions, deployed once and then sent a few requests, and the event lists are compared.

**Why a mismatch refutes `SessionLiftV3 D` for every `D`.** The probe follows the
statement's own definitions:

* the unit spells the contract as `Origin` asks: one plain contract, `Decode.stateVars` of
  its variables, no constructor, functions with no parameters, returns or modifiers, bodies
  by `Decode.tables1.items` (`items_spellsT`); the compilation is `ctorArgs := fun _ => some []`,
  `entries` picks the function by the first four bytes, as `entryOf` does. `Names` holds because
  the unit and the contract have the same functions. `Accepted` and `Origin.enters` are checked by running the elaborator:
  every entry must elaborate, to a program `okProg` returns a proof of `ProgOk` for;
* the environment is allowed and `ToDeployed`: every request is addressed to the created
  address, and is issued only when the history has the successful deployment;
* the lowered session is `runOf` at a bound with no failures; it is computed by `sessionF`,
  which `sessionF_sound` proves to give the events of `run` whenever the fuel suffices (a
  case where it does not is discarded). `Ready` needs the hash guard: a contract of scalar
  roots hashes nothing (`ready_of_hashed_nil`);
* only `D.fuel` is read, for the horizon. `AgreesV3` compares at every horizon
  `D.fuel n` and Source step count, and a shorter target horizon only shows fewer events,
  so an event of the Source session that the full lowered session does not have at its
  place is missing at every `D.fuel n`.

What stays argued, neither proved nor run, is `Names`, `Origin.plain`, `Origin.spelled` and
`Origin.entries` of the first step, and the hash guard and the last step, because the elaborator is
`partial`; hence the evidence `modelled`.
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

/-! ## The accepted fragment, checked -/

section Accepted

open Solidity.Backend.AbiWorld.PublicCompilerTotal

variable {C : Contract}

/-- A value over scalar roots and locals, with its proof of acceptance. -/
def okVal {Γ : Ctx} : {p : PrimTy} → (v : Val C Γ p) → Option (PLift (ValOk v))
  | _, .simple (.lit n h) => some ⟨.lit n h⟩
  | _, .simple (.bool b) => some ⟨.bool b⟩
  | _, .simple (.local i) => some ⟨.local i⟩
  | _, .read (.root r h) => some ⟨.read (.root r h)⟩
  | _, .binop op h hq a b => do return ⟨.binop op h hq (← okVal a).1 (← okVal b).1⟩
  | _, .unop op h hq a => do return ⟨.unop op h hq (← okVal a).1⟩
  | _, .ternary c a b => do return ⟨.ternary (← okVal c).1 (← okVal a).1 (← okVal b).1⟩
  | _, _ => none

mutual
/-- A statement of the scalar part of the accepted fragment that keeps the alias kinds. -/
def okStmt (K : Kinds) : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → Option (PLift (∃ K', StmtOk K s K' ∧ K' = K))
  | _, _, .assign (.root r h) (.val v) => do return ⟨_, .assign (.root r h) (← okVal v).1, rfl⟩
  | _, _, .require c => do return ⟨_, .require (← okVal c).1, rfl⟩
  | _, _, .assert c => do return ⟨_, .assert (← okVal c).1, rfl⟩
  | _, _, .revert => some ⟨_, .revert, rfl⟩
  | _, _, .ite c t e => do
    return ⟨_, .ite (← okVal c).1 (← okProg K t).1 (← okProg K e).1, rfl⟩
  | _, _, .block b => do return ⟨_, .block (← okProg K b).1, rfl⟩
  | _, _, .call f .nil .none b => do return ⟨_, .callNone f .nil (← okProg [] b).1, rfl⟩
  | _, _, _ => none
/-- **A program of the accepted fragment**, if this checker recognizes it: the proof is the
`ProgOk` that `Compilation.Accepted` asks. -/
def okProg (K : Kinds) : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → Option (PLift (ProgOk K P))
  | _, _, .nil => some ⟨.nil⟩
  | _, _, .cons s P => do
    let s ← okStmt K s
    let P ← okProg K P
    return ⟨by obtain ⟨_, h, rfl⟩ := s.1; exact .cons h P.1⟩
end

end Accepted

/-! ## The two sessions of a contract -/

instance : FreshNames := productionNames

/-- The unit that spells `C`, as `Origin` asks. -/
def unitOf (C : Contract) : Option (Source.Syn .unit) := do
  let vars ← Decode.stateVars C.vars
  let rec append : Source.Syn (.list (.part false)) → Source.Syn (.list (.part false)) →
      Source.Syn (.list (.part false))
    | .nil, t => t
    | .cons a r, t => .cons a (append r t)
  let rec functions : List (Name × FunDecl) → Option (Source.Syn (.list (.part false)))
    | [] => some .nil
    | (f, d) :: rest => do
      let body ← Decode.tables1.items .body d.body
      return .cons (.function (.ident f) .nil (some .pub) none .nil false none .nil
        (.some (.block body))) (← functions rest)
  return .unit (.cons (.contract false "C" .none .nil (append vars (← functions C.funs))) .nil)

def address (n : Nat) (h : n < 2 ^ 160 := by decide) : Roadmap.Address := ⟨n, h⟩

/-- The parameters both sides read: the real hash, no precompile. -/
def fixed : Roadmap.Fixed where
  evm := { keccak := Roadmap.Evm.keccakWord, keccak_lt := fun _ => Nat.mod_lt _ (by decide),
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun balance _ a => balance a
  regionLen := 1
  rootSlots := 1

/-- The session: a deployment, then one request per input in `calls`, each only once the
history has the deployment (`SessionEnv.ToDeployed`). -/
def environment (calls : List Roadmap.Bytes) : SessionEnv :=
  let target := fixed.createAddress (address 5) ⟨0, by decide⟩
  let created (h : List Event) : Bool := h.any fun
    | .deploy s v a (.success _) (some t) =>
      s = address 5 && v = ⟨0, by decide⟩ && a = [] && t = target
    | _ => false
  { deployer := address 5
    deployNonce := ⟨0, by decide⟩
    deployValue := ⟨0, by decide⟩
    deployArgs := []
    balance := fun _ => ⟨0, by decide⟩
    hasCode := fun _ _ => false
    requests := fun h i => do
      let input ← calls[i]?
      if created h then
        some (.request ⟨address 5, target, ⟨0, by decide⟩, ⟨0, by decide⟩, input⟩)
      else none
    callee := fun _ => .answer (.success []) }

/-- One line for an event of these sessions. -/
def eventText : Event → String
  | .deploy _ _ _ o a => s!"deploy: {outcomeText o}{if a.isSome then ", created" else ""}"
  | .tx _ _ _ _ i o => s!"request {i}: {outcomeText o}"
  | e => (repr e).pretty 1000
where outcomeText : Outcome → String
  | .success d => s!"success {d}"
  | .revert d => s!"revert {d}"

/-- **One case**: the Source events that the lowered session does not have at their place, if
any. Discarded when a premise of the statement fails or cannot be checked. -/
def compare (C : Contract) (calls : List Name) : ModelRes := Id.run do
  let some u := unitOf C | return .discarded
  let some el := Source.elaborate (Source.resolveUnit { pipeline := .legacy } u) | return .discarded
  let P := srcProgOf el fixed "C"
  -- the dispatch table: each function by its selector
  let table := C.funs.map fun (f, _) => (Source.selector (f ++ "()"), f)
  let env := environment (calls.filterMap fun f => (table.find? (·.2 = f)).map (·.1))
  let c : Compilation := {
    C, ctorArgs := fun _ => some []
    entries := fun input => (table.lookup (input.take 4)).map fun f => ⟨f, [], fun _ _ => .ok [], false⟩ }
  -- `Compilation.Accepted` and `Origin.enters`, function by function
  for (input, _) in table do
    match c.entry input with
    | none => return .discarded
    | some en => if (okProg [] en.body).isNone then return .discarded
  let code := loweredCode c
  let some lowered := sessionF code.main code.roles code.ctor code.entry fixed env 200 (calls.length + 1)
    | return .discarded
  let source := (Source.sessionAtEvents P env 60).events
  if source.isPrefixOf lowered then return .held
  let i := ((source.zip lowered).takeWhile fun (a, b) => a = b).length
  let at' (l : List Event) := (l[i]?.map eventText).getD "no event"
  return .hit [Arb.text C, s!"requests {calls}", s!"event {i} of the Source session: {at' source}",
    s!"event {i} of the lowered session: {at' lowered}"]

/-- Smaller contracts and sessions that still disagree, in at most `fuel` more cases. -/
def minimize (fuel : Nat) (C : Contract) (calls : List Name) (tr : List String) : List String := Id.run do
  let mut best := (C, calls, tr)
  let mut left := fuel
  let mut go := true
  while go do
    go := false
    let (C, calls, _) := best
    for (C', calls') in (shrinkList (fun _ => []) calls).map (C, ·) ++ (Arb.shrink C).map (·, calls) do
      if left = 0 then break
      left := left - 1
      if calls'.all fun f => C'.funs.any (·.1 = f) then
        if let .hit t := compare C' calls' then
          best := (C', calls', t); go := true; break
  return best.2.2

/-- The statement without `delete`, which the accepted fragment has not. -/
def noDelete : RawStmt → Option RawStmt
  | .delete _ => none
  | .ite c t e => some (.ite c (t.filterMap noDelete) (e.filterMap noDelete))
  | .block b => some (.block (b.filterMap noDelete))
  | s => some s

/-- A random contract and one to three requests of its functions. -/
def draw (n : Nat) : Gen ModelRes := do
  let C ← genContract n
  let C := { C with funs := C.funs.map fun (f, d) => (f, plainFun (d.body.filterMap noDelete)) }
  let calls ← times (1 + (← randBelow 3)) (pickD "f" (C.funs.map (·.1)))
  return match compare C calls with
  | .hit tr => .hit (minimize 80 C calls tr)
  | r => r

def gaps : List String := [
  "events only: the storage relation `D.globRel` and the backward clause of `PassCorrect` are not run",
  "scalar variables, no constructor, no value, no loop, one pipeline (legacy)"]

instance : ModelProbe Solidity.Goals.sessionLiftV3DiagramV4 := ⟨draw, gaps⟩
instance : ModelProbe Solidity.Goals.loweringBySimulationV5 := ⟨draw, gaps ++
  ["`∃ D`: a hit refutes `SessionLiftV3 D` for every `D`; the other conjuncts under it are not run"]⟩

end Solidity.Tools.RefuteFirst.Session
