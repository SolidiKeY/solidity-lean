import Solidity.Examples.Stress.UpgradeableBeacon.Model
import Solidity.Theory.Mutability.Assignable
import Solidity.Semantics.ContractWorld

/-!
# The beacon and its proxies in one world

`Semantics/ContractWorld.lean`'s world with any number of `BeaconModel`s and `ProxyModel`s.
`same_implementation`: two proxies of a beacon resolve to the implementation it names.  The answer
to the proxy's external call is not assumed: `answer` runs the beacon's own `implementation()` in the
same world.  `only_owner_upgrades`: a transaction changes a beacon's implementation only as its
owner's `upgradeTo`, and never a proxy's beacon.

Premises: the code is contract code (`isLibrary = false`), and the beacon is not at address 0.
`resolves` reads one state: beacon and proxy are the accounts there, however they came to be.
Outside: the `delegatecall` a proxy makes with the resolved address (the model has none), so nothing
is said of what the implementation's code does, to the proxy or to a beacon; and the immutable
`_beacon`, which the import reads as a storage field.
-/

namespace Solidity.Examples.Stress.UpgradeableBeacon
open Solidity.ContractWorld Solidity.Theory.Mutability

/-- The two kinds of code of the world. -/
inductive Kind where
  | beacon
  | proxy
deriving DecidableEq
/-- The code of each kind. -/
abbrev code : Kind → Contract
  | .beacon => BeaconModel
  | .proxy => ProxyModel

/-- The word at a root of value type. -/
def word {C : Contract} (s : Storage C) {x : Name} (h : C.rootType x = some (.prim .uint)) : Word :=
  (s.get h).view
/-- The code a beacon names. -/
abbrev implementationOf (s : Storage BeaconModel) : Word := word s (x := "_implementation") rfl
/-- A beacon's owner. -/
abbrev ownerOf (s : Storage BeaconModel) : Word := word s (x := "_owner") rfl
/-- The beacon a proxy is attached to. -/
abbrev beaconOf (s : Storage ProxyModel) : Word := word s (x := "_beacon") rfl

/-- A formula's read of a root is the word there. -/
theorem denote_word {C : Contract} {Γ : Ctx} (σ : State C Γ) {x : Name}
    (h : C.rootType x = some (.prim .uint)) :
    Tm.denote σ (.app2 .find (.app0 .storage) (.app0 (.root x h))) = some (word σ.storage h) := by
  unfold word
  show some _ = _
  congr 1
  show ((σ.storage.get h).obs).word .nil = _
  cases σ.storage.get h
  rfl

theorem find_word {C : Contract} (s : Storage C) {x : Name} (h : C.rootType x = some (.prim .uint)) :
    s.find (SRef.ofRoot x h) = some (.prim (word s h)) := by
  unfold word
  show (s.get h).find .nil = _
  cases s.get h
  rfl

/-- A root the body's `assignableCheck` does not list keeps its word. -/
theorem frame {C : Contract} {Γ Δ : Ctx} {P : Prog C Γ Δ} {locs : List SpecLoc} {σ : State C Γ} {o}
    (hc : assignableCheck P locs = true) (h : P.run σ = .ok o) {x : Name}
    (hx : C.rootType x = some (.prim .uint)) (out : x ∉ assignableRoots locs) :
    word o.st.storage hx = word σ.storage hx := by
  have := (assignableCheck_sound hc h).find (SRef.ofRoot x hx) out
  rw [find_word, find_word] at this
  injection this with this
  injection this

/-- What a proved box says of a successful run. -/
theorem box_run {C : Contract} {Γ Δ : Ctx} {P : Prog C Γ Δ} {φ : Fml C Δ} {σ : State C Γ} {o}
    (h : holds σ (.modal .box P .nil φ)) (r : P.run σ = .ok o) : holds o.st φ := by
  have := h.1
  simp only [Prog.runFrames, r, bind, Except.bind, Frames.run, pure, Except.pure] at this
  exact this

/-- A successful `upgradeTo` was sent by the owner. -/
theorem run_upgradeTo {σ : State BeaconModel []} {a : Word} {o}
    (h : BeaconModel.upgradeTo.run (σ.push (t := .val .uint) a) = .ok o) :
    σ.tx.msgSender = ownerOf σ.storage := by
  apply Classical.byContradiction
  intro ne
  refine box_run (upgradeTo_owner.fmlValid σ a fun e => ne ?_) h trivial
  change Tm.denote (σ.push (t := .val .uint) a) _ = Tm.denote (σ.push (t := .val .uint) a) _ at e
  rw [denote_word] at e
  exact Option.some.inj e

/-- `upgradeTo(a)` leaves `a`, read from its parameter. -/
theorem run_sets {σ : State BeaconModel []} {a : Word} {o}
    (h : BeaconModel.upgradeTo.run (σ.push (t := .val .uint) a) = .ok o) :
    implementationOf o.st.storage = TEnv.get .here o.st.env := by
  have e := box_run (upgradeTo_sets.fmlValid σ a) h
  change Tm.denote o.st _ = Tm.denote o.st _ at e
  rw [denote_word] at e
  exact Option.some.inj e

/-- The beacon's external functions, with their arguments. -/
inductive BeaconCall where
  | implementation | owner | pendingOwner | version
  | upgradeTo (a : Word) | transferOwnership (a : Word) | acceptOwnership | renounceOwnership

/-- `P` with its parameter bound to `a`. -/
def bound {C : Contract} {Δ : Ctx} (a : Word) (P : Prog C [.val .uint] Δ) : Prog C [] Δ :=
  .cons (.declLocal .uint (.user "a") (some (.simple (.lit a.1 a.2)))) P

theorem run_bound {C : Contract} {Δ : Ctx} {a : Word} {P : Prog C [.val .uint] Δ} {σ : State C []} {o}
    (h : (bound a P).run σ = .ok o) :
    ∃ o' , P.run (σ.push (t := .val .uint) a) = .ok o' ∧ o'.st = o.st := by
  unfold bound at h
  rw [Prog.run_cons_ok (σ := σ) (o := ⟨σ.push (t := .val .uint) a, List.prefix_refl _⟩) rfl] at h
  change Except.map _ (P.run (σ.push (t := .val .uint) a)) = _ at h
  cases r : P.run (σ.push (t := .val .uint) a) with
  | error e => rw [r] at h; cases h
  | ok o' => rw [r] at h; cases h; exact ⟨o', rfl, rfl⟩

/-- Each function's imported body. -/
noncomputable def beaconEntry : BeaconCall → Entry BeaconModel Unit
  | .implementation => .mk _ BeaconModel.implementation (fun _ => .ok ()) false
  | .owner => .mk _ BeaconModel.owner (fun _ => .ok ()) false
  | .pendingOwner => .mk _ BeaconModel.pendingOwner (fun _ => .ok ()) false
  | .version => .mk _ BeaconModel.version (fun _ => .ok ()) false
  | .upgradeTo a => .mk _ (bound a BeaconModel.upgradeTo) (fun _ => .ok ()) false
  | .transferOwnership a => .mk _ (bound a BeaconModel.transferOwnership) (fun _ => .ok ()) false
  | .acceptOwnership => .mk _ BeaconModel.acceptOwnership (fun _ => .ok ()) false
  | .renounceOwnership => .mk _ BeaconModel.renounceOwnership (fun _ => .ok ()) false

/-- `implementation()`, its result read back. -/
noncomputable def ask : Entry BeaconModel Word :=
  ⟨_, BeaconModel.implementation, fun σ => .ok (TEnv.get .here σ.env), false⟩
/-- `proxyImplementation()`, its result read back. -/
noncomputable def resolve : Entry ProxyModel Word :=
  ⟨_, ProxyModel.proxyImplementation, fun σ => .ok (TEnv.get .here σ.env), false⟩

theorem run_implementation (σ : State BeaconModel []) :
    ∃ o, BeaconModel.implementation.run σ = .ok o ∧ TEnv.get .here o.st.env = implementationOf σ.storage ∧
      o.st.net = σ.net := by
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := σ
  cases st with | cons i st =>
  cases i
  exact ⟨_, rfl, rfl, rfl⟩

theorem eval_word {C : Contract} {Γ : Ctx} (τ : State C Γ) {x : Name} (h : C.rootType x = some (.prim .uint)) :
    Val.evalT τ (.read (.root x h)) = .ok (word τ.storage h) := by
  show (TRes.ofOpt (τ.storage.find (SRef.ofRoot x h))).bind (fun v => .ok v.view) = _
  rw [find_word]; rfl

/-- The proxy returns the word its beacon answers, whatever it is. -/
theorem run_resolve (σ : State ProxyModel []) (v : Word) (rest)
    (nz : (beaconOf σ.storage).1 ≠ 0)
    (e : σ.tx.ext = (⟨beaconOf σ.storage, "implementation", []⟩, .ok [v]) :: rest) :
    ∃ o, ProxyModel.proxyImplementation.run σ = .ok o ∧ TEnv.get .here o.st.env = v ∧
      o.st.storage = σ.storage ∧ o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance := by
  change ∃ o, ProxyModel.proxyImplementation.runR _ = .ok o ∧ _
  rw [Prog.runR_eq]
  unfold ProxyModel.proxyImplementation
  simp only [Prog.runC, Stmt.runC, TRun.seq, TRun.declLocal, TRun.call, TRun.tryCall, bind, Except.bind, pure,
    Except.pure, Args.evalT, Bool.false_and, Bool.false_eq_true, if_false, eval_word]
  have k : ∀ {Γ : Ctx} (τ : State ProxyModel Γ), τ.tx = σ.tx → ∀ c : ExtCall ProxyModel Γ,
      c.keyT τ = ⟨beaconOf σ.storage, "implementation", []⟩ →
      Semantics.lookupBy (c.keyT τ) τ.tx.ext = some (.ok [v]) := by
    intro Γ τ ht c hc
    rw [ht, e, hc]; exact if_pos rfl
  rw [if_neg, k]
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · rfl
  · rfl
  · exact nz

theorem run_keeps_arg {σ : State BeaconModel []} {a : Word} {o}
    (h : BeaconModel.upgradeTo.run (σ.push (t := .val .uint) a) = .ok o) : TEnv.get .here o.st.env = a := by
  change BeaconModel.upgradeTo.runR _ = _ at h
  rw [Prog.runR_eq] at h
  unfold BeaconModel.upgradeTo at h
  simp only [Prog.runC, TRun.seq] at h
  split at h
  · rename_i o₁ h₁
    simp only [Stmt.runC, TRun.call] at h₁
    obtain ⟨x, _, h₁⟩ := tbind_ok_inv h₁
    obtain ⟨y, _, h₁⟩ := tbind_ok_inv h₁
    cases h₁; cases h; rfl
  · cases h

/-! ## Transactions of the world -/

theorem storage_at {w : World code} {k : Kind} {r : Handle k} {st : Storage (code k)}
    (h : w.storage? r = some st) : w.accounts r.address = some ⟨k, st⟩ := by
  unfold World.storage? at h
  cases e : w.accounts r.address with
  | none => rw [e] at h; cases h
  | some x =>
    obtain ⟨j, s⟩ := x
    rw [e] at h
    change (if h : j = k then some (h ▸ s) else none) = _ at h
    split at h
    · rename_i eq; subst eq; cases h; rfl
    · cases h

theorem storage_of {w : World code} {k : Kind} {a : Address} {st : Storage (code k)}
    (h : w.accounts a = some ⟨k, st⟩) : w.storage? (⟨a⟩ : Handle k) = some st := by
  unfold World.storage?
  rw [h]
  exact dif_pos rfl

theorem enter_inv {w : World code} {k : Kind} {self : Address} {ctx : Context} {st : Storage (code k)}
    {pay : Bool} {σ : State (code k) []} (h : w.enter self ctx st pay = .ok σ) :
    σ.storage = st ∧ σ.tx = ctx.tx w self := by
  unfold World.enter at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨_, _, h⟩ := tbind_ok_inv h
      cases h; exact ⟨rfl, rfl⟩

theorem call_inv {w w' : World code} {k : Kind} {r : Handle k} {entry : Entry (code k) Unit} {ctx : Context}
    (h : (Operation.call k r entry ctx).run w = .ok w') :
    ∃ (σ : State (code k) []) (o : Out (code k) σ.H entry.locals), w.accounts r.address = some ⟨k, σ.storage⟩ ∧
      σ.tx.msgSender = ctx.sender.1 ∧ entry.body.run σ = .ok o ∧
      w'.accounts = fun a => if a = r.address then some ⟨k, o.st.storage⟩ else w.accounts a := by
  obtain ⟨⟨w1, _⟩, h, e⟩ := tbind_ok_inv h
  cases e
  obtain ⟨⟨w2, τ⟩, h, e⟩ := tbind_ok_inv h
  obtain ⟨_, _, e⟩ := tbind_ok_inv e
  cases e
  obtain ⟨st, σ, o, hs, he, hr, hf, _⟩ := World.callFrame_ok h
  obtain ⟨rfl, ht⟩ := enter_inv he
  exact ⟨σ, o, storage_at hs, by rw [ht]; rfl, hr, World.finish_accounts hf⟩

theorem create_inv {w w' : World code} {k : Kind} {self : Address} {ctor : Prog (code k) [] []} {ctx : Context}
    (h : (Operation.create k self ctor ctx).run w = .ok w') :
    w.accounts self = none ∧ ∀ a, a ≠ self → w'.accounts a = w.accounts a := by
  obtain ⟨⟨w1, r⟩, h, e⟩ := tbind_ok_inv h
  cases e
  constructor
  · cases e : w.accounts self with
    | none => rfl
    | some x =>
      unfold World.create at h
      split at h
      · cases h
      · change (if (w.accounts self).isSome || decide (self = ctx.sender) || ctx.isStatic then _ else _) = _ at h
        simp only [e, Option.isSome_some, Bool.true_or, if_true] at h; cases h
  · obtain ⟨σ, o, _, _, hf, _⟩ := World.create_ok h
    exact fun a ne => World.finish_other hf ne

/-- The proxy's external functions. -/
inductive ProxyCall where
  | proxyBeacon | proxyImplementation
/-- Each function's imported body. -/
noncomputable def proxyEntry : ProxyCall → Entry ProxyModel Unit
  | .proxyBeacon => .mk _ ProxyModel.proxyBeacon (fun _ => .ok ()) false
  | .proxyImplementation => .mk _ ProxyModel.proxyImplementation (fun _ => .ok ()) false

/-- `P` as a closed body whose locals end with it. -/
def closed {C : Contract} {Δ : Ctx} (P : Prog C [] Δ) : Prog C [] [] := .cons (.block P) .nil
/-- `P` with its parameters bound to `a` and `b`. -/
def bound₂ {C : Contract} {Δ : Ctx} (a b : Word) (P : Prog C [.val .uint, .val .uint] Δ) : Prog C [] Δ :=
  .cons (.declLocal .uint (.user "a") (some (.simple (.lit a.1 a.2))))
    (.cons (.declLocal .uint (.user "b") (some (.simple (.lit b.1 b.2)))) P)

/-- The external transactions: deployments of either contract at any address with any
arguments, and calls of every external function of `BeaconModel` and `ProxyModel` by anyone. -/
inductive External : Operation code → Prop where
  | deployBeacon (self : Address) (implementation owner : Word) (ctx : Context) :
      External (.create .beacon self (closed (bound₂ implementation owner BeaconModel.constructor)) ctx)
  | deployProxy (self : Address) (beacon : Word) (ctx : Context) :
      External (.create .proxy self (closed (bound beacon ProxyModel.constructor)) ctx)
  | callBeacon (r : Handle Kind.beacon) (c : BeaconCall) (ctx : Context) : External (.call .beacon r (beaconEntry c) ctx)
  | callProxy (r : Handle Kind.proxy) (c : ProxyCall) (ctx : Context) : External (.call .proxy r (proxyEntry c) ctx)

theorem transferOwnership_writes :
    assignableCheck BeaconModel.transferOwnership [.root "_pendingOwner"] = true := by decide +kernel

theorem proxyImplementation_keeps {σ : State ProxyModel []} {o}
    (h : ProxyModel.proxyImplementation.run σ = .ok o) : o.st.storage = σ.storage := by
  change ProxyModel.proxyImplementation.runR _ = _ at h
  rw [Prog.runR_eq] at h
  unfold ProxyModel.proxyImplementation at h
  simp only [Prog.runC, Stmt.runC, TRun.seq, TRun.declLocal, TRun.call, TRun.tryCall, bind, Except.bind, pure,
    Except.pure, Args.evalT, Bool.false_and, Bool.false_eq_true, if_false, eval_word] at h
  split at h
  · rename_i o₁ h₁
    split at h₁
    · cases h₁
    · rename_i o₂ h₂
      split at h₂
      · rename_i o₃ h₃
        split at h₃
        · cases h₃
        · split at h₃
          · cases h₃
          · split at h₃
            · cases h₃
            · cases h₃; cases h₂; cases h₁; cases h; rfl
          all_goals cases h₃
      · cases h₂
  · cases h

/-- `beacon_step` for the run of one beacon function. -/
theorem beacon_call {c : BeaconCall} {σ : State BeaconModel []} {o} (h : (beaconEntry c).body.run σ = .ok o) :
    implementationOf o.st.storage = implementationOf σ.storage ∨
      ∃ a, c = .upgradeTo a ∧ σ.tx.msgSender = ownerOf σ.storage ∧ implementationOf o.st.storage = a := by
  have ro : ∀ {Δ} {P : Prog BeaconModel [] Δ} {o}, assignableCheck P [.root "_owner", .root "_pendingOwner"] = true →
      P.run σ = .ok o → implementationOf o.st.storage = implementationOf σ.storage :=
    fun hc h => frame hc h rfl (by decide)
  cases c with
  | upgradeTo a =>
    obtain ⟨o', h', e⟩ := run_bound h
    refine .inr ⟨a, rfl, run_upgradeTo h', ?_⟩
    rw [← e, run_sets h', run_keeps_arg h']
  | transferOwnership a =>
    obtain ⟨o', h', e⟩ := run_bound h
    rw [← e]
    exact .inl (frame transferOwnership_writes h' rfl (by decide))
  | implementation => exact .inl (ro (by decide +kernel) h)
  | owner => exact .inl (ro (by decide +kernel) h)
  | pendingOwner => exact .inl (ro (by decide +kernel) h)
  | version => exact .inl (ro (by decide +kernel) h)
  | acceptOwnership => exact .inl (ro (by decide +kernel) h)
  | renounceOwnership => exact .inl (ro (by decide +kernel) h)

/-- A transaction leaves an account as it was, or is a call of it, whose run gives the new storage. -/
theorem step_inv {w w' : World code} {op : Operation code} (x : External op) (run : op.run w = .ok w') {k : Kind} {a : Address}
    {s : Storage (code k)} (at_a : w.accounts a = some ⟨k, s⟩) :
    w'.accounts a = some ⟨k, s⟩ ∨ ∃ entry ctx, op = .call k ⟨a⟩ entry ctx ∧
      ∃ (σ : State (code k) []) (o : Out (code k) σ.H entry.locals), σ.storage = s ∧ σ.tx.msgSender = ctx.sender.1 ∧
        entry.body.run σ = .ok o ∧ w'.accounts a = some ⟨k, o.st.storage⟩ := by
  obtain ⟨j, self, ctor, ctx, rfl⟩ | ⟨j, r, entry, ctx, rfl⟩ :
      (∃ j self ctor ctx, op = .create j self ctor ctx) ∨ ∃ j r entry ctx, op = .call j r entry ctx := by
    cases x
    · exact .inl ⟨_, _, _, _, rfl⟩
    · exact .inl ⟨_, _, _, _, rfl⟩
    · exact .inr ⟨_, _, _, _, rfl⟩
    · exact .inr ⟨_, _, _, _, rfl⟩
  · obtain ⟨none, h⟩ := create_inv run
    exact .inl ((h a fun e => by rw [← e, at_a] at none; cases none).trans at_a)
  · obtain ⟨σ, o, hs, hm, hr, ha⟩ := call_inv run
    by_cases e : r.address = a
    · obtain ⟨r⟩ := r
      cases e
      rw [at_a] at hs
      cases hs
      exact .inr ⟨entry, ctx, rfl, σ, o, rfl, hm, hr, by rw [ha]; exact if_pos rfl⟩
    · exact .inl (by rw [ha]; exact (if_neg (Ne.symm e)).trans at_a)

/-- One transaction leaves a beacon's implementation, or is its owner's `upgradeTo`. -/
theorem beacon_step {w w' : World code} {op : Operation code} (x : External op) (run : op.run w = .ok w')
    {b : Address} {s : Storage BeaconModel} (at_b : w.accounts b = some ⟨.beacon, s⟩) :
    ∃ s' : Storage BeaconModel, w'.accounts b = some ⟨.beacon, s'⟩ ∧
      (implementationOf s' = implementationOf s ∨
        ∃ a ctx, op = .call .beacon ⟨b⟩ (beaconEntry (.upgradeTo a)) ctx ∧ ctx.sender.1 = ownerOf s ∧
          implementationOf s' = a) := by
  rcases step_inv (k := .beacon) x run at_b with h | ⟨entry, ctx, rfl, σ, o, rfl, hm, hr, h⟩
  · exact ⟨s, h, .inl rfl⟩
  · cases x with | callBeacon r c ctx =>
    refine ⟨_, h, ?_⟩
    rcases beacon_call hr with h | ⟨a, rfl, h, h'⟩
    · exact .inl h
    · exact .inr ⟨a, ctx, rfl, hm ▸ h, h'⟩

/-- One transaction leaves a proxy's beacon. -/
theorem proxy_step {w w' : World code} {op : Operation code} (x : External op) (run : op.run w = .ok w')
    {p : Address} {s : Storage ProxyModel} (at_p : w.accounts p = some ⟨.proxy, s⟩) :
    ∃ s' : Storage ProxyModel, w'.accounts p = some ⟨.proxy, s'⟩ ∧ beaconOf s' = beaconOf s := by
  rcases step_inv (k := .proxy) x run at_p with h | ⟨entry, ctx, rfl, σ, o, rfl, _, hr, h⟩
  · exact ⟨s, h, rfl⟩
  · cases x with | callProxy r c ctx =>
    refine ⟨_, h, ?_⟩
    cases c with
    | proxyBeacon => exact frame (locs := []) (by decide +kernel) hr rfl (by decide)
    | proxyImplementation => exact congrArg beaconOf (proxyImplementation_keeps hr)

/-- An unpaid frame that keeps the ledger commits. -/
theorem free_call {w : World code} {k : Kind} {α : Type} {a : Address} {st : Storage (code k)} {entry : Entry (code k) α}
    {sender : Address} {ext} {v : α} (contract : w.isLibrary k = false) (at_a : w.accounts a = some ⟨k, st⟩)
    (run : ∀ σ : State (code k) [], σ.storage = st → σ.net = [] → σ.tx.ext = ext →
      ∃ o, entry.body.run σ = .ok o ∧ entry.result o.st = .ok v ∧ o.st.net = []) :
    ∃ w', w.call (⟨a⟩ : Handle k) entry { sender, ext } = .ok (w', v) := by
  have fund : PrimTy.uint.ofInt? ((w.funds a).1 + if sender = a then 0 else (PrimTy.dflt .uint : Word).1) =
      some (w.funds a) := by
    have z : (if sender = a then 0 else (PrimTy.dflt .uint : Word).1) = 0 := by split <;> rfl
    rw [z, Int.add_zero]; exact Decide.uint_ofInt?_ival _
  have en : ∃ σ : State (code k) [], w.enter a { sender, ext } st entry.payable = .ok σ ∧ σ.storage = st ∧
      σ.net = [] ∧ σ.tx.ext = ext := by
    unfold World.enter
    rw [if_neg, if_neg]
    · change ∃ σ, (TRes.ofOpt (PrimTy.uint.ofInt? ((w.funds a).1 + if sender = a then 0 else
        (PrimTy.dflt .uint : Word).1))).bind _ = .ok σ ∧ _
      rw [fund]
      exact ⟨_, rfl, rfl, if_pos (.inr rfl), rfl⟩
    · intro h; rw [Bool.and_eq_true] at h; exact absurd h.2 Bool.false_ne_true
    · exact Int.not_lt.mpr (PrimTy.uint_nonneg _)
  obtain ⟨σ, en, hs, hn, hx⟩ := en
  obtain ⟨o, hr, hv, hn⟩ := run σ hs hn hx
  unfold World.call World.callFrame
  rw [contract, storage_of at_a]
  simp only [Context.isStatic, Bool.false_and, Bool.or_false, Bool.false_eq_true, if_false, TRes.ofOpt, bind, Except.bind,
    en, hr, World.finish, hn, settle, settle.go, pure, Except.pure, hv]
  exact ⟨_, rfl⟩

/-- The beacon's answer: what its own `implementation()` returns in `w`. -/
noncomputable def answer (w : World code) (b asker : Address) : List (Semantics.ExtKey × Semantics.ExtResult) :=
  match w.call (⟨b⟩ : Handle Kind.beacon) ask { sender := asker } with
  | .ok (_, v) => [(⟨b.1, "implementation", []⟩, .ok [v])]
  | .error _ => []

/-- The answer is the implementation stored. -/
theorem answer_eq {w : World code} {b asker : Address} {s : Storage BeaconModel}
    (contract : w.isLibrary .beacon = false) (at_b : w.accounts b = some ⟨.beacon, s⟩) :
    answer w b asker = [(⟨b.1, "implementation", []⟩, .ok [implementationOf s])] := by
  obtain ⟨w', h⟩ := free_call (k := .beacon) (entry := ask) (sender := asker) (ext := []) (v := implementationOf s) contract at_b
    fun σ hs hn _ => by
      obtain ⟨o, hr, hv, hn'⟩ := run_implementation σ
      exact ⟨o, hr, by rw [← hs, ← hv]; rfl, hn'.trans hn⟩
  unfold answer; rw [h]

/-- A proxy resolves to the implementation its beacon names now. -/
theorem resolves {w : World code} {p b sender : Address} {sp : Storage ProxyModel} {sb : Storage BeaconModel}
    (contracts : ∀ k, w.isLibrary k = false) (at_p : w.accounts p = some ⟨.proxy, sp⟩)
    (at_b : w.accounts b = some ⟨.beacon, sb⟩) (attached : beaconOf sp = b.1) (nz : b.1.1 ≠ 0) :
    ∃ w', w.call (⟨p⟩ : Handle Kind.proxy) resolve { sender, ext := answer w b p } =
      .ok (w', implementationOf sb) := by
  refine free_call (contracts _) at_p fun σ hs hn hx => ?_
  rw [answer_eq (contracts _) at_b, ← attached, ← hs] at hx
  obtain ⟨o, hr, hv, _, hn', _⟩ := run_resolve σ (implementationOf sb) [] (by rw [hs, attached]; exact nz) hx
  exact ⟨o, hr, congrArg Except.ok hv, hn'.trans hn⟩

/-- Any two proxies of one beacon, called by anyone, resolve to one implementation: the beacon's. -/
theorem same_implementation {w : World code} {p q b s₁ s₂ : Address} {sp sq : Storage ProxyModel}
    {sb : Storage BeaconModel} (contracts : ∀ k, w.isLibrary k = false)
    (at_p : w.accounts p = some ⟨.proxy, sp⟩) (at_q : w.accounts q = some ⟨.proxy, sq⟩)
    (at_b : w.accounts b = some ⟨.beacon, sb⟩) (hp : beaconOf sp = b.1) (hq : beaconOf sq = b.1)
    (nz : b.1.1 ≠ 0) :
    ∃ v w₁ w₂, v = implementationOf sb ∧
      w.call (⟨p⟩ : Handle Kind.proxy) resolve { sender := s₁, ext := answer w b p } = .ok (w₁, v) ∧
      w.call (⟨q⟩ : Handle Kind.proxy) resolve { sender := s₂, ext := answer w b q } = .ok (w₂, v) :=
  let ⟨w₁, h₁⟩ := resolves contracts at_p at_b hp nz
  let ⟨w₂, h₂⟩ := resolves contracts at_q at_b hq nz
  ⟨_, w₁, w₂, rfl, h₁, h₂⟩

/-- **Only the owner changes the implementation, and no proxy changes its beacon**, over every step
of the chain (a commit, a rollback, time passing) made of `External` transactions. -/
theorem only_owner_upgrades {w w' : World code} (step : Step (fun _ op => External op) w w') :
    (∀ (b : Address) (s : Storage BeaconModel), w.accounts b = some ⟨.beacon, s⟩ →
      ∃ s' : Storage BeaconModel, w'.accounts b = some ⟨.beacon, s'⟩ ∧
        (implementationOf s' = implementationOf s ∨ ∃ a ctx, ctx.sender.1 = ownerOf s ∧ implementationOf s' = a ∧
          (Operation.call .beacon ⟨b⟩ (beaconEntry (.upgradeTo a)) ctx).run w = .ok w')) ∧
    (∀ (p : Address) (s : Storage ProxyModel), w.accounts p = some ⟨.proxy, s⟩ →
      ∃ s' : Storage ProxyModel, w'.accounts p = some ⟨.proxy, s'⟩ ∧ beaconOf s' = beaconOf s) := by
  cases step with
  | commit x run =>
    refine ⟨fun b s h => ?_, fun p s h => proxy_step x run h⟩
    obtain ⟨s', h', e | ⟨a, ctx, rfl, e, e'⟩⟩ := beacon_step x run h
    · exact ⟨s', h', .inl e⟩
    · exact ⟨s', h', .inr ⟨a, ctx, e, e', run⟩⟩
  | rollback => exact ⟨fun _ s h => ⟨s, h, .inl rfl⟩, fun _ s h => ⟨s, h, rfl⟩⟩
  | wait => exact ⟨fun _ s h => ⟨s, h, .inl rfl⟩, fun _ s h => ⟨s, h, rfl⟩⟩

/-- info: 'Solidity.Examples.Stress.UpgradeableBeacon.same_implementation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms same_implementation
/-- info: 'Solidity.Examples.Stress.UpgradeableBeacon.only_owner_upgrades' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms only_owner_upgrades
end Solidity.Examples.Stress.UpgradeableBeacon
