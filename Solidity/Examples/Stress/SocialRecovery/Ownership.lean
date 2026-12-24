import Solidity.Examples.Stress.SocialRecovery.Facts
import Solidity.Examples.Stress.SocialRecovery.Reverts
import Solidity.Calculus.Sum.Syntax

/-!
# Who changes the owner

`ownership`: over any sequence of calls of the functions that are read, the owner changes only in a
call by the owner, or in `finalizeRecovery` after a quorum of distinct guardians approved this
candidate in this recovery and the delay passed since.  It is a statement on runs, since the calculus
speaks of one call and has no set of guardians to count: `fact` carries a proved box formula to a
run, and `Counted` is the invariant over the calls.

What it leaves out: `execute`, which the import refuses (it writes no storage itself, and calls that
come back from its target would be calls of the sequence, but neither is proved); the constructor, so
the start is any storage without approvals or a date, and the delay may be 0.  The delay is
`delay` when the recovery is finalized; that it is immutable is not used.
-/

namespace Solidity.Examples.Stress.SocialRecovery

open MappingSum
open scoped Scoped

/-! ## From a proved formula to a run -/

/-- **A box formula at a run**: its postcondition holds after the run of the same call that
`sumCall` writes, at values `e` of its free names. -/
theorem fact {C : Contract} {Γ Γ' ps Γf : Ctx} {σ : State C Γ} (e : TEnv C σ.H Γ') {f : Name}
    {args : Args C Γ ps} {args' : Args C Γ' ps} {body : Prog C ([] ++ ps) Γf} {φ : Fml C Γ'}
    (ha : args'.evalT (σ.withEnv e) = args.evalT σ)
    (h : holds (σ.withEnv e) (.modal .box (.cons (.call f args' .none body) .nil) .nil φ))
    {o} (hr : Prog.run σ (.cons (.call f args (.rets .nil) body) .nil) = .ok o) :
    holds (o.st.withEnv (TEnv.wk o.ext Γ' e)) φ := by
  have hr' : Prog.run (σ.withEnv e) (.cons (.call f args' .none body) .nil) =
      .ok ⟨o.st.withEnv (TEnv.wk o.ext Γ' e), o.ext⟩ := by
    change TRun.seq (TRun.call args (.rets .nil) _ body.runR) (Prog.runR .nil) σ = _ at hr
    change TRun.seq (TRun.call args' .none _ body.runR) (Prog.runR .nil) (σ.withEnv e) = _
    unfold TRun.seq at hr ⊢
    rw [TRun.call_eq] at hr ⊢
    rw [ha]
    revert hr
    cases args.evalT σ with
    | error => exact nofun
    | ok a =>
      dsimp only [bind, Except.bind]
      rw [TRun.callFrom_eq, TRun.callFrom_eq]
      have e₁ : body.runR (CallRet.rets (Γ := Γ) .nil |>.enterT (σ.withEnv a)).st =
        body.runR (σ.withEnv a) := rfl
      have e₂ : body.runR (CallRet.none (Γ := Γ').enterT ((σ.withEnv e).withEnv a)).st =
        body.runR (σ.withEnv a) := rfl
      rw [e₁, e₂]
      cases body.runR (σ.withEnv a) with
      | error => exact nofun
      | ok o₁ => intro hr; cases hr; rfl
  unfold holds Prog.runFrames at h
  rw [hr'] at h
  exact h.1

/-! ## Reading the wallet's storage -/

abbrev Store := Storage SocialRecovery

/-- The word at a reference, of any word type (`MappingSum.readWord` is for `uint` alone). -/
noncomputable def word (s : Store) {p : PrimTy} (r : SRef SocialRecovery (.prim p)) : p.Denote :=
  s.obs.word (.ref r)
section
variable (s : Store)
noncomputable def owner : Word := word s (.ofRoot "owner" rfl)
noncomputable def threshold : Word := word s (.ofRoot "threshold" rfl)
noncomputable def delay : Word := word s (.ofRoot "delay" rfl)
noncomputable def round : Word := word s (.ofRoot "round" rfl)
noncomputable def proposed : Word :=
  word s ((SRef.ofRoot "recovery" rfl).field (f := "proposedOwner") rfl)
noncomputable def approvals : Word :=
  word s ((SRef.ofRoot "recovery" rfl).field (f := "approvals") rfl)
noncomputable def readyAt : Word := word s ((SRef.ofRoot "recovery" rfl).field (f := "readyAt") rfl)
/-- `a` is a guardian who has approved in the current round. -/
def Supports (a : Word) : Prop :=
  word (p := .bool) s ((SRef.ofRoot "isGuardian" rfl).index .map a) = true ∧
    word (p := .bool) s (((SRef.ofRoot "hasApproved" rfl).index .map (round s)).index .map a) = true
end

/-! ## Runs of the external functions -/

/-- The functions that are read, but for the views; `execute` is not (`refused`). -/
inductive Entry
  | transferOwnership | addGuardian | removeGuardian | setThreshold | proposeRecovery
  | approveRecovery | cancelRecovery | finalizeRecovery | receive

/-- The call, its arguments free locals. -/
def Entry.call : Entry → (Γ : Ctx) × Prog SocialRecovery Γ Γ
  | .transferOwnership => ⟨_, sumCall[SocialRecovery]{ transferOwnership }⟩
  | .addGuardian => ⟨_, sumCall[SocialRecovery]{ addGuardian }⟩
  | .removeGuardian => ⟨_, sumCall[SocialRecovery]{ removeGuardian }⟩
  | .setThreshold => ⟨_, sumCall[SocialRecovery]{ setThreshold }⟩
  | .proposeRecovery => ⟨_, sumCall[SocialRecovery]{ proposeRecovery }⟩
  | .approveRecovery => ⟨_, sumCall[SocialRecovery]{ approveRecovery }⟩
  | .cancelRecovery => ⟨_, sumCall[SocialRecovery]{ cancelRecovery }⟩
  | .finalizeRecovery => ⟨_, sumCall[SocialRecovery]{ finalizeRecovery }⟩
  | .receive => ⟨_, sumCall[SocialRecovery]{ receive }⟩

/-- `e` is called on the storage `s` with some arguments, by `who` at `time`, and returns with `t`. -/
def Returns (e : Entry) (s : Store) (who time : Word) (t : Store) : Prop :=
  ∃ (σ : State SocialRecovery e.call.1) (o : _), Prog.run σ e.call.2 = .ok o ∧ σ.storage = s ∧
    σ.tx.msgSender = who ∧ σ.tx.timestamp = time ∧ o.st.storage = t

/-! ## What a call did -/

/-- No approvals and no date. -/
def Ended (t : Store) : Prop := (approvals t).val = 0 ∧ (readyAt t).val = 0

/-- `who` approved at `time`, by proposing or after. -/
structure Approval (s : Store) (who time : Word) (t : Store) : Prop where
  owner : owner t = owner s
  threshold : threshold t = threshold s
  delay : delay t = delay s
  count : (approvals t).val = (approvals s).val + 1
  now : Supports t who
  fresh : ¬ Supports s who
  kept : ∀ a, Supports s a → Supports t a
  ready : readyAt t = readyAt s ∨
    approvals t = SocialRecovery.threshold t ∧ (readyAt t).val = time.val + (SocialRecovery.delay t).val

theorem sum_val {x a b : Word} (h : some x = binopT .add rfl a (some b)) :
    x.val = a.val + b.val := by
  change some x = (if h : PrimTy.uint.inRange (a.val + b.val) = true then some ⟨_, h⟩ else none) at h
  split at h <;> cases h
  rfl

theorem ended {t : Store} (h : some (approvals t) = some ⟨0, rfl⟩ ∧ some (readyAt t) = some ⟨0, rfl⟩) :
    Ended t := ⟨congrArg _ (Option.some.inj h.1), congrArg _ (Option.some.inj h.2)⟩

/-- An approving call, from its three facts. -/
local macro "approval " adds:ident keeps:ident fresh:ident : tactic => `(tactic| (
  intro ⟨σ, o, hr, hs, hw, ht, ho⟩; subst hs hw ht ho
  have ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := fact (σ := σ) (Γ' := List.replicate 8 (.val .uint))
    (approvals σ.storage, readyAt σ.storage, threshold σ.storage, delay σ.storage,
      owner σ.storage, σ.tx.msgSender, σ.tx.timestamp, σ.env.2) (.refl _)
    ($(adds).fmlValid (σ.withEnv ()) _ _ _ _ _ _ _ _ ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩) hr
  exact {
    owner := (Option.some.inj h₁).symm
    threshold := (Option.some.inj h₂).symm
    delay := (Option.some.inj h₃).symm
    count := sum_val h₄
    now := ⟨Option.some.inj h₅, Option.some.inj h₆⟩
    fresh := fun h => fact (σ := σ) (Γ' := [.val .uint]) σ.env.2 (.refl _)
      ($(fresh).fmlValid (σ.withEnv ()) _ (congrArg some h.2)) hr trivial
    kept := fun a h => by
      have h := fact (σ := σ) (Γ' := [.val .uint, .val .uint]) (a, σ.env.2) (.refl _)
        ($(keeps).fmlValid (σ.withEnv ()) _ a ⟨congrArg some h.1, congrArg some h.2⟩) hr
      exact ⟨Option.some.inj h.1, Option.some.inj h.2⟩
    ready := Classical.byContradiction fun hn => h₇ ⟨fun h => hn (.inl (Option.some.inj h).symm),
      fun h => hn (.inr ⟨Option.some.inj h.1, sum_val h.2⟩)⟩ }))

variable {s t : Store} {who time : Word}

theorem propose_run : Returns .proposeRecovery s who time t → Approval s who time t := by
  approval proposeRecovery_adds proposeRecovery_keeps proposeRecovery_again
theorem approve_run : Returns .approveRecovery s who time t → Approval s who time t := by
  approval approveRecovery_adds approveRecovery_keeps approveRecovery_again
/-- A proposal is made when there is no candidate, and names one. -/
theorem propose_names : Returns .proposeRecovery s who time t →
    (proposed s).val = 0 ∧ (proposed t).val ≠ 0 := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  refine ⟨Classical.byContradiction fun hn => ?_, fun h => ?_⟩
  · exact fact (σ := σ) (Γ' := [.val .uint]) σ.env.2 rfl (proposeRecovery_active.fmlValid
      (σ.withEnv ()) _ fun h => hn (congrArg _ (Option.some.inj h))) hr trivial
  · exact fact (σ := σ) (Γ' := [.val .uint]) σ.env.2 rfl (proposeRecovery_names.fmlValid
      (σ.withEnv ()) _ trivial) hr (congrArg some (Subtype.ext h))
theorem approve_names : Returns .approveRecovery s who time t →
    proposed t = proposed s ∧ (proposed s).val ≠ 0 := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  refine ⟨(Option.some.inj ?_).symm, fun h => ?_⟩
  · exact fact (σ := σ) (Γ' := [.val .uint, .val .uint]) (proposed σ.storage, σ.env.2) rfl
      (approveRecovery_names.fmlValid (σ.withEnv ()) _ _ rfl) hr
  · exact fact (σ := σ) (Γ' := [.val .uint]) σ.env.2 rfl (approveRecovery_none.fmlValid
      (σ.withEnv ()) _ (congrArg some (Subtype.ext h))) hr trivial

theorem transfer_run : Returns .transferOwnership s who time t → who = owner s ∧ Ended t := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  refine ⟨Classical.byContradiction fun hn => ?_, ended ?_⟩
  · exact fact (σ := σ) (Γ' := [.val .uint]) σ.env.2 rfl
      (transferOwnership_auth.fmlValid (σ.withEnv ()) _ fun h => hn (Option.some.inj h)) hr trivial
  · exact fact (σ := σ) (Γ' := [.val .uint]) σ.env.2 rfl
      (transferOwnership_ends.fmlValid (σ.withEnv ()) _ trivial) hr

theorem finalize_run : Returns .finalizeRecovery s who time t →
    owner t = proposed s ∧ (readyAt s).val ≠ 0 ∧ (readyAt s).val ≤ time.val ∧ Ended t := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  have ⟨h₁, h₂⟩ := fact (σ := σ) (Γ' := [.val .uint]) (proposed σ.storage, ()) rfl
    (finalizeRecovery_ends.fmlValid (σ.withEnv ()) _ rfl) hr
  refine ⟨(Option.some.inj h₁).symm, fun h => ?_, Int.not_lt.1 fun h => ?_, ended h₂⟩
  · exact fact (σ := σ) (Γ' := []) () rfl
      (finalizeRecovery_unscheduled.fmlValid (σ.withEnv ()) (congrArg some (Subtype.ext h))) hr trivial
  · exact fact (σ := σ) (Γ' := []) () rfl
      (finalizeRecovery_early.fmlValid (σ.withEnv ()) (congrArg some (decide_eq_true h))) hr trivial

theorem add_run : Returns .addGuardian s who time t → owner t = owner s ∧ Ended t := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  have ⟨h₁, h₂⟩ := fact (σ := σ) (Γ' := [.val .uint, .val .uint]) (owner σ.storage, σ.env.2) rfl
    (addGuardian_ends.fmlValid (σ.withEnv ()) _ _ rfl) hr
  exact ⟨(Option.some.inj h₁).symm, ended h₂⟩
theorem remove_run : Returns .removeGuardian s who time t → owner t = owner s ∧ Ended t := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  have ⟨h₁, h₂⟩ := fact (σ := σ) (Γ' := [.val .uint, .val .uint]) (owner σ.storage, σ.env.2) rfl
    (removeGuardian_ends.fmlValid (σ.withEnv ()) _ _ rfl) hr
  exact ⟨(Option.some.inj h₁).symm, ended h₂⟩
theorem set_run : Returns .setThreshold s who time t → owner t = owner s ∧ Ended t := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  have ⟨h₁, h₂⟩ := fact (σ := σ) (Γ' := [.val .uint, .val .uint]) (owner σ.storage, σ.env.2) rfl
    (setThreshold_ends.fmlValid (σ.withEnv ()) _ _ rfl) hr
  exact ⟨(Option.some.inj h₁).symm, ended h₂⟩
theorem cancel_run : Returns .cancelRecovery s who time t → owner t = owner s ∧ Ended t := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  have ⟨h₁, h₂⟩ := fact (σ := σ) (Γ' := [.val .uint]) (owner σ.storage, ()) rfl
    (cancelRecovery_ends.fmlValid (σ.withEnv ()) _ rfl) hr
  exact ⟨(Option.some.inj h₁).symm, ended h₂⟩
theorem receive_run : Returns .receive s who time t → t = s := by
  rintro ⟨σ, o, hr, rfl, rfl, rfl, rfl⟩
  cases hr; rfl

/-! ## The invariant, and who changes the owner -/

/-- A call that returned: the function, its caller and time, and the storage it left. -/
structure Call where
  entry : Entry
  who : Word
  time : Word
  after : Store

/-- The approvals of the recovery under way: the calls of `proposeRecovery` and `approveRecovery`
since the last call, the first in the list, of a function that ends a recovery. -/
def current : List Call → List Call
  | [] => []
  | c :: cs => match c.entry with
    | .proposeRecovery | .approveRecovery => c :: current cs
    | .receive => current cs
    | _ => []

/-- `c` was made by one who is a guardian in `s`, for the owner proposed in `s`. -/
def Call.Backs (c : Call) (s : Store) : Prop :=
  Supports s c.who ∧ proposed c.after = proposed s ∧ (proposed s).val ≠ 0

/-- `c` reached the threshold, and `delay` had passed since at `time`. -/
def Call.Decides (c : Call) (s : Store) (time : Word) : Prop :=
  approvals c.after = threshold s ∧ c.time.val + (delay s).val ≤ time.val

/-- **A quorum approved in time.**  The recovery under way has approvals by distinct guardians, for
the owner now proposed, at least one (the threshold is not assumed positive) and as many as the
threshold; and the delay has passed since the one of them that reached it. -/
structure Quorum (s : Store) (calls : List Call) (time : Word) : Prop where
  distinct : ((current calls).map Call.who).Nodup
  some : current calls ≠ []
  enough : (threshold s).val ≤ (current calls).length
  backs : ∀ c ∈ current calls, c.Backs s
  waited : ∃ c ∈ current calls, c.Decides s time

/-- What `approvals` and `readyAt` mean after `calls`. -/
structure Counted (s : Store) (calls : List Call) : Prop where
  distinct : ((current calls).map Call.who).Nodup
  count : ((current calls).length : Int) = (approvals s).val
  backs : ∀ c ∈ current calls, c.Backs s
  ready : (readyAt s).val ≠ 0 → 0 < (approvals s).val ∧ (threshold s).val ≤ (approvals s).val ∧
    ∃ c ∈ current calls, c.Decides s (readyAt s)

theorem Ended.counted {cs : List Call} (h : Ended t) (hc : current cs = []) : Counted t cs := by
  refine ⟨?_, ?_, ?_, fun hn => absurd h.2 hn⟩ <;> rw [hc]
  · exact .nil
  · exact h.1.symm
  · exact fun _ h => absurd h List.not_mem_nil

theorem Approval.counted {cs : List Call} {c : Call} (h : Approval s c.who c.time c.after)
    (hc : current (c :: cs) = c :: current cs) (hp : (proposed c.after).val ≠ 0)
    (hk : ∀ b ∈ current cs, proposed c.after = proposed s) (hs : Counted s cs) :
    Counted c.after (c :: cs) := by
  have hn := h.count
  have h₀ := hs.count
  have wait {r : Word} {b : Call} (hb : b.Decides s r) : b.Decides c.after r :=
    ⟨by rw [h.threshold]; exact hb.1, by rw [h.delay]; exact hb.2⟩
  refine ⟨?_, ?_, ?_, fun hr => ⟨by omega, ?_⟩⟩ <;> rw [hc]
  · refine List.nodup_cons.2 ⟨fun hm => ?_, hs.distinct⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.fresh (e ▸ (hs.backs b hb).1)
  · rw [h.count, ← hs.count]; rfl
  · intro b hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨h.now, rfl, hp⟩
    · exact ⟨h.kept _ (hs.backs b hm).1, (hs.backs b hm).2.1.trans (hk b hm).symm, hp⟩
  · rcases h.ready with e | ⟨e, e'⟩
    · obtain ⟨-, h₁, b, hm, h₂⟩ := hs.ready (e ▸ hr)
      exact ⟨by rw [h.threshold]; omega, b, .tail _ hm, e ▸ wait h₂⟩
    · exact ⟨Int.le_of_eq (congrArg _ e.symm), c, .head _, e, Int.le_of_eq e'.symm⟩

/-- Every call keeps the invariant. -/
theorem Counted.step {cs : List Call} (hs : Counted s cs) :
    (e : Entry) → Returns e s who time t → Counted t (⟨e, who, time, t⟩ :: cs)
  | .transferOwnership, h => (transfer_run h).2.counted rfl
  | .addGuardian, h => (add_run h).2.counted rfl
  | .removeGuardian, h => (remove_run h).2.counted rfl
  | .setThreshold, h => (set_run h).2.counted rfl
  | .proposeRecovery, h => (propose_run h).counted (c := ⟨_, who, time, t⟩) rfl (propose_names h).2
      (fun b hb => absurd (propose_names h).1 (hs.backs b hb).2.2) hs
  | .approveRecovery, h => (approve_run h).counted (c := ⟨_, who, time, t⟩) rfl
      (fun e => (approve_names h).2 (congrArg Subtype.val (approve_names h).1 ▸ e))
      (fun _ _ => (approve_names h).1) hs
  | .cancelRecovery, h => (cancel_run h).2.counted rfl
  | .finalizeRecovery, h => (finalize_run h).2.2.2.counted rfl
  | .receive, h => by cases receive_run h; exact ⟨hs.distinct, hs.count, hs.backs, hs.ready⟩

/-- The storages `calls`, the last first, lead to from one with no approvals and no date.  The
constructor leaves such a storage; that is assumed, as the import refuses the constructor
(`Lifetime.Reachable` starts from a constructor that ran). -/
inductive Reached : Store → List Call → Prop
  | start {s : Store} (h : Ended s) : Reached s []
  | call {s t : Store} {who time : Word} {cs : List Call} (h : Reached s cs) (e : Entry)
      (r : Returns e s who time t) : Reached t (⟨e, who, time, t⟩ :: cs)

theorem Reached.counted {cs : List Call} (h : Reached s cs) : Counted s cs := by
  induction h with
  | start h => exact h.counted rfl
  | call _ e r ih => exact ih.step e r

/-- **The owner changes only by the owner's own call, or to the owner proposed by a quorum of
distinct guardians, after the delay.** -/
theorem ownership {cs : List Call} (h : Reached s cs) (e : Entry) (r : Returns e s who time t)
    (hn : owner t ≠ owner s) :
    (e = .transferOwnership ∧ who = owner s) ∨
      (e = .finalizeRecovery ∧ owner t = proposed s ∧ Quorum s cs time) := by
  cases e with
  | transferOwnership => exact .inl ⟨rfl, (transfer_run r).1⟩
  | finalizeRecovery =>
    obtain ⟨h₁, h₂, h₃, -⟩ := finalize_run r
    have hs := h.counted
    obtain ⟨h₄, h₅, c, hm, h₆, h₇⟩ := hs.ready h₂
    have hc := hs.count
    exact .inr ⟨rfl, h₁, hs.distinct, List.ne_nil_of_mem hm, by omega, hs.backs, c, hm, h₆,
      Int.le_trans h₇ h₃⟩
  | addGuardian => exact absurd (add_run r).1 hn
  | removeGuardian => exact absurd (remove_run r).1 hn
  | setThreshold => exact absurd (set_run r).1 hn
  | cancelRecovery => exact absurd (cancel_run r).1 hn
  | proposeRecovery => exact absurd (propose_run r).owner hn
  | approveRecovery => exact absurd (approve_run r).owner hn
  | receive => exact absurd (congrArg owner (receive_run r)) hn

/-! ## The recovery happens

Owner 1, guardians 2 and 3, threshold 2, delay 10: they propose and approve 7 at time 5. -/

/-- The wallet before the recovery. -/
def wallet : Store :=
  let guardian (a : Word) : SRef SocialRecovery (.prim .bool) :=
    (SRef.ofRoot "isGuardian" rfl).index .map a
  let word (f : Name) (h : SocialRecovery.rootType f = some (.prim .uint)) (v : Word) (s : Store) :=
    s.save (.ofRoot f h) (.prim v)
  (word "owner" rfl ⟨1, rfl⟩ (Storage.init _) >>= word "threshold" rfl ⟨2, rfl⟩ >>=
    word "guardianCount" rfl ⟨2, rfl⟩ >>= word "delay" rfl ⟨10, rfl⟩ >>=
    (·.save (guardian ⟨2, rfl⟩) (.prim true)) >>=
    (·.save (guardian ⟨3, rfl⟩) (.prim true))).getD (Storage.init _)
/-- The storage after `e`, if it returns. -/
def play (e : Entry) (args : Store → TEnv SocialRecovery [] e.call.1) (who time : Word) (s : Store) :
    Option Store :=
  let σ : State SocialRecovery e.call.1 :=
    { storage := s, H := [], heap := Heap.empty, env := args s,
      tx := { msgSender := who, timestamp := time } }
  match Prog.run σ e.call.2 with
  | .ok o => some o.st.storage
  | .error _ => none
/-- The owner after `finalizeRecovery` at `time`. -/
def recovered (time : Word) : Option Int := do
  let s ← play .proposeRecovery (fun s => (s, ⟨7, rfl⟩, ())) ⟨2, rfl⟩ ⟨5, rfl⟩ wallet
  let s ← play .approveRecovery (fun s => (s, ⟨7, rfl⟩, ())) ⟨3, rfl⟩ ⟨5, rfl⟩ s
  let s ← play .finalizeRecovery (fun s => (s, ())) ⟨4, rfl⟩ time s
  pure (readWord s (.ofRoot "owner" rfl))
theorem recovered_in_time : recovered ⟨15, rfl⟩ = some 7 ∧ recovered ⟨14, rfl⟩ = none := by
  decide +kernel

end Solidity.Examples.Stress.SocialRecovery
