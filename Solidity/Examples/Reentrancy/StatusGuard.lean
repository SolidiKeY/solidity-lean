import Solidity.Examples.Reentrancy.NoLock
import Solidity.Calculus.Close
import Solidity.Calculus.Closers
import Solidity.Calculus.CallbackDerive
import Solidity.Theory.CallerModel.Static
import Solidity.Calculus.Lifetime

/-!
# A one-time release guarded by its status instead of a lock

An escrow holds one `amount` for a `receiver`.  `release()` pays it to the
receiver, `refund()` pays it back to the payer; each requires the status `Open`,
sets a final one and counts the payment in `payments`.  The claim (`onceF`) is
that an open escrow that has paid nothing ends with `payments <= 1`.  There is no
lock.

* `Late` pays first and sets the status after.  The claim is **false** when the
  callee may call the contract's own entries: `release()` re-enters `refund()`,
  and both pay (`Late.double_payment`, `Late.once_not_nonReentrant`).
* `Early` sets the status and counts first and pays last.  The claim holds
  against every callee that keeps `settled`, closed with one payment counted
  (`Early.once_any`), and, assuming no invariant, against the contract's own
  entries (`Early.once_own`).  In both cases the escrow ends closed, so either
  function only reverts afterwards: no second payment follows
  (`Early.no_second_payment`).  Under its own entries a run is the one without
  callbacks (`Early.own_run`), so the callee adds no payment to the ledger.  The
  any-caller model leaves the ledger free during the callback: there the claim is
  about what the contract counts, not about the ledger.
* `settled` is a condition on the call, not on every state of the escrow: it is
  false before the payment.  `Early` owes it when it pays, and its own functions
  keep it, since they revert (`Early.keeps_settled`).  Bounding the counter alone is **not enough**: a callee
  may keep `counted` and reopen the escrow, which then pays again with
  `payments` still at most one (`Early.counted_reopens`).
* The status is what turns the callee away: wherever `Early` pays, a callback
  into either function reverts (`Early.callback_reverts`).
* With `status != Open` read as the lock being held, `Early` satisfies
  `Reentry.Guards` (`Early.guards`).  So does `Late` (`Late.guards`): `Guards`
  speaks of a held lock only, and `Late` pays before its status is set
  (`Late.not_held_at_payment`).
* Under the any-caller model with no invariant the claim is **false** for `Early`
  too (`Early.once_not_any`): such a callee may write `payments` itself.

`status_guard` collects these claims.
-/

namespace Solidity.Examples.Reentrancy.StatusGuard

open Semantics
open scoped Scoped

/-- The escrow: the amount held, whom it is for, who paid it in, its status
and the number of payments made. -/
def Escrow : Contract := contract!{
  enum Status { Open, Released, Refunded }
  uint amount; address receiver; address payer; Status status; uint payments; }

local instance : InContract := ⟨Escrow⟩

/-- The external functions. -/
inductive Entry where
  | release
  | refund
deriving DecidableEq

/-! ## The two versions -/

/-- `release()`, the status set after the payment. -/
def Late.release : Prog Escrow [] [] :=
  sol{ require(status == Status.Open); payable(receiver).transfer(amount);
    status = Status.Released; payments += 1; }

/-- `refund()`, the status set after the payment. -/
def Late.refund : Prog Escrow [] [] :=
  sol{ require(status == Status.Open); payable(payer).transfer(amount);
    status = Status.Refunded; payments += 1; }

/-- `release()`, the status set before the payment. -/
def Early.release : Prog Escrow [] [] :=
  sol{ require(status == Status.Open); status = Status.Released; payments += 1;
    payable(receiver).transfer(amount); }

/-- `refund()`, the status set before the payment. -/
def Early.refund : Prog Escrow [] [] :=
  sol{ require(status == Status.Open); status = Status.Refunded; payments += 1;
    payable(payer).transfer(amount); }

/-- The late version's functions. -/
def Late.body : Entry → Prog Escrow [] []
  | .release => Late.release
  | .refund => Late.refund

/-- The early version's functions. -/
def Early.body : Entry → Prog Escrow [] []
  | .release => Early.release
  | .refund => Early.refund

/-- The status is no longer `Open`. -/
def closed (st : Storage Escrow) : Prop :=
  holds ({ storage := st, H := [], heap := Heap.empty, env := () } : State Escrow [])
    dl!{ status != Status.Open }

/-- Re-entrant callers of the given bodies.  With `asLock := false` neither entry
is marked guarded, so the model does not assume that the status keeps the callee
out: it may call either at any time.  With `asLock := true` both are, `status != Open` being the lock. -/
def callers (body : Entry → Prog Escrow [] []) (asLock : Bool) : Reentry Escrow where
  Entry := Entry
  body := body
  guarded := fun _ => asLock
  held := closed

/-- The escrow is closed and has counted one payment: what `Early` owes when it
pays, and what a callee must keep.  False of an unpaid escrow. -/
def settled : Invariant Escrow :=
  ⟨dl!{ status != Status.Open ∧ payments == 1 }, rfl⟩

/-- The counter alone: at most one payment, and none while the status is `Open`.
Too weak for `Early` (`Early.counted_reopens`). -/
def counted : Invariant Escrow :=
  ⟨dl!{ payments <= 1 ∧ (status == Status.Open → payments == 0) }, rfl⟩

/-! ## The claims -/

/-- Open, nothing paid. -/
def unpaid : Fml Escrow [] := dl!{ status == Status.Open ∧ payments == 0 }

/-- **At most one payment**: `status == Open ∧ payments == 0 → [ P ] payments <= 1`. -/
def onceF (P : Prog Escrow [] []) : Fml Escrow [] :=
  .imp unpaid (.modal .box P .nil dl!{ payments <= 1 })

/-- `P` settles an unpaid escrow: `status == Open ∧ payments == 0 → [ P ] settled`. -/
def settlesF (P : Prog Escrow [] []) : Fml Escrow [] :=
  .imp unpaid (.modal .box P .nil settled.fml)

/-! ## The status turns every entry away -/

/-- Every body starts with `require(status == Status.Open);`, so **once the
status is not `Open`, either function reverts**: that is its only outcome, with
callbacks and from any frame. -/
theorem body_reverts {body : Entry → Prog Escrow [] []} (hb : body = Late.body ∨ body = Early.body)
    {J : StateInv Escrow} {f : Entry} {σ : State Escrow []} {o : COut Escrow σ.H []}
    (h : closed σ.storage) : ExecP J σ (body f) o ↔ o = .halt .revert := by
  -- a first statement that calls nobody back and halts, halts the body
  have head {Γ : Ctx} {s : Stmt Escrow [] Γ} {P : Prog Escrow Γ []}
      (hs : s.callsBack J.pay = false) (hf : s.forksIn J.pay = false)
      (hr : s.run σ = .error .revert) : ExecP J σ (.cons s P) o ↔ o = .halt .revert := by
    constructor
    · intro h
      cases h with
      | cons h₁ _ | halt h₁ | violated h₁ =>
        have e := h₁.eq_run hs
        rw [hr] at e
        cases e <;> rfl
    · rintro rfl
      have := ExecS.det (J := J) (σ := σ) hf
      rw [hr] at this
      exact .halt this
  obtain ⟨st, H, heap, env, net, sb, tx⟩ := σ
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨⟨⟨n, hn⟩⟩, rest⟩⟩⟩⟩ := st
  rcases n with (_ | n) | n
  · exact absurd h (by with_unfolding_all exact fun h => h rfl)
  all_goals
    rcases hb with rfl | rfl <;> cases f <;>
      exact head rfl rfl (by with_unfolding_all exact rfl)

/-- **The lock judgment** for either version, both functions marked guarded and
`status != Open` being the lock. -/
theorem guards {body : Entry → Prog Escrow [] []} (hb : body = Late.body ∨ body = Early.body)
    (J : StateInv Escrow) : (callers body true).Guards J := by
  rintro f - g g' hh ⟨tx, o, -, -, hr, -⟩
  exact nomatch (body_reverts hb (σ := Reentry.frame g tx) hh).1 hr

/-- **`Early` satisfies `Reentry.Guards`**, both functions marked guarded and
the status being the lock. -/
theorem Early.guards (J : StateInv Escrow) : (callers Early.body true).Guards J :=
  StatusGuard.guards (.inr rfl) J

/-- So does `Late`: `Guards` says nothing of a call made before the status is
set, so it is not what tells the versions apart. -/
theorem Late.guards (J : StateInv Escrow) : (callers Late.body true).Guards J :=
  StatusGuard.guards (.inl rfl) J

/-- `release()`'s effects close the status. -/
theorem release_effects : ⊨ᶠ dl!{
    [ require(status == Status.Open); status = Status.Released; payments += 1; ]
      status != Status.Open } := by
  sol_symex
  sol_close

/-- `refund()`'s effects close the status. -/
theorem refund_effects : ⊨ᶠ dl!{
    [ require(status == Status.Open); status = Status.Refunded; payments += 1; ]
      status != Status.Open } := by
  sol_symex
  sol_close

/-- Past the check alone, the status is still `Open`. -/
theorem require_open : ⊨ᶠ dl!{
    [ require(status == Status.Open); ] ¬ (status != Status.Open) } := by
  sol_symex
  sol_close

/-- Wherever `Early` pays, the status is not `Open`. -/
theorem Early.held_at_payment {Q : Storage Escrow → Prop} (hQ : ∀ st, closed st → Q st)
    (f : Entry) (σ : State Escrow []) : Prog.LockedAt Q σ (Early.body f) := by
  cases f <;>
  · refine ⟨nofun, fun o₁ h₁ => ⟨nofun, fun o₂ h₂ => ⟨nofun, fun o₃ h₃ =>
      ⟨fun _ => hQ _ ?_, fun _ _ => trivial⟩⟩⟩⟩
    have run {s₁ s₂ s₃} (h₁ : Stmt.run σ s₁ = .ok o₁) (h₂ : Stmt.run o₁.st s₂ = .ok o₂)
        (h₃ : Stmt.run o₂.st s₃ = .ok o₃) :
        Prog.run σ (.cons s₁ (.cons s₂ (.cons s₃ .nil))) =
          .ok ⟨o₃.st, o₁.ext.trans (o₂.ext.trans o₃.ext)⟩ := by
      rw [Prog.run_cons_ok h₁, Prog.run_cons_ok h₂, Prog.run_cons_ok h₃]; rfl
    first
    | exact Lifetime.post_of_fml_box (release_effects σ) (run h₁ h₂ h₃)
    | exact Lifetime.post_of_fml_box (refund_effects σ) (run h₁ h₂ h₃)

/-- Wherever `Late` pays, the status is still `Open`: its lock is not held. -/
theorem Late.not_held_at_payment (f : Entry) (σ : State Escrow []) :
    Prog.LockedAt (fun st => ¬ closed st) σ (Late.body f) := by
  cases f <;>
  exact ⟨nofun, fun o₁ h₁ => ⟨fun _ => Lifetime.post_of_fml_box (require_open σ)
      (o := o₁) (by rw [Prog.run_cons_ok h₁]; rfl),
    fun _ _ => ⟨nofun, fun _ _ => ⟨nofun, fun _ _ => trivial⟩⟩⟩⟩

/-- **The status does the work of a lock**: wherever `Early.release()` or
`Early.refund()` pays, a callback into either function, from any frame over the
storage at that point, reverts and does nothing else. -/
theorem Early.callback_reverts (J : StateInv Escrow) (caller f : Entry) (σ : State Escrow []) :
    Prog.LockedAt (fun st => ∀ g : State Escrow [], g.storage = st → ∀ o,
      ExecP J g (Early.body f) o ↔ o = .halt .revert) σ (Early.body caller) :=
  Early.held_at_payment (fun _ h _ hg _ => body_reverts (.inr rfl) (hg ▸ h)) caller σ

/-- Re-entrant callers of `Early` change nothing once the status is not `Open`,
though neither function is marked guarded. -/
theorem Early.inertAt (J : StateInv Escrow) :
    (CallerModel.nonReentrant (callers Early.body false)).InertAt J closed := by
  intro Γ σ st nt sb hh h
  have h' := (Reentry.reachAny_iff (R := callers Early.body true) (g := σ.withEnv (Δ := []) ())
    (Early.guards J) (fun _ hf => Bool.noConfusion hf) hh).1
      (Reentry.Reach.toAny (R := callers Early.body false) h)
  exact Reentry.inertAt (R := callers Early.body true) (fun _ => rfl) σ st nt sb hh h'

/-! ## `Early`: at most one payment -/

/-- `release()` settles an unpaid escrow (the calculus with callbacks). -/
theorem Early.release_settles : ValidC settled (settlesF Early.release) := by
  unfold settlesF unpaid settled Early.release
  sol_prove

/-- `refund()` settles an unpaid escrow. -/
theorem Early.refund_settles : ValidC settled (settlesF Early.refund) := by
  unfold settlesF unpaid settled Early.refund
  sol_prove

/-- **Either function settles an unpaid escrow**, against every callee that keeps
`settled`. -/
theorem Early.settles_any (f : Entry) :
    ValidM .any (.withCallback settled) (settlesF (Early.body f)) := by
  cases f
  · exact validM_any.2 Early.release_settles
  · exact validM_any.2 Early.refund_settles

/-- **Either function settles an unpaid escrow, under the contract's own
entries**, with no invariant assumed of the callee and neither function marked
guarded: the status turns the callee away, so a run is one without callbacks. -/
theorem Early.settles_own (f : Entry) :
    ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top)
      (settlesF (Early.body f)) :=
  fun σ ha => holdsR_box_inert (I := .top) (Early.inertAt _)
    (fun _ => by simp only [Invariant.top, holds]) (by cases f <;> rfl)
    (Early.held_at_payment (fun _ h => h) f σ) (fun _ => Iff.rfl)
    (holds_of_holdsC_imp (validM_any.1 (Early.settles_any f) σ) rfl (by cases f <;> rfl) ha)

/-- `payments == 1 → payments <= 1`. -/
theorem one_le : ⊨ᶠ dl!{ payments == 1 → payments <= 1 } := by sol_close

/-- A body that settles an unpaid escrow makes at most one payment. -/
theorem once_of_settles {M : CallerModel Escrow} {I : Fml Escrow []} {pay : Bool}
    {P : Prog Escrow [] []} {σ : State Escrow []} (h : holdsR M I pay σ (settlesF P)) :
    holdsR M I pay σ (onceF P) :=
  fun ha o ho => COut.thenFM_mono (fun _ _ _ _ hA => hA) (fun τ hq => one_le τ hq.2) o (h ha o ho)

/-- **At most one payment counted, against every callee that keeps `settled`.**
The model leaves the ledger the callee returns unconstrained. -/
theorem Early.once_any (f : Entry) :
    ValidM .any (.withCallback settled) (onceF (Early.body f)) :=
  fun σ => once_of_settles (Early.settles_any f σ)

/-- **At most one payment, under the contract's own entries**, no invariant
assumed. -/
theorem Early.once_own (f : Entry) :
    ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top)
      (onceF (Early.body f)) :=
  fun σ => once_of_settles (Early.settles_own f σ)

/-- **Under the contract's own entries a run is the one without callbacks**, its
ledger included: the callee adds no payment. -/
theorem Early.own_run (f : Entry) {σ : State Escrow []} {c : COut Escrow σ.H []}
    (h : ExecPM (.nonReentrant (callers Early.body false)) (Invariant.top.fml.stateInv true) σ
      (Early.body f) c) : c = .ofRes (Prog.run σ (Early.body f)) :=
  ExecPM.eq_run_inert (Early.inertAt _) (fun _ => trivial) _ (by cases f <;> rfl)
    (Early.held_at_payment (fun _ h => h) f σ) h

/-- After a run that settles the escrow, either function only reverts. -/
theorem reverts_after {M : CallerModel Escrow} {I : Fml Escrow []} {pay : Bool}
    {P : Prog Escrow [] []} {σ : State Escrow []} (h : holdsR M I pay σ (settlesF P))
    (ha : holds σ unpaid) {o : Out Escrow σ.H []} (hr : ExecPM M (I.stateInv pay) σ P (.ok o))
    (J : StateInv Escrow) (g : Entry) (τ : State Escrow []) (hτ : τ.storage = o.st.storage)
    (c : COut Escrow τ.H []) : ExecP J τ (Early.body g) c ↔ c = .halt .revert :=
  body_reverts (.inr rfl) (hτ ▸ (h ha _ hr _ .nil).1)

/-- **No second payment**: once a function of `Early` has run on an unpaid escrow,
against a callee that keeps `settled` or one that calls the contract's own
entries, either function, from any state with the storage it left, only reverts. -/
theorem Early.no_second_payment (f g : Entry) (σ : State Escrow []) (ha : holds σ unpaid)
    (o : Out Escrow σ.H [])
    (hr : ExecPM .any (settled.fml.stateInv true) σ (Early.body f) (.ok o) ∨
      ExecPM (.nonReentrant (callers Early.body false)) (Invariant.top.fml.stateInv true) σ
        (Early.body f) (.ok o))
    (J : StateInv Escrow) (τ : State Escrow []) (hτ : τ.storage = o.st.storage)
    (c : COut Escrow τ.H []) : ExecP J τ (Early.body g) c ↔ c = .halt .revert :=
  hr.elim (fun hr => reverts_after (Early.settles_any f σ) ha hr J g τ hτ c)
    (fun hr => reverts_after (Early.settles_own f σ) ha hr J g τ hτ c)

/-- **The contract's own functions keep `settled`**: on a closed escrow they
revert, whatever a callee may do. -/
theorem Early.keeps_settled (f : Entry) : ValidM .any (.withCallback .top)
    (.imp settled.fml (.modal .box (Early.body f) .nil settled.fml)) := by
  intro σ ha o ho
  obtain rfl := (body_reverts (.inr rfl) ha.1).1 ho.toExecP
  exact ⟨trivial, nofun⟩

/-! ## The runs that pay twice -/

/-- An escrow of `5` for address `7`, paid in by address `8`, with the given
status and count. -/
def escrow (s n : Nat) : Storage Escrow :=
  .cons (.prim (uintOfNat 5)) (.cons (.prim (uintOfNat 7)) (.cons (.prim (uintOfNat 8))
    (.cons (.prim (uintOfNat s)) (.cons (.prim (uintOfNat n)) .nil))))

/-- Open, nothing paid, `10` in the contract's funds: its own `5` and `5` more. -/
def start : State Escrow [] :=
  { storage := escrow 0 0, H := [], heap := Heap.empty, env := (), selfBalance := uintOfNat 10 }

/-- Released, two payments counted, `5` paid to each of `7` and `8`, no funds left. -/
def paidTwice : State Escrow [] :=
  { start with
    storage := escrow 1 2, net := [(uintOfNat 7, -5), (uintOfNat 8, -5)],
    selfBalance := uintOfNat 0 }

/-- **`Late` pays twice.**  From `start`, `release()` pays the receiver, who calls
`refund()`: the status is still `Open`, so the payer is paid too; then both
bookings run. -/
theorem Late.double_payment (asLock : Bool) {J : StateInv Escrow} (hpay : J.pay = true)
    (h₀ : ∀ g : State Escrow [], g.storage = escrow 0 0 → J.holds g)
    (h₁ : ∀ g : State Escrow [], g.storage = escrow 2 1 → J.holds g) :
    ExecPM (.nonReentrant (callers Late.body asLock)) J start Late.release
      (.ok ⟨paidTwice, List.prefix_refl _⟩) := by
  -- the receiver's call to `refund()`, whose own callee does nothing
  have hrefund : ∃ c, ExecPM .any J (Reentry.frame (start.pay (uintOfNat 7) 5) {}) Late.refund c ∧
      c = .ok ⟨{ start with
        storage := escrow 2 1, net := paidTwice.net, selfBalance := uintOfNat 0 },
        List.prefix_refl _⟩ :=
    ⟨_, .cons (NoLock.execOfRun rfl rfl)
      (.cons (ExecSM.transferResume (M := .any) (st := escrow 0 0) (nt := paidTwice.net)
          (sb := uintOfNat 0) hpay rfl (h₀ _ rfl) (h₀ _ rfl) trivial)
        (.cons (NoLock.execOfRun rfl rfl) (.cons (NoLock.execOfRun rfl rfl) .nil))), rfl⟩
  obtain ⟨_, hrefund, rfl⟩ := hrefund
  have hrelease : ∃ c, ExecPM (.nonReentrant (callers Late.body asLock)) J start Late.release c ∧
      c = .ok ⟨paidTwice, List.prefix_refl _⟩ :=
    ⟨_, .cons (NoLock.execOfRun rfl rfl)
      (.cons (ExecSM.transferResume (st := escrow 2 1) (nt := paidTwice.net) (sb := uintOfNat 0)
          hpay rfl (h₀ _ rfl) (h₁ _ rfl)
          (.tail (.refl _) ⟨.refund,
            .inr fun h => absurd h (by with_unfolding_all exact fun h => h rfl),
            {}, _, rfl, rfl, hrefund.toExecP, rfl⟩))
        (.cons (NoLock.execOfRun rfl rfl) (.cons (NoLock.execOfRun rfl rfl) .nil))), rfl⟩
  obtain ⟨_, hrelease, rfl⟩ := hrelease
  exact hrelease

/-- **Refuted for `Late` when callees may call the contract's entries**,
with no invariant asked of them, and with `counted`; and even if the status is
taken for a lock (`asLock`). -/
theorem Late.once_not_nonReentrant (asLock : Bool) {I : Invariant Escrow}
    (hI : I = .top ∨ I = counted) :
    ¬ ValidM (.nonReentrant (callers Late.body asLock)) (.withCallback I)
      (onceF Late.release) := by
  intro h
  have H := h start (by with_unfolding_all exact ⟨rfl, rfl⟩) _
    (Late.double_payment asLock rfl
      (by rintro ⟨st, H, heap, env, net, sb, tx⟩ rfl
          rcases hI with rfl | rfl
          · exact trivial
          · with_unfolding_all exact ⟨rfl, fun _ => rfl⟩)
      (by rintro ⟨st, H, heap, env, net, sb, tx⟩ rfl
          rcases hI with rfl | rfl
          · exact trivial
          · with_unfolding_all exact ⟨rfl, nofun⟩))
  have H2 := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H2
  exact absurd H2 (by with_unfolding_all decide)

/-- **Refuted for `Early` under the any-caller model** when no invariant is asked
of the callee: called by `release()` from `start`, it leaves `payments` at `2`.
`Early.once_any` is the claim that holds there, against callees keeping `settled`. -/
theorem Early.once_not_any :
    ¬ ValidM .any (.withCallback .top) (onceF Early.release) := by
  intro h
  have H := h start (by with_unfolding_all exact ⟨rfl, rfl⟩) _
    (.cons (NoLock.execOfRun rfl rfl)
      (.cons (NoLock.execOfRun rfl rfl)
        (.cons (NoLock.execOfRun rfl rfl)
          (.cons (ExecSM.transferResume (st := escrow 1 2) (nt := []) (sb := uintOfNat 5) rfl rfl
              trivial trivial trivial) .nil))))
  have H2 := H _ ExecFM.nil
  simp only [COut.after, holdsR, holds] at H2
  exact absurd H2 (by with_unfolding_all decide)

/-- `start` after the receiver was paid its `5`, with the given status and count. -/
def paidReceiver (s n : Nat) : State Escrow [] :=
  { start with
    storage := escrow s n, net := [(uintOfNat 7, -5)], selfBalance := uintOfNat 5 }

/-- **Bounding the counter is not enough.**  Against a callee that keeps `counted`,
`Early.release()` from `start` may end open again with nothing counted, though
`5` went to the receiver; `refund()` then pays `5` to the payer too, and the
counter still says one. -/
theorem Early.counted_reopens :
    (∃ o, ExecPM .any (counted.fml.stateInv true) start Early.release (.ok o) ∧
      o.st = paidReceiver 0 0) ∧
    Prog.run (paidReceiver 0 0) Early.refund =
      .ok ⟨{ paidTwice with storage := escrow 2 1 }, List.prefix_refl _⟩ := by
  refine ⟨?_, rfl⟩
  have h : ∃ c, ExecPM .any (counted.fml.stateInv true) start Early.release c ∧
      c = .ok ⟨paidReceiver 0 0, List.prefix_refl _⟩ :=
    ⟨_, .cons (NoLock.execOfRun rfl rfl)
      (.cons (NoLock.execOfRun rfl rfl)
        (.cons (NoLock.execOfRun rfl rfl)
          (.cons (ExecSM.transferResume (M := .any) (st := escrow 0 0)
              (nt := (paidReceiver 0 0).net) (sb := uintOfNat 5) rfl rfl
              (by with_unfolding_all exact ⟨rfl, nofun⟩)
              (by with_unfolding_all exact ⟨rfl, fun _ => rfl⟩) trivial) .nil))), rfl⟩
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨_, h, rfl⟩

/-- `onceF Early.release` is not vacuous: `Early.release()` runs from `start`,
pays the receiver once and counts it. -/
theorem Early.release_pays :
    Prog.run start Early.release = .ok ⟨paidReceiver 1 1, List.prefix_refl _⟩ := rfl

/-- **The claims of the module header**: `Late` refuted under its own entries;
`Early` proved against callees that keep `settled` and under its own entries, with
no second payment after and, under its own entries, no run but the one without
callbacks; its functions keep `settled`, and `counted` would not do;
its callbacks revert; it satisfies `Reentry.Guards`, as does `Late`, which pays
while the lock is not held; and it is refuted under the any-caller model with no
invariant. -/
theorem status_guard :
    (∀ asLock, ¬ ValidM (.nonReentrant (callers Late.body asLock)) (.withCallback .top)
        (onceF Late.release)) ∧
    ((∀ f, ValidM .any (.withCallback settled) (onceF (Early.body f))) ∧
      (∀ f, ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top)
        (onceF (Early.body f))) ∧
      (∀ f g σ, holds σ unpaid → ∀ o : Out Escrow σ.H [],
        (ExecPM .any (settled.fml.stateInv true) σ (Early.body f) (.ok o) ∨
          ExecPM (.nonReentrant (callers Early.body false)) (Invariant.top.fml.stateInv true) σ
            (Early.body f) (.ok o)) →
        ∀ (J : StateInv Escrow) (τ : State Escrow []), τ.storage = o.st.storage → ∀ c,
          ExecP J τ (Early.body g) c ↔ c = .halt .revert) ∧
      (∀ f, ValidM .any (.withCallback .top)
        (.imp settled.fml (.modal .box (Early.body f) .nil settled.fml))) ∧
      (∀ f (σ : State Escrow []) c, ExecPM (.nonReentrant (callers Early.body false))
        (Invariant.top.fml.stateInv true) σ (Early.body f) c →
          c = .ofRes (Prog.run σ (Early.body f))) ∧
      (∃ o, ExecPM .any (counted.fml.stateInv true) start Early.release (.ok o) ∧
        o.st = paidReceiver 0 0) ∧
      Prog.run (paidReceiver 0 0) Early.refund =
        .ok ⟨{ paidTwice with storage := escrow 2 1 }, List.prefix_refl _⟩) ∧
    (∀ (J : StateInv Escrow) (caller f : Entry) (σ : State Escrow []),
      Prog.LockedAt (fun st => ∀ g : State Escrow [], g.storage = st → ∀ o,
        ExecP J g (Early.body f) o ↔ o = .halt .revert) σ (Early.body caller)) ∧
    ((∀ J, (callers Early.body true).Guards J) ∧ (∀ J, (callers Late.body true).Guards J) ∧
      ∀ f σ, Prog.LockedAt (fun st => ¬ closed st) σ (Late.body f)) ∧
    ¬ ValidM .any (.withCallback .top) (onceF Early.release) :=
  ⟨fun b => Late.once_not_nonReentrant b (.inl rfl),
    ⟨Early.once_any, Early.once_own, Early.no_second_payment, Early.keeps_settled,
      fun f _ _ => Early.own_run f, Early.counted_reopens⟩,
    Early.callback_reverts, ⟨Early.guards, Late.guards, Late.not_held_at_payment⟩,
    Early.once_not_any⟩

/--
info: 'Solidity.Examples.Reentrancy.StatusGuard.status_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms status_guard

end Solidity.Examples.Reentrancy.StatusGuard
