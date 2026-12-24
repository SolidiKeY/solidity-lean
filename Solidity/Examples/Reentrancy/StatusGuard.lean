import Solidity.Examples.Reentrancy.NoLock
import Solidity.Examples.Reentrancy.Locked
import Solidity.Calculus.Lifetime

/-!
# A one-time release guarded by its status instead of a lock

An escrow holds one `amount` for a `receiver`.  `release()` pays it to the
receiver, `refund()` pays it back to the payer; each requires the status `Open`,
sets a final one and counts the payment in `payments`.  The claim is that at
most one payment is made (`payments <= 1`, from an open escrow that has paid
nothing).  There is no lock.

* `Late` pays first and sets the status after.  The claim is **false** when the
  callee may call the contract's own entries: `release()` re-enters `refund()`,
  and both pay (`Late.double_payment`, `Late.releaseF_not_nonReentrant`).
* `Early` sets the status and counts first and pays last.  Both functions keep
  `inv` (`Early.releaseKeeps_any`, `Early.refundKeeps_any`).  The claim holds
  against every callee that keeps `inv` (`Early.release_any`,
  `Early.refund_any`) and, assuming no invariant, against the contract's own
  entries (`Early.release_own`, `Early.refund_own`).
* The status is what turns the callee away: wherever `Early` pays, a callback
  into either function reverts (`Early.callback_reverts`).
* With `status != Open` read as the lock being held, `Early` satisfies
  `Reentry.Guards` (`Early.guards`).  So does `Late` (`Late.guards`): `Guards`
  speaks of a held lock only, and `Late` pays before its status is set
  (`Late.not_held_at_payment`).
* Under the any-caller model with no invariant the claim is **false** for `Early`
  too (`Early.releaseF_not_any`): such a callee may write `payments` itself.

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

/-- At most one payment, and none while the status is `Open`. -/
def inv : Invariant Escrow :=
  ⟨dl!{ payments <= 1 ∧ (status == Status.Open → payments == 0) }, rfl⟩

/-! ## The claims -/

/-- **At most one payment**, `Late.release()`. -/
def Late.releaseF : Fml Escrow [] := dl!{
  status == Status.Open ∧ payments == 0 →
    [ require(status == Status.Open); payable(receiver).transfer(amount);
      status = Status.Released; payments += 1; ] payments <= 1 }

/-- **At most one payment**, `Early.release()`. -/
def Early.releaseF : Fml Escrow [] := dl!{
  status == Status.Open ∧ payments == 0 →
    [ require(status == Status.Open); status = Status.Released; payments += 1;
      payable(receiver).transfer(amount); ] payments <= 1 }

/-- **At most one payment**, `Early.refund()`. -/
def Early.refundF : Fml Escrow [] := dl!{
  status == Status.Open ∧ payments == 0 →
    [ require(status == Status.Open); status = Status.Refunded; payments += 1;
      payable(payer).transfer(amount); ] payments <= 1 }

/-- `Early.release()` keeps `inv`. -/
def Early.releaseKeepsF : Fml Escrow [] := dl!{
  payments <= 1 ∧ (status == Status.Open → payments == 0) →
    [ require(status == Status.Open); status = Status.Released; payments += 1;
      payable(receiver).transfer(amount); ]
      (payments <= 1 ∧ (status == Status.Open → payments == 0)) }

/-- `Early.refund()` keeps `inv`. -/
def Early.refundKeepsF : Fml Escrow [] := dl!{
  payments <= 1 ∧ (status == Status.Open → payments == 0) →
    [ require(status == Status.Open); status = Status.Refunded; payments += 1;
      payable(payer).transfer(amount); ]
      (payments <= 1 ∧ (status == Status.Open → payments == 0)) }

/-- Each formula's program is the entry's body; the three claims have one
precondition and one postcondition, and the two `Keeps` formulas are of `inv`. -/
theorem formulas_body :
    (∃ pre post, Late.releaseF = .imp pre (.modal .box Late.release .nil post) ∧
      Early.releaseF = .imp pre (.modal .box Early.release .nil post) ∧
      Early.refundF = .imp pre (.modal .box Early.refund .nil post)) ∧
    Early.releaseKeepsF = .imp inv.fml (.modal .box Early.release .nil inv.fml) ∧
    Early.refundKeepsF = .imp inv.fml (.modal .box Early.refund .nil inv.fml) :=
  ⟨⟨_, _, rfl, rfl, rfl⟩, rfl, rfl⟩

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

/-- **`release()` keeps `inv`** against every callee that keeps it. -/
theorem Early.releaseKeeps_any : ValidM .any (.withCallback inv) Early.releaseKeepsF := by
  refine validM_any.2 ?_
  change ValidC inv _
  unfold Early.releaseKeepsF
  sol_prove

/-- **`refund()` keeps `inv`** against every callee that keeps it. -/
theorem Early.refundKeeps_any : ValidM .any (.withCallback inv) Early.refundKeepsF := by
  refine validM_any.2 ?_
  change ValidC inv _
  unfold Early.refundKeepsF
  sol_prove

/-- `payments == 0 → payments <= 1`. -/
theorem unpaid_once : ⊨ᶠ dl!{ payments == 0 → payments <= 1 } := by
  sol_close

/-- A body that keeps `inv` makes at most one payment from an open escrow that
has paid nothing: such an escrow satisfies `inv`, which bounds `payments`. -/
theorem once_of_keeps {P : Prog Escrow [] []}
    (h : ValidM .any (.withCallback inv) (.imp inv.fml (.modal .box P .nil inv.fml))) :
    ValidM .any (.withCallback inv)
      (.imp dl!{ status == Status.Open ∧ payments == 0 }
        (.modal .box P .nil dl!{ payments <= 1 })) :=
  fun σ ha o ho => COut.thenFM_mono (fun _ _ _ _ hA => hA) (fun _ hq => hq.1) o
    (h σ ⟨unpaid_once σ ha.2, fun _ => ha.2⟩ o ho)

/-- **At most one payment by `release()`, against every callee that keeps `inv`.** -/
theorem Early.release_any : ValidM .any (.withCallback inv) Early.releaseF :=
  once_of_keeps Early.releaseKeeps_any

/-- **At most one payment by `refund()`, against every callee that keeps `inv`.** -/
theorem Early.refund_any : ValidM .any (.withCallback inv) Early.refundF :=
  once_of_keeps Early.refundKeeps_any

/-- What holds against callees that keep `inv` holds under the contract's own
entries with no invariant assumed: the status turns the callee away, so a run
is one without callbacks. -/
theorem own_of_any (f : Entry)
    (h : ValidM .any (.withCallback inv)
      (.imp dl!{ status == Status.Open ∧ payments == 0 }
        (.modal .box (Early.body f) .nil dl!{ payments <= 1 }))) :
    ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top)
      (.imp dl!{ status == Status.Open ∧ payments == 0 }
        (.modal .box (Early.body f) .nil dl!{ payments <= 1 })) :=
  fun σ ha => holdsR_box_inert (I := .top) (Early.inertAt _)
    (fun _ => by simp only [Invariant.top, holds]) (by cases f <;> rfl)
    (Early.held_at_payment (fun _ h => h) f σ) (fun _ => Iff.rfl)
    (holds_of_holdsC_imp (validM_any.1 h σ) rfl (by cases f <;> rfl) ha)

/-- **At most one payment by `release()`, under the contract's own entries**,
with no invariant assumed of the callee and neither function marked guarded. -/
theorem Early.release_own :
    ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top) Early.releaseF :=
  own_of_any .release Early.release_any

/-- **At most one payment by `refund()`, under the contract's own entries.** -/
theorem Early.refund_own :
    ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top) Early.refundF :=
  own_of_any .refund Early.refund_any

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
  have run {M : CallerModel Escrow} {σ : State Escrow []} {s : Stmt Escrow [] []}
      {o : Out Escrow σ.H []} (hf : s.forks = false) (h : s.run σ = .ok o) :
      ExecSM M J σ s (.ok o) := NoLock.execOfRun hf h
  -- the receiver's call to `refund()`, whose own callee does nothing
  have hrefund : ∃ c, ExecPM .any J (Reentry.frame (start.pay (uintOfNat 7) 5) {}) Late.refund c ∧
      c = .ok ⟨{ start with
        storage := escrow 2 1, net := paidTwice.net, selfBalance := uintOfNat 0 },
        List.prefix_refl _⟩ :=
    ⟨_, .cons (run rfl rfl)
      (.cons (ExecSM.transferResume (M := .any) (st := escrow 0 0) (nt := paidTwice.net)
          (sb := uintOfNat 0) hpay rfl (h₀ _ rfl) (h₀ _ rfl) trivial)
        (.cons (run rfl rfl) (.cons (run rfl rfl) .nil))), rfl⟩
  obtain ⟨_, hrefund, rfl⟩ := hrefund
  have hrelease : ∃ c, ExecPM (.nonReentrant (callers Late.body asLock)) J start Late.release c ∧
      c = .ok ⟨paidTwice, List.prefix_refl _⟩ :=
    ⟨_, .cons (run rfl rfl)
      (.cons (ExecSM.transferResume (st := escrow 2 1) (nt := paidTwice.net) (sb := uintOfNat 0)
          hpay rfl (h₀ _ rfl) (h₁ _ rfl)
          (.tail (.refl _) ⟨.refund,
            .inr fun h => absurd h (by with_unfolding_all exact fun h => h rfl),
            {}, _, rfl, rfl, hrefund.toExecP, rfl⟩))
        (.cons (run rfl rfl) (.cons (run rfl rfl) .nil))), rfl⟩
  obtain ⟨_, hrelease, rfl⟩ := hrelease
  exact hrelease

/-- **Refuted for `Late` when callees may call the contract's entries**,
with no invariant asked of them, and with the very `inv` that suffices for
`Early`; and even if the status is taken for a lock (`asLock`). -/
theorem Late.releaseF_not_nonReentrant (asLock : Bool) {I : Invariant Escrow}
    (hI : I = .top ∨ I = inv) :
    ¬ ValidM (.nonReentrant (callers Late.body asLock)) (.withCallback I) Late.releaseF := by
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
`Early.release_any` is the claim that holds there, against callees keeping `inv`. -/
theorem Early.releaseF_not_any : ¬ ValidM .any (.withCallback .top) Early.releaseF := by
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

/-- `Early.releaseF` is not vacuous: `Early.release()` runs from `start`, pays the
receiver once and counts it. -/
theorem Early.release_pays : Prog.run start Early.release =
    .ok ⟨{ start with
      storage := escrow 1 1, net := [(uintOfNat 7, -5)], selfBalance := uintOfNat 5 },
      List.prefix_refl _⟩ := rfl

/-- **The five answers**, in the order of the module header: `Late` refuted under
its own entries; `Early` proved against callees that keep `inv` and under its own
entries; its callbacks revert; it satisfies `Reentry.Guards`, as does `Late`, which pays
while the lock is not held; and it is refuted under the any-caller model with no
invariant. -/
theorem status_guard :
    (∀ asLock, ¬ ValidM (.nonReentrant (callers Late.body asLock)) (.withCallback .top)
        Late.releaseF ∧
      ¬ ValidM (.nonReentrant (callers Late.body asLock)) (.withCallback inv) Late.releaseF) ∧
    (ValidM .any (.withCallback inv) Early.releaseKeepsF ∧
      ValidM .any (.withCallback inv) Early.refundKeepsF ∧
      ValidM .any (.withCallback inv) Early.releaseF ∧
      ValidM .any (.withCallback inv) Early.refundF ∧
      ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top) Early.releaseF ∧
      ValidM (.nonReentrant (callers Early.body false)) (.withCallback .top) Early.refundF) ∧
    (∀ (J : StateInv Escrow) (caller f : Entry) (σ : State Escrow []),
      Prog.LockedAt (fun st => ∀ g : State Escrow [], g.storage = st → ∀ o,
        ExecP J g (Early.body f) o ↔ o = .halt .revert) σ (Early.body caller)) ∧
    ((∀ J, (callers Early.body true).Guards J) ∧ (∀ J, (callers Late.body true).Guards J) ∧
      ∀ f σ, Prog.LockedAt (fun st => ¬ closed st) σ (Late.body f)) ∧
    ¬ ValidM .any (.withCallback .top) Early.releaseF :=
  ⟨fun b => ⟨Late.releaseF_not_nonReentrant b (.inl rfl),
      Late.releaseF_not_nonReentrant b (.inr rfl)⟩,
    ⟨Early.releaseKeeps_any, Early.refundKeeps_any, Early.release_any, Early.refund_any,
      Early.release_own, Early.refund_own⟩,
    Early.callback_reverts, ⟨Early.guards, Late.guards, Late.not_held_at_payment⟩,
    Early.releaseF_not_any⟩

/--
info: 'Solidity.Examples.Reentrancy.StatusGuard.status_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms status_guard

end Solidity.Examples.Reentrancy.StatusGuard
