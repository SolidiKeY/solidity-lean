import Solidity.Theory.Mutability.Pure
import Solidity.Theory.Mutability.Assignable
import Solidity.Theory.Reachable.CallerModel
import Solidity.Calculus.Surface

/-!
# Mutation kills: mutability and the reachable-state layer

Each theorem states a property of a definition of `Theory/Mutability/` or
`Theory/Reachable/` that fails under a one-change mutant of that definition, where the
modules using the definition still checked under it, or stopped only at a proof script
and not at a false statement (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`). The docstrings name the change.
-/

namespace Solidity.Examples.MutationKills.MutabilityReachable

open Solidity.Theory.Mutability Solidity.Lifetime Solidity.Reachable

variable {C : Contract} {D A : Type}

/-! ## What a read-only function may do -/

/-- A context is read-only exactly when a write to transient storage reverts in it: a
static call, a `view` function, a `pure` function, and nothing else.
Mutants: `ReadOnlyCtx` without its static case, without its mutability case, with `∧` for
`∨`, or with `pure` alone for `view` and `pure`. -/
theorem readOnlyCtx_iff_write_reverts {L : Transient.Layout} {p : PrimTy}
    (i : Transient.Slot L p) (v : p.Denote) (ctx : Transient.Context)
    (s : Transient.FrameState C L) :
    Transient.ReadOnlyCtx ctx ↔
      Transient.Program.run (Transient.Program.write i v) ctx s = .error .revert := by
  obtain ⟨μ, b⟩ := ctx
  unfold Transient.ReadOnlyCtx
  constructor
  · intro h
    cases μ <;> cases b <;> first | rfl | (rcases h with h | h; cases h; exact absurd rfl h)
  · intro h
    cases μ <;> cases b <;> first | exact .inl rfl | exact .inr (by decide) | cases h

/-- What a successful run with callbacks commits is the state it ends in: storage, ledger and balance.
Mutant: `committedC` answers the entry state on success. -/
theorem committedC_ok {Γ Γ' : Ctx} (σ : State C Γ) (o : Out C σ.H Γ') :
    (committedC σ (.ok o)).storage = o.st.storage ∧ (committedC σ (.ok o)).net = o.st.net ∧
      (committedC σ (.ok o)).selfBalance = o.st.selfBalance := ⟨rfl, rfl, rfl⟩

/-- A run that hands control over with the callback invariant broken commits nothing.
Mutant: `committedC` answers the initial storage on a violation. -/
theorem committedC_violated {Γ Γ' : Ctx} (σ : State C Γ) :
    committedC σ (.violated : COut C σ.H Γ') = globals σ := rfl

/-- Replacing what lies outside a frame replaces the storage, the ledger, the balance and
the transaction its ordinary code reads. Mutant: `withOutsideCells` replaces the cells only. -/
theorem outside_withOutsideCells {L : Transient.Layout} (s : Transient.FrameState C L)
    (w : Outside C) (c : Transient.Store L) :
    outside (Transient.withOutsideCells s w c).base = w := rfl

/-- `enterOutside` is what the callee of a self-call sees outside its frame (`enterSelf`:
the contract as `msg.sender`, no value).
Mutants: `enterOutside` keeps the outer sender, or the outer value. -/
theorem outside_enterSelf {L : Transient.Layout} (s : Transient.FrameState C L) :
    outside s.enterSelf.base = Transient.enterOutside (outside s.base) := rfl

/-! ## `assignable` clauses

The static check `assignableCheck` looks at the root variable of a location only. The equalities below
concern that check, not the meaning of the clause: `spec!` refuses a write to `a[1]` under
`assignable a[0]` (`sibling_refuted` in the mutability hunt of `RedTeam/Hunt/`). -/

/-- The static check treats `assignable l.f;` as `assignable l;`.
Mutant: `locRoot` skips fields. -/
theorem assignableCheck_field {Γ Γ' : Ctx} (P : Prog C Γ Γ') (l : SpecLoc) (f : String)
    (locs : List SpecLoc) :
    assignableCheck P (.field l f :: locs) = assignableCheck P (l :: locs) := rfl

/-- The static check treats `assignable l[e];` as `assignable l;`.
Mutant: `locRoot` skips elements. -/
theorem assignableCheck_index {Γ Γ' : Ctx} (P : Prog C Γ Γ') (l : SpecLoc) (e : SpecExpr)
    (locs : List SpecLoc) :
    assignableCheck P (.index l e :: locs) = assignableCheck P (l :: locs) := rfl

/-- The static check treats `assignable l[*];` as `assignable l;`.
Mutant: `locRoot` skips `[*]`. -/
theorem assignableCheck_all {Γ Γ' : Ctx} (P : Prog C Γ Γ') (l : SpecLoc)
    (locs : List SpecLoc) :
    assignableCheck P (.all l :: locs) = assignableCheck P (l :: locs) := rfl

/-- One more location in the clause never makes a program fail the check.
Mutant: `assignableRoots` keeps the first location only. -/
theorem assignableCheck_cons {Γ Γ' : Ctx} {P : Prog C Γ Γ'} {locs : List SpecLoc}
    (l : SpecLoc) (h : assignableCheck P locs = true) :
    assignableCheck P (l :: locs) = true := by
  unfold assignableCheck at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  refine h.imp id fun h => ?_
  split at h
  · refine List.all_eq_true.2 fun r hr => ?_
    have hm := List.all_eq_true.1 h r hr
    simp only [assignableRoots, List.map_cons, List.contains_iff_mem, List.mem_cons] at hm ⊢
    exact .inr hm
  · cases h

/-- Whatever a clause lets a program write, the frame keeps the ledger and the balance.
Mutants: `Frames` without its ledger, or without its balance. -/
theorem frames_keep_ether {Γ Δ : Ctx} {L : List Name} {σ : State C Γ} {τ : State C Δ}
    (h : Theory.Mutability.Frames L σ τ) : τ.net = σ.net ∧ τ.selfBalance = σ.selfBalance :=
  ⟨h.net, h.selfBalance⟩

/-- A committed run framed by a clause leaves every storage reference whose root the clause does not
list as it was.
Mutant: `CommittedFrames` asks nothing of a success. -/
theorem committedFrames_find {Γ Γ' : Ctx} {L : List Name} {σ : State C Γ} {o : Out C σ.H Γ'}
    (h : CommittedFrames L σ (.ok o)) {U : Ty} (r : SRef C U) (hr : r.root ∉ L) :
    o.st.storage.find r = σ.storage.find r := h.find r hr

/-! ## Reached states -/

/-- Every transaction from a clean world starts with clean tails.
Mutants: `CleanWorld` holds of every world, or asks about the initial storage only. -/
theorem cleanWorld_enter {s : World C} (h : CleanWorld s) {tx : TTx} {σ : State C []}
    (en : s.enter tx = .ok σ) : σ.storage.CleanTail :=
  World.enter_storage en ▸ Storage.resetTransient_cleanTail h

/-- The persistent formula made from `φ` says `φ` of each world.
Mutant: `PersistentFml.ofStorage` answers `true`. -/
theorem ofStorage_at (φ : Fml C []) (hT : C.transientRoots = [])
    (h : ∀ σ : State C [], holds σ φ ↔ holds { State.init C with storage := σ.storage } φ)
    (s : World C) : (PersistentFml.ofStorage φ hT h).At s ↔ holds s.observe φ := Iff.rfl

/-- Once an admitted call from a reached world may break the callback invariant, nothing is
known: every world counts as reached. Mutant: a violated call (`RunE.violated`) leaves the world as it was. -/
theorem violated_reaches_all {E : Exec C} {M : System C D A} {s : World C} {a : A} {tx : TTx}
    {σ : State C []} (hs : ReachableE E M s) (acc : s.accepts tx) (al : M.allowCall s a tx)
    (g : M.refuses a tx = false) (en : s.enter tx = .ok σ) (run : E σ (M.call a) .violated)
    (t : World C) : ReachableE E M t :=
  .step hs (.commit acc al (.violated g en run (.ok t)))

/-- Where transfers may call back (`J.pay`), one that goes through and leaves the invariant
`J` broken is a violation.
Mutant: the `withCallback` caller model runs as if nobody called back. -/
theorem withCallback_transfer_violated {J : StateInv C} {σ : State C []}
    {r a : Val C [] .uint} {o : Out C σ.H []} (hp : J.pay = true)
    (run : TRun.transfer r a σ = .ok o) (hJ : ¬ J.at o.st) :
    (CallerStub.withCallback J).exec σ (.cons (.transfer r a) .nil) .violated :=
  .violated (.transferViolated hp run hJ)

/-- `contract V { uint x; }` -/
def V : Contract := contract!{ uint x; }

/-- `payable(1).transfer(0);` -/
def pay : Prog V [] [] := sol[V]{ payable(1).transfer(0); }

/-- The same on a concrete call: `payable(1).transfer(0);` goes through from the initial
state, and is a violation of an invariant that holds nowhere. -/
theorem pay_violated :
    (Prog.run (State.init V) pay).toOption.isSome = true ∧
      (CallerStub.withCallback ⟨fun _ : State V [] => False, true⟩).exec (State.init V) pay
        .violated := by
  refine ⟨by decide +kernel, .violated ?_⟩
  exact .transferViolated rfl rfl id

/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.readOnlyCtx_iff_write_reverts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms readOnlyCtx_iff_write_reverts
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.committedC_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms committedC_ok
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.committedC_violated' depends on axioms: [propext] -/
#guard_msgs in #print axioms committedC_violated
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.outside_withOutsideCells' depends on axioms: [propext] -/
#guard_msgs in #print axioms outside_withOutsideCells
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.outside_enterSelf' depends on axioms: [propext] -/
#guard_msgs in #print axioms outside_enterSelf
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.assignableCheck_field' depends on axioms: [propext] -/
#guard_msgs in #print axioms assignableCheck_field
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.assignableCheck_index' depends on axioms: [propext] -/
#guard_msgs in #print axioms assignableCheck_index
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.assignableCheck_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms assignableCheck_all
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.assignableCheck_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms assignableCheck_cons
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.frames_keep_ether' depends on axioms: [propext] -/
#guard_msgs in #print axioms frames_keep_ether
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.committedFrames_find' depends on axioms: [propext] -/
#guard_msgs in #print axioms committedFrames_find
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.cleanWorld_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cleanWorld_enter
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.ofStorage_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ofStorage_at
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.violated_reaches_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms violated_reaches_all
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.withCallback_transfer_violated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms withCallback_transfer_violated
/-- info: 'Solidity.Examples.MutationKills.MutabilityReachable.pay_violated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms pay_violated

end Solidity.Examples.MutationKills.MutabilityReachable
