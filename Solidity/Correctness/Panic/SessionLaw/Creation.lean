import Solidity.Correctness.Panic.SessionLaw.Transaction
import Solidity.Correctness.IntrinsicSession.EnvironmentProjection

/-! The panic-carrying creation frame, its outcome relation and what it commits.
Overview and limits: `Solidity/Correctness/Panic/SessionLaw.lean`. -/

namespace Solidity.Correctness.Panic.SessionLaw

open Solidity.Semantics.Panic
open Solidity.ContractWorld (World Handle Context Address)
open Solidity.Roadmap (Outcome)
open Solidity.Lowering.V08.EnvironmentProjection (lowerAddress)

/-! ## The outcome relation -/

/-- **The outcome relation of a creation**: a success shows no data and the new address, a
failure shows exactly its bytes and no address. -/
def MatchesCreation {K : Type} {k : K} :
    FrameResult (Handle k) → Outcome → Option Roadmap.Address → Prop
  | .ok r, out, address => out = .success [] ∧ address = some (lowerAddress r.address)
  | .error halt, out, address => Matches (.error halt) out ∧ address = none

instance {K : Type} {k : K} (res : FrameResult (Handle k)) (out : Outcome)
    (address : Option Roadmap.Address) : Decidable (MatchesCreation res out address) := by
  cases res <;> unfold MatchesCreation <;> infer_instance

/-- One creation result has at most one outcome and address. -/
theorem MatchesCreation.functional {K : Type} {k : K} {res : FrameResult (Handle k)}
    {a b : Outcome} {x y : Option Roadmap.Address} (ha : MatchesCreation res a x)
    (hb : MatchesCreation res b y) : a = b ∧ x = y := by
  cases res with
  | ok r => exact ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
  | error halt => exact ⟨ha.1.functional hb.1, ha.2.trans hb.2.symm⟩

/-- A creation result has an outcome exactly when it completed and is covered. -/
theorem exists_matchesCreation {K : Type} {k : K} {res : FrameResult (Handle k)} :
    (∃ out address, MatchesCreation res out address) ↔
      completed res = true ∧ covered res = true := by
  cases res with
  | ok r => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨_, _, rfl, rfl⟩⟩
  | error halt =>
    refine Iff.trans ?_ (exists_matches (res := .error halt))
    exact ⟨fun ⟨out, _, h, _⟩ => ⟨out, h⟩, fun ⟨out, h⟩ => ⟨out, none, h, rfl⟩⟩

/-! ## The creation frame -/

variable {K : Type} {contracts : K → Contract}

/-- Whether the paid entry of a creation accepts value. -/
abbrev ctorPayable (contracts : K → Contract) (k : K) : Bool :=
  ((contracts k).ctor.map (·.payable)).getD false

/-- **The panic-carrying creation frame**: `World.create` with the constructor run by
`Run.program`. The checks, fresh storage, paid entry and settlement are the current ones. -/
def create (w : World contracts) (k : K) (self : Address) (ctor : Prog (contracts k) [] [])
    (ctx : Context) : FrameResult (World contracts × Handle k) := do
  if w.isLibrary k || (w.accounts self).isSome || decide (self = ctx.sender) || ctx.isStatic then
    .error (.outer .revert)
  else do
    let σ ← outer (w.enter self ctx (Storage.init (contracts k)) (ctorPayable contracts k))
    let o ← inner (Run.program ctor σ)
    let next ← outer (w.finish self o.st)
    pure (next, ⟨self⟩)

/-- A successful creation holds an actual constructor run from fresh storage. -/
theorem create_ok {w next : World contracts} {k : K} {self : Address}
    {ctor : Prog (contracts k) [] []} {ctx : Context} {reference : Handle k}
    (run : create w k self ctor ctx = .ok (next, reference)) :
    ∃ (σ : State (contracts k) []) (o : Out (contracts k) σ.H []),
      w.enter self ctx (Storage.init (contracts k)) (ctorPayable contracts k) = .ok σ ∧
      Run.program ctor σ = .ok o ∧ w.finish self o.st = .ok next ∧ reference = ⟨self⟩ := by
  unfold create at run
  split at run
  · cases run
  · obtain ⟨σ, he, run⟩ := bind_ok.1 run
    obtain ⟨o, hr, run⟩ := bind_ok.1 run
    obtain ⟨final, hf, run⟩ := bind_ok.1 run
    cases run
    exact ⟨σ, o, outer_ok.1 he, inner_ok.1 hr, outer_ok.1 hf, rfl⟩

/-- A halt of the constructor, once entered, is the frame's failure, unchanged. -/
theorem create_body_error {w : World contracts} {k : K} {self : Address}
    {ctor : Prog (contracts k) [] []} {ctx : Context} {σ : State (contracts k) []}
    {halt : Halt Raised}
    (open_ : (w.isLibrary k || (w.accounts self).isSome || decide (self = ctx.sender) ||
      ctx.isStatic) = false)
    (entered : w.enter self ctx (Storage.init (contracts k)) (ctorPayable contracts k) = .ok σ)
    (failed : Run.program ctor σ = .error halt) :
    create w k self ctor ctx = .error (.body halt) := by
  unfold create
  simp only [open_, entered, failed, outer, inner, Except.mapError, bind, Except.bind,
    Bool.false_eq_true, if_false]

/-- **Every creation is covered**: it has no return decoder. -/
theorem create_covered (w : World contracts) (k : K) (self : Address)
    (ctor : Prog (contracts k) [] []) (ctx : Context) :
    covered (create w k self ctor ctx) = true := by
  cases run : create w k self ctor ctx with
  | ok => rfl
  | error halt =>
    unfold create at run
    split at run
    · cases run; rfl
    · rcases bind_error.1 run with h | ⟨σ, _, run⟩
      · obtain ⟨e, he, rfl⟩ := outer_error h
        cases enter_error he; rfl
      rcases bind_error.1 run with h | ⟨o, _, run⟩
      · cases hr : Run.program ctor σ <;> rw [hr] at h <;> cases h
        rfl
      rcases bind_error.1 run with h | ⟨_, _, run⟩
      · obtain ⟨e, he, rfl⟩ := outer_error h
        cases finish_error he; rfl
      · cases run

/-- **A successful deployment commits the constructor's final state** at the new address,
with the transaction-local cells reset. A failed one is `transact_error`. -/
theorem transact_create_commits {w : World contracts} {k : K} {self : Address}
    {ctor : Prog (contracts k) [] []} {ctx : Context} {reference : Handle k}
    (success : (transact w fun v => create v k self ctor ctx).2 = .ok reference) :
    ∃ (σ : State (contracts k) []) (o : Out (contracts k) σ.H []) (next : World contracts),
      w.resetTransient.enter self ctx (Storage.init (contracts k)) (ctorPayable contracts k) =
        .ok σ ∧
      Run.program ctor σ = .ok o ∧ Commits w.resetTransient self o.st next ∧
      (transact w fun v => create v k self ctor ctx).1 = next.resetTransient ∧
      reference = ⟨self⟩ := by
  obtain ⟨next, run, world⟩ := transact_ok success
  obtain ⟨σ, o, he, hr, hf, eq⟩ := create_ok run
  exact ⟨σ, o, next, he, hr, finish_commits hf, world, eq⟩

/-- **Every completed deployment has exactly one outcome and address.** -/
theorem transact_create_outcome {w : World contracts} {k : K} {self : Address}
    {ctor : Prog (contracts k) [] []} {ctx : Context}
    (done : completed (transact w fun v => create v k self ctor ctx).2 = true) :
    ∃ out address, MatchesCreation (transact w fun v => create v k self ctor ctx).2 out address ∧
      ∀ out' address', MatchesCreation (transact w fun v => create v k self ctor ctx).2 out'
        address' → out' = out ∧ address' = address :=
  have cover := transact_covered.trans (create_covered w.resetTransient k self ctor ctx)
  have ⟨out, address, h⟩ := exists_matchesCreation.2 ⟨done, cover⟩
  ⟨out, address, h, fun _ _ h' => h'.functional h⟩

end Solidity.Correctness.Panic.SessionLaw
