import Solidity.Semantics.Panic.Run
import Solidity.Semantics.TransientWorld
import Solidity.Roadmap.Contracts

/-! The panic-carrying transaction frame, its outcome bytes and its outcome relation.
Overview and limits: `Solidity/Correctness/Panic/SessionLaw.lean`. -/

namespace Solidity.Correctness.Panic.SessionLaw

open Solidity.Semantics.Panic
open Solidity.ContractWorld (World Handle Entry Context Address emptyBody settle)
open Solidity.Roadmap (Bytes Outcome)

/-! ## Failures and their bytes -/

/-- Why a frame failed: the runner's halt of the body, with its panic code and origin, or
a halt around the body (the world's entry checks, the settlement, the return decoder). -/
inductive FrameHalt where
  | body (halt : Halt Raised)
  | outer (halt : THalt)

/-- The result of a panic-carrying frame. -/
abbrev FrameResult (α : Type) := Except FrameHalt α

/-- The outcome bytes of a failed frame: `Panic(uint256)` with its code for an intrinsic
panic, else the data the halt carries. None for exhaustion and divergence, and none for a
decoder's `THalt.panic`, which has no code to encode. -/
def FrameHalt.bytes : FrameHalt → Option Bytes
  | .body halt => (Run.haltBytes halt).toOption
  | .outer .panic => none
  | .outer halt => if ContractWorld.catchable halt then some halt.data else none

/-- Panic data is the selector and one word. -/
theorem encodePanic_length (n : Nat) : (Semantics.encodePanic n).length = 36 := by
  simp only [Semantics.encodePanic, Semantics.wordBytes, List.length_append, List.length_map,
    List.length_range]
  rfl

/-- A failure a caller can observe: neither exhaustion nor divergence. -/
def FrameHalt.catchable : FrameHalt → Bool
  | .body .exhausted | .body .diverge => false
  | .body _ => true
  | .outer halt => ContractWorld.catchable halt

/-- The frame completed: a return, or an observable failure (`IntrinsicSession.Ends`). -/
def completed {α : Type} : FrameResult α → Bool
  | .ok _ => true
  | .error halt => halt.catchable

/-- Not a decoder's `THalt.panic`. -/
def FrameHalt.coded : FrameHalt → Bool
  | .outer .panic => false
  | _ => true

/-- **The covered fragment**: every result but a decoder's `THalt.panic`. -/
def covered {α : Type} : FrameResult α → Bool
  | .error halt => halt.coded
  | .ok _ => true

/-- Exactly the completed covered failures have bytes. -/
theorem FrameHalt.bytes_isSome (halt : FrameHalt) :
    halt.bytes.isSome = (halt.catchable && halt.coded) := by
  rcases halt with halt | halt <;> cases halt <;> rfl

/-! ## The outcome relation -/

/-- **The new outcome relation**, the counterpart of `IntrinsicSession.Matches`: a return
is a success with its data, a failure a revert with exactly the failure's bytes. -/
def Matches : FrameResult Bytes → Outcome → Prop
  | .ok data, out => out = .success data
  | .error halt, out => ∃ data, halt.bytes = some data ∧ out = .revert data

instance (res : FrameResult Bytes) (out : Outcome) : Decidable (Matches res out) :=
  match res with
  | .ok data => inferInstanceAs (Decidable (out = .success data))
  | .error halt => match h : halt.bytes with
    | some data => decidable_of_iff (out = .revert data)
        ⟨fun eq => ⟨data, h, eq⟩, fun ⟨_, hd, eq⟩ => Option.some.inj (h.symm.trans hd) ▸ eq⟩
    | none => .isFalse fun ⟨_, hd, _⟩ => nomatch h.symm.trans hd

/-- One result has at most one outcome. -/
theorem Matches.functional {res : FrameResult Bytes} {a b : Outcome} (ha : Matches res a)
    (hb : Matches res b) : a = b := by
  cases res with
  | ok data => exact ha.trans hb.symm
  | error halt =>
    obtain ⟨d, hd, rfl⟩ := ha
    obtain ⟨d', hd', rfl⟩ := hb
    rw [Option.some.inj (hd.symm.trans hd')]

/-- **A result has an outcome exactly when the frame completed and is covered.** In
particular exhaustion and divergence have none. -/
theorem exists_matches {res : FrameResult Bytes} :
    (∃ out, Matches res out) ↔ completed res = true ∧ covered res = true := by
  cases res with
  | ok data => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | error halt =>
    refine Iff.trans ?_ (halt.bytes_isSome ▸ Bool.and_eq_true_iff :
      halt.bytes.isSome = true ↔ halt.catchable = true ∧ halt.coded = true)
    rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨_, d, hd, _⟩ => ⟨d, hd⟩, fun ⟨d, hd⟩ => ⟨_, d, hd, rfl⟩⟩

/-- An intrinsic panic's only outcome is the revert with its encoded code. -/
theorem matches_intrinsic {code : Code} {origin : Raised} {out : Outcome} :
    Matches (.error (.body (.intrinsic code origin))) out ↔
      out = .revert (Semantics.encodePanic code.code) :=
  ⟨fun ⟨_, hd, eq⟩ => eq.trans (congrArg _ (Option.some.inj hd).symm), fun eq => ⟨_, rfl, eq⟩⟩

/-! ## The transaction boundary -/

variable {K : Type} {contracts : K → Contract} {α : Type}

/-- `World.transact` for panic-carrying frames: the same reset and rollback. -/
def transact (w : World contracts) (frame : World contracts → FrameResult (World contracts × α)) :
    World contracts × FrameResult α :=
  match frame w.resetTransient with
  | .ok (next, result) => (next.resetTransient, .ok result)
  | .error halt => (w.resetTransient, .error halt)

/-- A failed frame changes nothing but the transaction-local cells. -/
theorem transact_error {w : World contracts}
    {frame : World contracts → FrameResult (World contracts × α)} {halt : FrameHalt}
    (failed : (transact w frame).2 = .error halt) : (transact w frame).1 = w.resetTransient := by
  unfold transact at *
  split at failed
  · cases failed
  · rfl

/-- **The rollback is the current one**: a failed panic-carrying frame and any failed frame
of `World.transact` leave the same world. -/
theorem transact_rollback {β : Type} {w : World contracts}
    {frame : World contracts → FrameResult (World contracts × α)}
    {current : World contracts → TRes (World contracts × β)} {halt : FrameHalt} {e : THalt}
    (failed : (transact w frame).2 = .error halt) (reverts : current w.resetTransient = .error e) :
    (transact w frame).1 = (w.transact current).1 := by
  rw [transact_error failed, World.transact_failure w current e reverts]

/-- Success of the boundary is success of the frame, whose world is committed. -/
theorem transact_ok {w : World contracts}
    {frame : World contracts → FrameResult (World contracts × α)} {result : α}
    (success : (transact w frame).2 = .ok result) :
    ∃ next, frame w.resetTransient = .ok (next, result) ∧
      (transact w frame).1 = next.resetTransient := by
  unfold transact at *
  split at success
  · cases success
    exact ⟨_, by assumption, rfl⟩
  · cases success

/-- The boundary keeps the frame's coverage. -/
theorem transact_covered {w : World contracts}
    {frame : World contracts → FrameResult (World contracts × α)} :
    covered (transact w frame).2 = covered (frame w.resetTransient) := by
  unfold transact
  split <;> rename_i h <;> rw [h] <;> rfl

/-! ## Sequencing -/

/-- A halt around the body. -/
def outer (res : TRes α) : FrameResult α := res.mapError .outer

/-- A halt of the body. -/
def inner (res : EvalResult α) : FrameResult α := res.mapError .body

theorem outer_ok {res : TRes α} {a : α} : outer res = .ok a ↔ res = .ok a := by
  cases res <;> simp [outer, Except.mapError]

theorem inner_ok {res : EvalResult α} {a : α} : inner res = .ok a ↔ res = .ok a := by
  cases res <;> simp [inner, Except.mapError]

theorem bind_ok {ε β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem bind_error {ε β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [bind, Except.bind]

/-! ## Entry and settlement -/

theorem ofOpt_error {o : Option α} {e : THalt} (h : TRes.ofOpt o = .error e) : e = .revert := by
  cases o <;> cases h; rfl

/-- The paid entry fails only with a plain revert. -/
theorem enter_error {w : World contracts} {k : K} {self : Address} {ctx : Context}
    {st : Storage (contracts k)} {payable : Bool} {e : THalt}
    (h : w.enter self ctx st payable = .error e) : e = .revert := by
  unfold World.enter at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · rcases bind_error.1 h with h | ⟨_, _, h⟩
      · exact ofOpt_error h
      · cases h

theorem settle_error {self : Address} {e : THalt} : ∀ (net : Ledger)
    (funds : Address → ContractWorld.Word) (seen : List ContractWorld.Word),
    settle.go self funds seen net = .error e → e = .revert
  | [], _, _, h => nomatch h
  | (a, n) :: rest, funds, seen, h => by
    unfold settle.go at h
    split at h
    · exact settle_error rest _ _ h
    · rcases bind_error.1 h with h | ⟨_, _, h⟩
      · exact ofOpt_error h
      · rcases bind_error.1 h with h | ⟨_, _, h⟩
        · exact ofOpt_error h
        · exact settle_error rest _ _ h

/-- The settlement fails only with a plain revert. -/
theorem finish_error {w : World contracts} {k : K} {Γ : Ctx} {self : Address}
    {σ : State (contracts k) Γ} {e : THalt} (h : w.finish self σ = .error e) : e = .revert := by
  rcases bind_error.1 (show (settle w.funds self σ.net >>= _) = _ from h) with h | ⟨_, _, h⟩
  · exact settle_error _ _ _ h
  · cases h

theorem outer_error {res : TRes α} {halt : FrameHalt} (h : outer res = .error halt) :
    ∃ e, res = .error e ∧ halt = .outer e := by
  cases res <;> cases h; exact ⟨_, rfl, rfl⟩

/-- The world a finished frame commits, read off its final state `σ`: its own storage and
balance, the other balances after the settlement of `σ.net`, and nothing else. -/
structure Commits (w : World contracts) {k : K} {Γ : Ctx} (self : Address)
    (σ : State (contracts k) Γ) (next : World contracts) : Prop where
  accounts : next.accounts = fun a => if a = self then some ⟨k, σ.storage⟩ else w.accounts a
  funds : ∃ settled, settle w.funds self σ.net = .ok settled ∧
    next.funds = fun a => if a = self then σ.selfBalance else settled a
  timestamp : next.timestamp = w.timestamp
  roles : next.roles = w.roles

theorem finish_commits {w next : World contracts} {k : K} {Γ : Ctx} {self : Address}
    {σ : State (contracts k) Γ} (run : w.finish self σ = .ok next) : Commits w self σ next := by
  obtain ⟨settled, hs, run⟩ := bind_ok.1 (show (settle w.funds self σ.net >>= _) = _ from run)
  cases run
  exact ⟨rfl, ⟨settled, hs, rfl⟩, rfl, rfl⟩

/-! ## The call frame -/

variable [DecidableEq K]

/-- **The panic-carrying call frame**: `World.call` with the body run by `Run.program`. The
checks, paid entry, settlement and decoder are the current ones, in the same order. -/
def call (w : World contracts) {k : K} (r : Handle k) (entry : Entry (contracts k) α)
    (ctx : Context) : FrameResult (World contracts × α) := do
  if w.isLibrary k || (ctx.isStatic && !(emptyBody entry.body)) then .error (.outer .revert)
  else do
    let st ← outer (TRes.ofOpt (w.storage? r))
    let σ ← outer (w.enter r.address ctx st entry.payable)
    let o ← inner (Run.program entry.body σ)
    let next ← outer (w.finish r.address o.st)
    let result ← outer (entry.result o.st)
    pure (next, result)

/-- A successful call holds an actual successful run of the body, its paid entry, its
settlement and its decoded result. -/
theorem call_ok {w next : World contracts} {k : K} {r : Handle k}
    {entry : Entry (contracts k) α} {ctx : Context} {result : α}
    (run : call w r entry ctx = .ok (next, result)) :
    ∃ (st : Storage (contracts k)) (σ : State (contracts k) [])
      (o : Out (contracts k) σ.H entry.locals),
      w.storage? r = some st ∧ w.enter r.address ctx st entry.payable = .ok σ ∧
      Run.program entry.body σ = .ok o ∧ w.finish r.address o.st = .ok next ∧
      entry.result o.st = .ok result := by
  unfold call at run
  split at run
  · cases run
  · obtain ⟨st, hs, run⟩ := bind_ok.1 run
    obtain ⟨σ, he, run⟩ := bind_ok.1 run
    obtain ⟨o, hr, run⟩ := bind_ok.1 run
    obtain ⟨final, hf, run⟩ := bind_ok.1 run
    obtain ⟨value, hd, run⟩ := bind_ok.1 run
    cases run
    refine ⟨st, σ, o, ?_, outer_ok.1 he, inner_ok.1 hr, outer_ok.1 hf, outer_ok.1 hd⟩
    cases h : w.storage? r <;> rw [h] at hs <;> cases hs
    rfl

/-- A halt of the body, once entered, is the frame's failure, unchanged. -/
theorem call_body_error {w : World contracts} {k : K} {r : Handle k}
    {entry : Entry (contracts k) α} {ctx : Context} {st : Storage (contracts k)}
    {σ : State (contracts k) []} {halt : Halt Raised}
    (open_ : (w.isLibrary k || (ctx.isStatic && !(emptyBody entry.body))) = false)
    (stored : w.storage? r = some st) (entered : w.enter r.address ctx st entry.payable = .ok σ)
    (failed : Run.program entry.body σ = .error halt) :
    call w r entry ctx = .error (.body halt) := by
  unfold call
  simp only [open_, stored, entered, failed, TRes.ofOpt, outer, inner, Except.mapError, bind,
    Except.bind, Bool.false_eq_true, if_false]

/-- **A successful transaction commits the runner's final state**, with the
transaction-local cells reset, and returns what the decoder reads there. -/
theorem transact_call_commits {w : World contracts} {k : K} {r : Handle k}
    {entry : Entry (contracts k) α} {ctx : Context} {result : α}
    (success : (transact w fun v => call v r entry ctx).2 = .ok result) :
    ∃ (st : Storage (contracts k)) (σ : State (contracts k) [])
      (o : Out (contracts k) σ.H entry.locals) (next : World contracts),
      w.resetTransient.storage? r = some st ∧
      w.resetTransient.enter r.address ctx st entry.payable = .ok σ ∧
      Run.program entry.body σ = .ok o ∧ Commits w.resetTransient r.address o.st next ∧
      (transact w fun v => call v r entry ctx).1 = next.resetTransient ∧
      entry.result o.st = .ok result := by
  obtain ⟨next, run, world⟩ := transact_ok success
  obtain ⟨st, σ, o, hs, he, hr, hf, hd⟩ := call_ok run
  exact ⟨st, σ, o, next, hs, he, hr, finish_commits hf, world, hd⟩

/-! ## The fragment -/

/-- **What is outside**: an uncovered call ran its body to the end, and its return decoder
then halted with the codeless `THalt.panic`. -/
theorem call_uncovered {w : World contracts} {k : K} {r : Handle k}
    {entry : Entry (contracts k) α} {ctx : Context}
    (h : covered (call w r entry ctx) = false) :
    ∃ (σ : State (contracts k) []) (o : Out (contracts k) σ.H entry.locals),
      Run.program entry.body σ = .ok o ∧ entry.result o.st = .error .panic := by
  have halted : call w r entry ctx = .error (.outer .panic) := by
    cases hc : call w r entry ctx with
    | ok => rw [hc] at h; cases h
    | error halt =>
      rw [hc] at h
      rcases halt with _ | e
      · cases h
      · cases e <;> first | rfl | cases h
  unfold call at halted
  split at halted
  · cases halted
  · rcases bind_error.1 halted with h | ⟨st, _, halted⟩
    · obtain ⟨e, h, eq⟩ := outer_error h
      cases (ofOpt_error h); cases eq
    rcases bind_error.1 halted with h | ⟨σ, _, halted⟩
    · obtain ⟨e, h, eq⟩ := outer_error h
      cases (enter_error h); cases eq
    rcases bind_error.1 halted with h | ⟨o, ran, halted⟩
    · cases hr : Run.program entry.body σ <;> rw [hr] at h <;> cases h
    rcases bind_error.1 halted with h | ⟨_, _, halted⟩
    · obtain ⟨e, h, eq⟩ := outer_error h
      cases (finish_error h); cases eq
    rcases bind_error.1 halted with h | ⟨_, _, halted⟩
    · obtain ⟨e, h, eq⟩ := outer_error h
      cases eq
      exact ⟨σ, o, inner_ok.1 ran, h⟩
    · cases halted

/-- An entry whose decoder never halts with `THalt.panic` is always covered. -/
theorem call_covered {w : World contracts} {k : K} {r : Handle k}
    {entry : Entry (contracts k) α} {ctx : Context}
    (coded : ∀ σ, entry.result σ ≠ .error .panic) : covered (call w r entry ctx) = true := by
  cases h : covered (call w r entry ctx) with
  | true => rfl
  | false => obtain ⟨_, o, _, bad⟩ := call_uncovered h; exact (coded _ bad).elim

/-- **Every completed covered transaction has exactly one outcome.** -/
theorem transact_call_outcome {w : World contracts} {k : K} {r : Handle k}
    {entry : Entry (contracts k) Bytes} {ctx : Context}
    (cover : covered (call w.resetTransient r entry ctx) = true)
    (done : completed (transact w fun v => call v r entry ctx).2 = true) :
    ∃ out, Matches (transact w fun v => call v r entry ctx).2 out ∧
      ∀ other, Matches (transact w fun v => call v r entry ctx).2 other → other = out :=
  (exists_matches.2 ⟨done, transact_covered.trans cover⟩).imp fun _ h =>
    ⟨h, fun _ h' => h'.functional h⟩

end Solidity.Correctness.Panic.SessionLaw
