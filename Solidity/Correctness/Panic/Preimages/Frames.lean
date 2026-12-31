import Solidity.Correctness.IntrinsicSession.Spec
import Solidity.Correctness.Panic.Preimages.Failure
import Solidity.Correctness.Panic.SessionLaw.Creation

/-!
# The preimages of the frames `SessionLaw.call` and `SessionLaw.create`

`callInputs` and `createInputs` are the preimages of a frame. A frame that succeeds commits a
storage that differs from the first one only in listed words (`call_lists`, `create_lists`). One
that fails, also in its settlement or return decoder, rolls the world back, and the storages its
body passed through are still listed (`call_rollback`, `create_rollback`). The last section has
the preimages of a list of frames; its lemmas are those of `IntrinsicSession/Spec.lean` for the
current observer, here for `callInputs` and `createInputs`. No session is defined here and no
registered goal is stated.

The preimages of a call are those of its body: hashes of storage that the return decoder reads are
not included, as in the current observer (`Goals/IntrinsicStorage.lean`).

The overview `Solidity/Correctness/Panic/Preimages.lean` describes the parts before `Success.lean`:
the bodies and frames that it says remain are treated in `Success.lean`, `Failure.lean` and here.
So is the remark in `SessionLaw.lean` that the preimages of a frame have no panic-carrying
counterpart: `callInputs` and `createInputs` are that counterpart.

## Which field of `IntrinsicSession.Laws` uses what

* `hashed_consistent`: `preimages_prefix`, more frames extend the preimages. It remains to show
  that a larger bound extends the session's list of frames.
* `slotHashed_sub`: `slotPreimages_sub`, once the session's two lists are `slotPreimages` and
  `preimages`.
* `listed_resumes`: no theorem here. It remains to show that a listed world and its resumption
  have the stored list and the frames in common, and the parts about `sem` and `worlds`.
* `stored_hashed`: `stored_slotPreimages`. It remains to take `IntrinsicStorage.stored` of the
  resumed world as the stored list.

The theorems about frames prove none of the four fields: they say that the lists miss no changed
word. The run over `deploy` and `step` of `Session/Step.lean`, with its list of frames, remains, and
so does the reset of transient cells after a frame that succeeds: `call_lists` and `create_lists`
speak of the storage before it. Other limits are those of the overview, and the turns of a loop
that never ends are not listed.
-/

namespace Solidity.Correctness.Panic.Preimages

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicSession (Frame flatMap_prefix)
open Solidity.Semantics.IntrinsicStorage (Inputs)
open Solidity.ContractWorld (Address Context Entry Handle World)
open Solidity.Roadmap (Bytes)
open SessionLaw (call create ctorPayable transact)

variable {K : Type} {contracts : K → Contract} {α : Type}

/-! ## The creation frame -/

/-- The preimages of a creation: those of its constructor once entered, else none. They
depend on the arguments alone, so a rollback of the world keeps them. -/
noncomputable def createInputs (w : World contracts) (k : K) (self : Address)
    (ctor : Prog (contracts k) [] []) (ctx : Context) : Inputs :=
  if w.isLibrary k || (w.accounts self).isSome || decide (self = ctx.sender) || ctx.isStatic then {}
  else match w.enter self ctx (Storage.init (contracts k)) (ctorPayable contracts k) with
    | .ok σ => (Replay.program ctor σ).inputs
    | .error _ => {}

/-- The first part of `enter_fresh` (`Lowering/Sim/Session/Binding/Initial.lean`), which this file
does not import because it would bring in the lowering. -/
private theorem enter_storage {w : World contracts} {k : K} {self : Address} {ctx : Context}
    {st : Storage (contracts k)} {payable : Bool} {σ : State (contracts k) []}
    (h : w.enter self ctx st payable = .ok σ) : σ.storage = st := by
  unfold World.enter at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨_, _, h⟩ := SessionLaw.bind_ok.1 h
      cases h; rfl

/-- **Completed or failed**, every storage an entered constructor passes through differs from
the fresh one only in listed words. -/
theorem create_passes {w : World contracts} {k : K} {self : Address}
    {ctor : Prog (contracts k) [] []} {ctx : Context} {σ : State (contracts k) []}
    (open_ : (w.isLibrary k || (w.accounts self).isSome || decide (self = ctx.sender) ||
      ctx.isStatic) = false)
    (entered : w.enter self ctx (Storage.init (contracts k)) (ctorPayable contracts k) = .ok σ)
    {t : Storage (contracts k)} (h : passes ctor σ t) :
    Listed (Storage.init (contracts k)) t (createInputs w k self ctor ctx).slots := by
  simp only [createInputs, open_, entered, Bool.false_eq_true, if_false]
  exact enter_storage entered ▸ listed_passes ctor h

/-- **A successful creation** commits a storage whose words, where they differ from the fresh
ones, are listed. -/
theorem create_lists {w next : World contracts} {k : K} {self : Address}
    {ctor : Prog (contracts k) [] []} {ctx : Context} {reference : Handle k}
    (run : create w k self ctor ctx = .ok (next, reference)) :
    ∃ t, next.accounts self = some ⟨k, t⟩ ∧
      Listed (Storage.init (contracts k)) t (createInputs w k self ctor ctx).slots := by
  have open_ : (w.isLibrary k || (w.accounts self).isSome || decide (self = ctx.sender) ||
      ctx.isStatic) = false := by
    unfold create at run
    split at run
    · cases run
    · exact Bool.eq_false_iff.2 ‹_›
  obtain ⟨σ, o, he, hr, hf, _⟩ := SessionLaw.create_ok run
  obtain ⟨ha, _⟩ := SessionLaw.finish_commits hf
  exact ⟨o.st.storage, by rw [ha]; exact if_pos rfl,
    create_passes open_ he (passes_last ctor hr)⟩

/-- **A failed creation**, whether the constructor or the settlement after it halts, rolls the
world back; the storages an entered constructor passed through stay listed by the same
preimages. -/
theorem create_rollback {w : World contracts} {k : K} {self : Address}
    {ctor : Prog (contracts k) [] []} {ctx : Context} {halt : SessionLaw.FrameHalt}
    (failed : (transact w fun v => create v k self ctor ctx).2 = .error halt) :
    (transact w fun v => create v k self ctor ctx).1 = w.resetTransient ∧
      ∀ σ t, (w.resetTransient.isLibrary k || (w.resetTransient.accounts self).isSome ||
          decide (self = ctx.sender) || ctx.isStatic) = false →
        w.resetTransient.enter self ctx (Storage.init (contracts k))
          (ctorPayable contracts k) = .ok σ → passes ctor σ t →
        Listed (Storage.init (contracts k)) t
          (createInputs w.resetTransient k self ctor ctx).slots :=
  ⟨SessionLaw.transact_error failed, fun _ _ free enters p => create_passes free enters p⟩

/-! ## The call frame -/

variable [DecidableEq K]

/-- The preimages of a call: those of its body once entered, else none. They depend on the
arguments alone, so a rollback of the world keeps them. -/
noncomputable def callInputs (w : World contracts) {k : K} (r : Handle k)
    (entry : Entry (contracts k) α) (ctx : Context) : Inputs :=
  if w.isLibrary k || (ctx.isStatic && !(ContractWorld.emptyBody entry.body)) then {}
  else match w.storage? r with
    | none => {}
    | some st => match w.enter r.address ctx st entry.payable with
      | .ok σ => (Replay.program entry.body σ).inputs
      | .error _ => {}

/-- **Completed or failed**, every storage an entered body passes through differs from the
stored one only in listed words. -/
theorem call_passes {w : World contracts} {k : K} {r : Handle k} {entry : Entry (contracts k) α}
    {ctx : Context} {st : Storage (contracts k)} {σ : State (contracts k) []}
    (open_ : (w.isLibrary k || (ctx.isStatic && !(ContractWorld.emptyBody entry.body))) = false)
    (stored : w.storage? r = some st) (entered : w.enter r.address ctx st entry.payable = .ok σ)
    {t : Storage (contracts k)} (h : passes entry.body σ t) :
    Listed st t (callInputs w r entry ctx).slots := by
  simp only [callInputs, open_, stored, entered, Bool.false_eq_true, if_false]
  exact enter_storage entered ▸ listed_passes entry.body h

/-- **A successful call** commits a storage whose words, where they differ from the stored
ones, are listed. -/
theorem call_lists {w next : World contracts} {k : K} {r : Handle k}
    {entry : Entry (contracts k) α} {ctx : Context} {result : α}
    (run : call w r entry ctx = .ok (next, result)) :
    ∃ st t, w.storage? r = some st ∧ next.accounts r.address = some ⟨k, t⟩ ∧
      Listed st t (callInputs w r entry ctx).slots := by
  have open_ : (w.isLibrary k ||
      (ctx.isStatic && !(ContractWorld.emptyBody entry.body))) = false := by
    unfold call at run
    split at run
    · cases run
    · exact Bool.eq_false_iff.2 ‹_›
  obtain ⟨st, σ, o, hs, he, hr, hf, _⟩ := SessionLaw.call_ok run
  obtain ⟨ha, _⟩ := SessionLaw.finish_commits hf
  exact ⟨st, o.st.storage, hs, by rw [ha]; exact if_pos rfl,
    call_passes open_ hs he (passes_last entry.body hr)⟩

/-- **A failed call**, whether the body, the settlement or the return decoder halts, rolls the
world back; the storages an entered body passed through stay listed by the same preimages. -/
theorem call_rollback {w : World contracts} {k : K} {r : Handle k} {entry : Entry (contracts k) α}
    {ctx : Context} {halt : SessionLaw.FrameHalt}
    (failed : (transact w fun v => call v r entry ctx).2 = .error halt) :
    (transact w fun v => call v r entry ctx).1 = w.resetTransient ∧
      ∀ st σ t, (w.resetTransient.isLibrary k ||
          (ctx.isStatic && !(ContractWorld.emptyBody entry.body))) = false →
        w.resetTransient.storage? r = some st →
        w.resetTransient.enter r.address ctx st entry.payable = .ok σ → passes entry.body σ t →
        Listed st t (callInputs w.resetTransient r entry ctx).slots :=
  ⟨SessionLaw.transact_error failed, fun _ _ _ open_ stored enters p =>
    call_passes open_ stored enters p⟩

/-! ## A list of executed frames -/

/-- The preimages of an executed frame of a session. -/
noncomputable def frameInputs (f : Frame contracts) : Inputs :=
  match f.body with
  | .call r entry => callInputs f.world r entry f.ctx
  | .create k self ctor => createInputs f.world k self ctor f.ctx

/-- The slot preimages of a prefix: those stored at its start, then those of its frames. -/
noncomputable def slotPreimages (stored : List Bytes)
    (frames : List (Frame contracts)) : List Bytes :=
  stored ++ frames.flatMap fun f => (frameInputs f).slots

/-- All preimages of a prefix, in the same order. -/
noncomputable def preimages (stored : List Bytes)
    (frames : List (Frame contracts)) : List Bytes :=
  stored ++ frames.flatMap fun f => (frameInputs f).hashed

variable {stored : List Bytes}
  {frames more : List (Frame contracts)} {b : Bytes}

/-- **More frames extend the preimages** (`hashed_consistent`). -/
theorem preimages_prefix (le : frames <+: more) :
    preimages stored frames <+: preimages stored more :=
  (List.prefix_append_right_inj _).2 (flatMap_prefix _ le)

/-- **A slot preimage is a preimage** (`slotHashed_sub`). -/
theorem slotPreimages_sub (mem : b ∈ slotPreimages stored frames) :
    b ∈ preimages stored frames := by
  rcases List.mem_append.1 mem with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨f, ran, slot⟩ := List.mem_flatMap.1 h
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨f, ran, (frameInputs f).slot_hashed slot⟩)

/-- **What the start stores is listed** (`stored_hashed`). -/
theorem stored_slotPreimages (mem : b ∈ stored) : b ∈ slotPreimages stored frames :=
  List.mem_append_left _ mem

/-- What an executed frame lists, the prefix lists: the step from `call_lists` and
`call_passes` to a session. -/
theorem frame_slotPreimages {f : Frame contracts}
    (ran : f ∈ frames) (mem : b ∈ (frameInputs f).slots) : b ∈ slotPreimages stored frames :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨f, ran, mem⟩)

end Solidity.Correctness.Panic.Preimages
