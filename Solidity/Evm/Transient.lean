import Solidity.Evm.Repr

/-!
# Transient storage (EIP-1153)

[EIP-1153](https://eips.ethereum.org/EIPS/eip-1153), Cancun's
`state.py`/`instructions/storage.py`, and solc's `transient` variables use a
separate 256-bit word bank: `TSTORE` never writes persistent storage and
`SSTORE` never writes transient storage. Unwritten keys read zero.
`TBank` uses the machine's slot terms, so mappings hash keys as persistent
mappings do. `TState` journals frames: begin snapshots, commit drops the
snapshot while keeping writes, and rollback restores entry state, including
after balanced nested frames. The top-level message is also a frame;
transaction end discards the bank and the next transaction starts empty.

EIP-1153 keys by account and key and snapshots all accounts; this model covers
only the executing contract's bank. Failure of `TSTORE` in static context
belongs to the machine. This module supplies the bank, frame journal and
`ReprTransient` representation, not machine instructions or compilation.
`ReprStore` still constrains all roots, including transient ones; splitting
its persistent roots is separate integration work.

`ReprTransient` uses `ReprStore`'s layout in the transient bank, constraining
only transient roots. `rootSlot` places each root at its declaration offset
among all variables; solc numbers transient variables separately from zero.
Both layouts are injective within one bank, invisible to the other bank and
to typed programs. Root writes preserve representation; reset establishes
it for `Storage.resetTransient`, and the empty bank represents fresh storage.
-/

namespace Solidity
namespace Evm

/-! ## The bank -/

/-- EIP-1153 transient storage of the executing contract: a word per slot, apart from the
persistent `WordStore` of `Machine.store`. -/
structure TBank where
  /-- The words, keyed by the same slot terms as persistent storage. -/
  words : WordStore

namespace TBank

/-- The empty bank: every key reads `0` (a transaction's start). -/
def empty : TBank := ⟨WordStore.zero⟩

/-- `TLOAD`: the word at `s`. -/
def tload (b : TBank) (s : Slot) : Nat := b.words s

/-- `TSTORE`: the low 256 bits of `v` at `s`. -/
def tstore (b : TBank) (s : Slot) (v : Nat) : TBank := ⟨b.words.write s v⟩

/-- The end of the transaction: the bank is discarded, the next one starts empty. -/
def reset (_ : TBank) : TBank := empty

theorem tload_lt (b : TBank) (s : Slot) : b.tload s < W := b.words.read_lt s

/-- Same-key read after write gives `v mod 2^256`. -/
@[simp] theorem tload_tstore_same (b : TBank) (s : Slot) (v : Nat) :
    (b.tstore s v).tload s = v % W :=
  WordStore.write_same _ _ _

theorem tload_tstore_same_of_lt (b : TBank) (s : Slot) {v : Nat} (h : v < W) :
    (b.tstore s v).tload s = v :=
  WordStore.write_same_of_lt _ _ _ h

theorem tload_tstore_other (b : TBank) (v : Nat) {s x : Slot} (h : x ≠ s) :
    (b.tstore s v).tload x = b.tload x :=
  WordStore.write_other _ _ h

@[simp] theorem tload_empty (s : Slot) : empty.tload s = 0 := rfl

@[simp] theorem tload_reset (b : TBank) (s : Slot) : b.reset.tload s = 0 := rfl

@[ext] theorem ext {b b' : TBank} (h : ∀ s, b.tload s = b'.tload s) : b = b' := by
  cases b; cases b'; congr; exact WordStore.ext h

end TBank

/-! ## The two banks side by side -/

/-- A contract's persistent and transient storage: what `SSTORE`/`SLOAD` and
`TSTORE`/`TLOAD` act on. -/
structure Banks where
  persistent : WordStore
  transient : TBank

namespace Banks

/-- `SSTORE`: a write of the persistent bank. -/
def sstore (b : Banks) (s : Slot) (v : Nat) : Banks :=
  { b with persistent := b.persistent.write s v }

/-- `TSTORE`: a write of the transient bank. -/
def tstore (b : Banks) (s : Slot) (v : Nat) : Banks :=
  { b with transient := b.transient.tstore s v }

@[simp] theorem tstore_persistent (b : Banks) (s : Slot) (v : Nat) :
    (b.tstore s v).persistent = b.persistent := rfl

@[simp] theorem sstore_transient (b : Banks) (s : Slot) (v : Nat) :
    (b.sstore s v).transient = b.transient := rfl

@[simp] theorem tstore_transient (b : Banks) (s : Slot) (v : Nat) :
    (b.tstore s v).transient = b.transient.tstore s v := rfl

@[simp] theorem sstore_persistent (b : Banks) (s : Slot) (v : Nat) :
    (b.sstore s v).persistent = b.persistent.write s v := rfl

end Banks

/-! ## The frame journal -/

/-- The bank with the snapshots of the open call frames, innermost first (the execution
specs' `begin_transaction`/`commit_transaction`/`rollback_transaction` on
`transient_storage`). -/
structure TState where
  bank : TBank
  snaps : List TBank

namespace TState

/-- An empty bank, no frame open: the state before the transaction's top-level message. -/
def init : TState := ⟨.empty, []⟩

/-- A call frame begins: snapshot the bank. -/
def begin (t : TState) : TState := ⟨t.bank, t.bank :: t.snaps⟩

/-- A transaction's start: the top-level message is a frame too (the specs' `process_message`
snapshots for every message), so its revert gives back the empty bank. -/
def start : TState := init.begin

/-- A call frame returns: keep the bank, drop its snapshot.  With no frame open (`snaps = []`,
which `start` and balanced frames never reach) it changes nothing. -/
def commit (t : TState) : TState := ⟨t.bank, t.snaps.tail⟩

/-- A call frame reverts: the bank as it was when the frame began.  With no frame open it
changes nothing; `start` opens the top-level one. -/
def rollback (t : TState) : TState :=
  match t.snaps with
  | [] => t
  | s :: rest => ⟨s, rest⟩

/-- `TSTORE` inside the current frame. -/
def tstore (t : TState) (s : Slot) (v : Nat) : TState := { t with bank := t.bank.tstore s v }

/-- The transaction ends: the bank is discarded. -/
def endTx (_ : TState) : TState := init

theorem rollback_of_snaps (t t' : TState) (h : t'.snaps = t.bank :: t.snaps) :
    t'.rollback = t := by
  cases t'; simp only at h; subst h; rfl

/-- `Frame t t'`: running inside the current frame (writes, nested frames that return or
revert) leads from `t` to `t'` and leaves the open frames' snapshots as they were. -/
inductive Frame : TState → TState → Prop
  | refl (t : TState) : Frame t t
  | tstore {t t' : TState} (s : Slot) (v : Nat) : Frame t t' → Frame t (t'.tstore s v)
  | commit {t t' t'' : TState} : Frame t t' → Frame t'.begin t'' → Frame t t''.commit
  | rollback {t t' t'' : TState} : Frame t t' → Frame t'.begin t'' → Frame t t''.rollback

theorem Frame.snaps {t t' : TState} (h : Frame t t') : t'.snaps = t.snaps := by
  induction h with
  | refl => rfl
  | tstore _ _ _ ih => exact ih
  | commit _ _ ih₁ ih₂ =>
    show (_ : TState).snaps.tail = _; rw [ih₂]; exact ih₁
  | rollback _ _ ih₁ ih₂ =>
    rename_i t₂ t₃ _ _
    rw [rollback_of_snaps t₂ t₃ (by rw [ih₂]; rfl)]; exact ih₁

theorem Frame.rollback_begin {t t' : TState} (h : Frame t.begin t') : t'.rollback = t :=
  rollback_of_snaps t t' h.snaps

@[simp] theorem rollback_begin (t : TState) : t.begin.rollback = t := rfl

@[simp] theorem tstore_snaps (t : TState) (s : Slot) (v : Nat) :
    (t.tstore s v).snaps = t.snaps := rfl

@[simp] theorem commit_begin_tstore (t : TState) (s : Slot) (v : Nat) :
    (t.begin.tstore s v).commit = t.tstore s v := rfl

@[simp] theorem endTx_tload (t : TState) (s : Slot) : t.endTx.bank.tload s = 0 := rfl

end TState

/-! ## The representation of transient roots -/

/-- `ReprTransient C L b stor`: every transient root of `C` (`Contract.transientRoots`) is laid
out in the transient bank `b` at its slot, as `ReprStore` lays a root out in persistent
storage.  Persistent roots are not constrained here: they live in the other bank. -/
def ReprTransient (C : Contract) (L : Nat) (b : TBank) (stor : Solidity.Storage C) : Prop :=
  ∀ r T (h : C.rootType r = some T), r ∈ C.transientRoots →
    ReprAt b.words L T (rootSlot C r) (stor.get h)

theorem ReprTransient.mono {C : Contract} {L L' : Nat} {b : TBank} {stor : Solidity.Storage C}
    (h : ReprTransient C L b stor) (hL : L ≤ L') : ReprTransient C L' b stor :=
  fun r T hr ht => (h r T hr ht).mono hL

theorem ReprTransient.congr {C : Contract} {L : Nat} {b : TBank} {stor stor' : Solidity.Storage C}
    (h : ReprTransient C L b stor)
    (he : ∀ r T (hr : C.rootType r = some T), r ∈ C.transientRoots →
      stor'.get hr = stor.get hr) :
    ReprTransient C L b stor' :=
  fun r T hr ht => (he r T hr ht) ▸ h r T hr ht

theorem ReprTransient.write {C : Contract} {L : Nat} {b b' : TBank} {stor : Solidity.Storage C}
    {r : Name} {T : Ty} (hr : C.rootType r = some T) (hrt : r ∈ C.transientRoots) {v : SVal T}
    (h : ReprTransient C L b stor) (hv : ReprAt b'.words L T (rootSlot C r) v)
    (hf : ∀ x, ¬ Occ T (rootSlot C r) x → b'.words x = b.words x) :
    ReprTransient C L b' (stor.set hr v) := by
  intro q U hq hqt
  by_cases e : q = r
  · subst e
    obtain rfl : U = T := Option.some.inj (hq.symm.trans hr)
    rw [SFields.get_set_same]; exact hv
  · rw [SFields.get_set_ne stor hr hq (Ne.symm e)]
    refine (h q U hq hqt).frame fun x hx => hf x fun hx' => ?_
    rw [rootSlot_eq] at hx hx'
    exact occ_members_disjoint hq hr e hx hx'

theorem ReprTransient.reset {C : Contract} {L : Nat} (hL : 0 < L) (b : TBank)
    (stor : Solidity.Storage C) :
    ReprTransient C L b.reset (Storage.resetTransient stor) := fun r T hr ht => by
  rw [Storage.resetTransient_get stor hr, if_pos ht]
  exact initStorage_repr C hL r T hr

theorem ReprTransient.init {C : Contract} {L : Nat} (hL : 0 < L) :
    ReprTransient C L .empty (Storage.init C) :=
  fun r T hr _ => initStorage_repr C hL r T hr

theorem ReprTransient.sstore {C : Contract} {L : Nat} {b : Banks} {stor : Solidity.Storage C}
    (h : ReprTransient C L b.transient stor) (s : Slot) (v : Nat) :
    ReprTransient C L (b.sstore s v).transient stor := h

theorem ReprTransient.rollback {C : Contract} {L : Nat} {t t' : TState}
    {stor : Solidity.Storage C} (h : ReprTransient C L t.bank stor)
    (hs : t'.snaps = t.bank :: t.snaps) : ReprTransient C L t'.rollback.bank stor := by
  rw [TState.rollback_of_snaps t t' hs]; exact h

end Evm
end Solidity
