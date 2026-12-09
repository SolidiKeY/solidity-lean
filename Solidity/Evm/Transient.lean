import Solidity.Evm.Repr

/-!
# The transient storage bank (EIP-1153)

[EIP-1153](https://eips.ethereum.org/EIPS/eip-1153) gives every account a second word store,
*transient storage*, read by `TLOAD` and written by `TSTORE`.  The execution specs (Cancun,
`state.py`'s `TransientStorage`, `instructions/storage.py`'s `tload`/`tstore`) fix its meaning:

* it is a store of 256-bit words, separate from persistent storage: `TSTORE` writes no
  persistent slot and `SSTORE` no transient one;
* an unwritten key reads `0`;
* a call frame that reverts restores it as it was when the frame began (`begin_transaction`
  snapshots it, `rollback_transaction` restores the snapshot, `commit_transaction` drops it);
* at the end of the transaction it is discarded: the next transaction starts with it empty.

solc keeps a `transient` state variable there (`TSTORE`/`TLOAD`), never in persistent storage.

This module is the bank alone: `TBank` (a word store keyed like persistent storage, by the
machine's slot terms, so a transient mapping hashes its keys as a persistent one does), its
operations, a frame journal (`TState`) and the representation of the typed model's transient
roots in it (`ReprTransient`: `ReprStore`'s layout, read in this bank).
The machine's `TLOAD`/`TSTORE`, the compiler's use of them, and the split of `ReprStore` into
its persistent roots alone (which `Repr.lean` today asks of every root, transient ones included)
are built on these exports; this module changes none of them.

The bank is the executing contract's: EIP-1153 keys transient storage by account and key, and a
snapshot covers every account; one account is what the machine models.  `TSTORE` in a static
context (which fails) is the machine's concern, not the bank's.

The laws: read after write at the same and at another key (`tload_tstore_same`,
`tload_tstore_other`), the banks' independence (`Banks.tstore_persistent`,
`Banks.sstore_transient`), rollback restores the snapshot (`TState.rollback_begin`,
`TState.rollback_of_snaps`, nested: `TState.Frame.rollback_begin`), reset reads zero
(`tload_reset`), and the representation is kept
by a transient root write (`ReprTransient.write`) and established by reset
(`ReprTransient.reset`, and `ReprTransient.init` for a fresh contract).

The bank is keyed by the slots `ReprStore` uses (`rootSlot`), so a transient root sits at its
declaration's offset among all state variables; solc numbers transient variables from `0` in
their own space.  Both are injective layouts of one bank, the other bank never sees them, and
no program of the typed model observes the slot numbers.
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

/-- A loaded word is a word. -/
theorem tload_lt (b : TBank) (s : Slot) : b.tload s < W := b.words.read_lt s

/-- **Read after write, same key**: `TSTORE s v` then `TLOAD s` gives `v mod 2^256`. -/
@[simp] theorem tload_tstore_same (b : TBank) (s : Slot) (v : Nat) :
    (b.tstore s v).tload s = v % W :=
  WordStore.write_same _ _ _

/-- Read after write of a word gives the word back. -/
theorem tload_tstore_same_of_lt (b : TBank) (s : Slot) {v : Nat} (h : v < W) :
    (b.tstore s v).tload s = v :=
  WordStore.write_same_of_lt _ _ _ h

/-- **Read after write, other key**: `TSTORE s v` leaves `TLOAD x` for `x ≠ s`. -/
theorem tload_tstore_other (b : TBank) (v : Nat) {s x : Slot} (h : x ≠ s) :
    (b.tstore s v).tload x = b.tload x :=
  WordStore.write_other _ _ h

/-- An unwritten bank reads `0`. -/
@[simp] theorem tload_empty (s : Slot) : empty.tload s = 0 := rfl

/-- **Reset reads all zero.** -/
@[simp] theorem tload_reset (b : TBank) (s : Slot) : b.reset.tload s = 0 := rfl

/-- Two banks are equal when every key reads the same. -/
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

/-- **`TSTORE` does not change persistent storage.** -/
@[simp] theorem tstore_persistent (b : Banks) (s : Slot) (v : Nat) :
    (b.tstore s v).persistent = b.persistent := rfl

/-- **`SSTORE` does not change the transient bank.** -/
@[simp] theorem sstore_transient (b : Banks) (s : Slot) (v : Nat) :
    (b.sstore s v).transient = b.transient := rfl

/-- `TSTORE` writes the transient bank. -/
@[simp] theorem tstore_transient (b : Banks) (s : Slot) (v : Nat) :
    (b.tstore s v).transient = b.transient.tstore s v := rfl

/-- `SSTORE` writes the persistent bank. -/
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

/-- **Rollback restores the snapshot exactly**: whatever the frame did to the bank, its
revert gives back the state at the frame's entry. -/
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

/-- A frame's run keeps the snapshot stack. -/
theorem Frame.snaps {t t' : TState} (h : Frame t t') : t'.snaps = t.snaps := by
  induction h with
  | refl => rfl
  | tstore _ _ _ ih => exact ih
  | commit _ _ ih₁ ih₂ =>
    show (_ : TState).snaps.tail = _; rw [ih₂]; exact ih₁
  | rollback _ _ ih₁ ih₂ =>
    rename_i t₂ t₃ _ _
    rw [rollback_of_snaps t₂ t₃ (by rw [ih₂]; rfl)]; exact ih₁

/-- **Nested frames.**  A frame that begins, runs any balanced code (writes, inner frames that
return or revert) and reverts gives back the state at its entry. -/
theorem Frame.rollback_begin {t t' : TState} (h : Frame t.begin t') : t'.rollback = t :=
  rollback_of_snaps t t' h.snaps

/-- A frame that begins and reverts changes nothing. -/
@[simp] theorem rollback_begin (t : TState) : t.begin.rollback = t := rfl

/-- A write inside the frame keeps the frame's snapshot. -/
@[simp] theorem tstore_snaps (t : TState) (s : Slot) (v : Nat) :
    (t.tstore s v).snaps = t.snaps := rfl

/-- A frame that begins, writes and returns keeps the write and the outer snapshots. -/
@[simp] theorem commit_begin_tstore (t : TState) (s : Slot) (v : Nat) :
    (t.begin.tstore s v).commit = t.tstore s v := rfl

/-- **The transaction end resets the bank to all zero.** -/
@[simp] theorem endTx_tload (t : TState) (s : Slot) : t.endTx.bank.tload s = 0 := rfl

end TState

/-! ## The representation of transient roots -/

/-- `ReprTransient C L b stor`: every transient root of `C` (`Contract.transientRoots`) is laid
out in the transient bank `b` at its slot, as `ReprStore` lays a root out in persistent
storage.  Persistent roots are not constrained here: they live in the other bank. -/
def ReprTransient (C : Contract) (L : Nat) (b : TBank) (stor : Solidity.Storage C) : Prop :=
  ∀ r T (h : C.rootType r = some T), r ∈ C.transientRoots →
    ReprAt b.words L T (rootSlot C r) (stor.get h)

/-- `ReprAt.mono` for every transient root. -/
theorem ReprTransient.mono {C : Contract} {L L' : Nat} {b : TBank} {stor : Solidity.Storage C}
    (h : ReprTransient C L b stor) (hL : L ≤ L') : ReprTransient C L' b stor :=
  fun r T hr ht => (h r T hr ht).mono hL

/-- `ReprTransient` reads only the transient roots of the typed storage. -/
theorem ReprTransient.congr {C : Contract} {L : Nat} {b : TBank} {stor stor' : Solidity.Storage C}
    (h : ReprTransient C L b stor)
    (he : ∀ r T (hr : C.rootType r = some T), r ∈ C.transientRoots →
      stor'.get hr = stor.get hr) :
    ReprTransient C L b stor' :=
  fun r T hr ht => (he r T hr ht) ▸ h r T hr ht

/-- **A transient root write keeps the representation.**  Write `v` at the transient root `r`
of the typed storage; a bank that represents `v` at `r`'s slot and keeps every slot outside
it represents the new storage. -/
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

/-- **Reset establishes the representation**: the empty bank represents the typed storage
after the transaction entry's reset of the transient roots (`Storage.resetTransient`). -/
theorem ReprTransient.reset {C : Contract} {L : Nat} (hL : 0 < L) (b : TBank)
    (stor : Solidity.Storage C) :
    ReprTransient C L b.reset (Storage.resetTransient stor) := fun r T hr ht => by
  rw [Storage.resetTransient_get stor hr, if_pos ht]
  exact initStorage_repr C hL r T hr

/-- The empty bank represents a fresh contract's storage. -/
theorem ReprTransient.init {C : Contract} {L : Nat} (hL : 0 < L) :
    ReprTransient C L .empty (Storage.init C) :=
  fun r T hr _ => initStorage_repr C hL r T hr

/-- A persistent write leaves the transient representation: `SSTORE` touches no transient
root's slot because it does not touch the bank. -/
theorem ReprTransient.sstore {C : Contract} {L : Nat} {b : Banks} {stor : Solidity.Storage C}
    (h : ReprTransient C L b.transient stor) (s : Slot) (v : Nat) :
    ReprTransient C L (b.sstore s v).transient stor := h

/-- A frame revert restores the representation the frame began with. -/
theorem ReprTransient.rollback {C : Contract} {L : Nat} {t t' : TState}
    {stor : Solidity.Storage C} (h : ReprTransient C L t.bank stor)
    (hs : t'.snaps = t.bank :: t.snaps) : ReprTransient C L t'.rollback.bank stor := by
  rw [TState.rollback_of_snaps t t' hs]; exact h

end Evm
end Solidity
