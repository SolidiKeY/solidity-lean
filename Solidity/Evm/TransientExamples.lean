import Solidity.Evm.Transient
import Solidity.Semantics.RunFuel

/-!
# The transient bank on `uint transient t; t = 7;`

The RedTeam witness `Examples/RedTeam/Backend/TransientSstore.lean` compiles `t = 7;` for
`uint transient t;` to an `SSTORE`.  Here the same contract and statement go through the bank of
`Evm/Transient.lean`, as EIP-1153 and solc place them: the write is taken to be a `TSTORE` at
`t`'s slot (`after`, written here by hand: the compiler does not emit it yet),
`TLOAD` reads `7` back, persistent slot `0` still reads `0`, the representation holds after the
root write, and the value does not outlive the transaction.  The revert control: a frame that
writes `7` and reverts leaves the bank as it found it.
-/

namespace Solidity.Evm.TransientExamples

open Solidity Solidity.Evm

/-- `uint transient t;` (the RedTeam witness's `C`). -/
def C : Contract := { vars := [("t", .prim .uint)], transientRoots := ["t"] }

/-- `t = 7;` (the RedTeam witness's `P`). -/
def P : Prog C [] [] := .cons (.assign (.root "t" rfl) (.val (.simple (.lit 7 rfl)))) .nil

theorem hT : C.rootType "t" = some (.prim .uint) := rfl

theorem t_transient : "t" ∈ C.transientRoots := by decide

/-- `t`'s slot: `0`, in the transient bank. -/
theorem slot_t : rootSlot C "t" = .root 0 := rfl

/-- The typed value `7`. -/
def seven : SVal (.prim .uint) := .prim ⟨7, rfl⟩

/-- The machine side of `t = 7;`: `TSTORE` of `7` at `t`'s slot, the persistent bank as it was. -/
def after (b : Banks) : Banks := b.tstore (rootSlot C "t") 7

/-- `TLOAD t` reads `7` after the write. -/
example (b : Banks) : (after b).transient.tload (rootSlot C "t") = 7 := by
  simp only [after, Banks.tstore_transient, TBank.tload_tstore_same]; decide

/-- Persistent slot `0` is untouched: a fresh contract's storage still reads `0` there. -/
example : (after ⟨WordStore.zero, .empty⟩).persistent (.root 0) = 0 := rfl

/-- The persistent bank as a whole is the one before the write. -/
example (b : Banks) : (after b).persistent = b.persistent := rfl

/-- The typed run of `t = 7;` from a fresh contract: storage with `t = 7`. -/
theorem run_P :
    ∃ o, Prog.run (State.init C) P = .ok o ∧ o.st.storage = (Storage.init C).set hT seven :=
  ⟨_, rfl, rfl⟩

/-- A `TSTORE` of `7` at `t`'s slot keeps the transient representation of `t := 7`. -/
theorem repr_write {b : TBank} {stor : Storage C} (h : ReprTransient C 1 b stor) :
    ReprTransient C 1 (b.tstore (rootSlot C "t") 7) (stor.set hT seven) :=
  h.write hT t_transient (.prim ⟨⟨7, by decide⟩, rfl, rfl⟩)
    (fun _ hx => TBank.tload_tstore_other _ _ fun e => hx (e ▸ .prim))

/-- **`t = 7;` through the bank.**  From a fresh contract and an empty bank, the typed run of
`P` ends in a storage the bank after `TSTORE 7` at `t`'s slot represents; `TLOAD` reads `7`
there, and the persistent bank is the one before (slot `0` still `0`). -/
theorem P_through_bank :
    ∃ o, Prog.run (State.init C) P = .ok o ∧
      ReprTransient C 1 (after ⟨WordStore.zero, .empty⟩).transient o.st.storage ∧
      (after ⟨WordStore.zero, .empty⟩).transient.tload (rootSlot C "t") = 7 ∧
      (after ⟨WordStore.zero, .empty⟩).persistent (rootSlot C "t") = 0 := by
  obtain ⟨o, hr, hs⟩ := run_P
  exact ⟨o, hr, hs ▸ repr_write (ReprTransient.init Nat.one_pos), by decide, rfl⟩

/-- The same after a transaction-entry reset of any storage. -/
theorem repr_after_reset (stor : Storage C) :
    ReprTransient C 1 (TBank.empty.reset.tstore (rootSlot C "t") 7)
      ((Storage.resetTransient stor).set hT seven) :=
  repr_write (ReprTransient.reset Nat.one_pos _ stor)

/-- The value does not outlive the transaction: after its end `t`'s slot reads `0`. -/
example (t : TState) :
    (TState.endTx (t.tstore (rootSlot C "t") 7)).bank.tload (rootSlot C "t") = 0 :=
  rfl

/-- **Revert control.**  A frame that writes `t = 7` and reverts restores the bank: `t` reads
`0` again, and the representation of the storage before the frame holds. -/
example : (TState.init.begin.tstore (rootSlot C "t") 7).rollback.bank.tload
    (rootSlot C "t") = 0 := rfl

example (stor : Storage C) (h : ReprTransient C 1 TState.init.bank stor) :
    ReprTransient C 1 (TState.init.begin.tstore (rootSlot C "t") 7).rollback.bank stor :=
  h.rollback rfl

/-- The control's other half: without the revert, the write stays. -/
example : (TState.init.begin.tstore (rootSlot C "t") 7).commit.bank.tload
    (rootSlot C "t") = 7 := by
  rw [TState.commit_begin_tstore]; decide

/-- The top-level message is a frame: its revert gives back the empty bank. -/
example : (TState.start.tstore (rootSlot C "t") 7).rollback = TState.init := rfl

/-- Nested control: an inner frame writes `7` and returns, an outer frame then reverts; the
outer revert undoes the inner write too (the specs' snapshot per message). -/
example : ((TState.start.begin.begin.tstore (rootSlot C "t") 7).commit.rollback.bank.tload
    (rootSlot C "t")) = 0 := rfl

/-- The same through `Frame`: any balanced run inside the outer frame is undone. -/
example : (TState.start.begin.begin.tstore (rootSlot C "t") 7).commit.rollback = TState.start :=
  TState.Frame.rollback_begin (.commit (.refl _) (.tstore _ _ (.refl _)))

/-- Word bounds and the other single-bank laws, on this contract. -/
example (b : TBank) : (b.tstore (rootSlot C "t") 7).tload (rootSlot C "t") = 7 :=
  TBank.tload_tstore_same_of_lt _ _ (by decide)

example (b : TBank) : b.tload (rootSlot C "t") < W := TBank.tload_lt _ _

example : TBank.empty.tload (rootSlot C "t") = 0 := TBank.tload_empty _

/-- A write then the reset is the empty bank, key by key. -/
example (b : TBank) : (b.tstore (rootSlot C "t") 7).reset = TBank.empty :=
  TBank.ext fun s => TBank.tload_reset _ s

/-- An `SSTORE` of persistent slot `0` writes that slot and keeps the transient
representation of `t`. -/
example (b : Banks) : (b.sstore (.root 0) 1).persistent (.root 0) = 1 := by
  rw [Banks.sstore_persistent, WordStore.write_same]; decide

example (b : Banks) (stor : Storage C) (h : ReprTransient C 1 b.transient stor) :
    ReprTransient C 2 (b.sstore (.root 0) 1).transient stor :=
  (h.sstore _ _).mono (by decide)

/-- The representation reads only the transient roots: `t` itself here. -/
example (b : TBank) (stor : Storage C) (h : ReprTransient C 1 b stor) :
    ReprTransient C 1 b (stor.set hT (stor.get hT)) :=
  h.congr fun r T hr ht => by
    obtain rfl : r = "t" := List.mem_singleton.1 ht
    obtain rfl : T = .prim .uint := Option.some.inj (hr.symm.trans hT)
    exact SFields.get_set_same _ _ _

/-- A write inside a frame keeps the snapshots. -/
example : (TState.start.tstore (rootSlot C "t") 7).snaps = TState.start.snaps :=
  TState.tstore_snaps _ _ _

-- Reject any dependency outside Lean's three standard logical axioms.
open Lean Elab Command in
run_elab do
  for target in [``P_through_bank, ``repr_after_reset, ``ReprTransient.init,
      ``ReprTransient.write, ``ReprTransient.reset,
      ``ReprTransient.rollback, ``TState.rollback_of_snaps, ``TState.Frame.rollback_begin,
      ``TBank.tload_tstore_same,
      ``TBank.tload_tstore_other, ``Banks.tstore_persistent, ``Banks.sstore_transient,
      ``TBank.tload_reset, ``TState.endTx_tload] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Evm.TransientExamples
