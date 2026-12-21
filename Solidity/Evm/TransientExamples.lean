import Solidity.Evm.Transient
import Solidity.Semantics.RunFuel

/-!
The RedTeam `TransientSstore` witness compiles `uint transient t; t = 7;` to
`SSTORE`. Here `after` models the intended `TSTORE` by hand: the compiler does
not emit it yet. The typed run corresponds to the transient bank while persistent
storage stays separate. Transaction entry and end reset transient state; nested
rollback restores snapshots. Values are word-bounded, and representation covers
only transient roots. The final audit checks logical dependencies.
-/

namespace Solidity.Evm.TransientExamples

open Solidity Solidity.Evm

def C : Contract := { vars := [("t", .prim .uint)], transientRoots := ["t"] }

def P : Prog C [] [] := .cons (.assign (.root "t" rfl) (.val (.simple (.lit 7 rfl)))) .nil

theorem hT : C.rootType "t" = some (.prim .uint) := rfl

theorem t_transient : "t" ∈ C.transientRoots := by decide

theorem slot_t : rootSlot C "t" = .root 0 := rfl

def seven : SVal (.prim .uint) := .prim ⟨7, rfl⟩

def after (b : Banks) : Banks := b.tstore (rootSlot C "t") 7

example (b : Banks) : (after b).transient.tload (rootSlot C "t") = 7 := by
  simp only [after, Banks.tstore_transient, TBank.tload_tstore_same]; decide

example : (after ⟨WordStore.zero, .empty⟩).persistent (.root 0) = 0 := rfl

example (b : Banks) : (after b).persistent = b.persistent := rfl

theorem run_P :
    ∃ o, Prog.run (State.init C) P = .ok o ∧ o.st.storage = (Storage.init C).set hT seven :=
  ⟨_, rfl, rfl⟩

theorem repr_write {b : TBank} {stor : Storage C} (h : ReprTransient C 1 b stor) :
    ReprTransient C 1 (b.tstore (rootSlot C "t") 7) (stor.set hT seven) :=
  h.write hT t_transient (.prim ⟨⟨7, by decide⟩, rfl, rfl⟩)
    (fun _ hx => TBank.tload_tstore_other _ _ fun e => hx (e ▸ .prim))

theorem P_through_bank :
    ∃ o, Prog.run (State.init C) P = .ok o ∧
      ReprTransient C 1 (after ⟨WordStore.zero, .empty⟩).transient o.st.storage ∧
      (after ⟨WordStore.zero, .empty⟩).transient.tload (rootSlot C "t") = 7 ∧
      (after ⟨WordStore.zero, .empty⟩).persistent (rootSlot C "t") = 0 := by
  obtain ⟨o, hr, hs⟩ := run_P
  exact ⟨o, hr, hs ▸ repr_write (ReprTransient.init Nat.one_pos), by decide, rfl⟩

theorem repr_after_reset (stor : Storage C) :
    ReprTransient C 1 (TBank.empty.reset.tstore (rootSlot C "t") 7)
      ((Storage.resetTransient stor).set hT seven) :=
  repr_write (ReprTransient.reset Nat.one_pos _ stor)

example (t : TState) :
    (TState.endTx (t.tstore (rootSlot C "t") 7)).bank.tload (rootSlot C "t") = 0 :=
  rfl

example : (TState.init.begin.tstore (rootSlot C "t") 7).rollback.bank.tload
    (rootSlot C "t") = 0 := rfl

example (stor : Storage C) (h : ReprTransient C 1 TState.init.bank stor) :
    ReprTransient C 1 (TState.init.begin.tstore (rootSlot C "t") 7).rollback.bank stor :=
  h.rollback rfl

example : (TState.init.begin.tstore (rootSlot C "t") 7).commit.bank.tload
    (rootSlot C "t") = 7 := by
  rw [TState.commit_begin_tstore]; decide

example : (TState.start.tstore (rootSlot C "t") 7).rollback = TState.init := rfl

example : ((TState.start.begin.begin.tstore (rootSlot C "t") 7).commit.rollback.bank.tload
    (rootSlot C "t")) = 0 := rfl

example : (TState.start.begin.begin.tstore (rootSlot C "t") 7).commit.rollback = TState.start :=
  TState.Frame.rollback_begin (.commit (.refl _) (.tstore _ _ (.refl _)))

example (b : TBank) : (b.tstore (rootSlot C "t") 7).tload (rootSlot C "t") = 7 :=
  TBank.tload_tstore_same_of_lt _ _ (by decide)

example (b : TBank) : b.tload (rootSlot C "t") < W := TBank.tload_lt _ _

example : TBank.empty.tload (rootSlot C "t") = 0 := TBank.tload_empty _

example (b : TBank) : (b.tstore (rootSlot C "t") 7).reset = TBank.empty :=
  TBank.ext fun s => TBank.tload_reset _ s

example (b : Banks) : (b.sstore (.root 0) 1).persistent (.root 0) = 1 := by
  rw [Banks.sstore_persistent, WordStore.write_same]; decide

example (b : Banks) (stor : Storage C) (h : ReprTransient C 1 b.transient stor) :
    ReprTransient C 2 (b.sstore (.root 0) 1).transient stor :=
  (h.sstore _ _).mono (by decide)

example (b : TBank) (stor : Storage C) (h : ReprTransient C 1 b stor) :
    ReprTransient C 1 b (stor.set hT (stor.get hT)) :=
  h.congr fun r T hr ht => by
    obtain rfl : r = "t" := List.mem_singleton.1 ht
    obtain rfl : T = .prim .uint := Option.some.inj (hr.symm.trans hT)
    exact SFields.get_set_same _ _ _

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
