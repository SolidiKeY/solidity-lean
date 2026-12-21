import Solidity.Evm.Machine
import Solidity.Source.World

/-! G39 numeric transient target state. Persistent/memory state remains the
existing Evm.Machine; the separate bank is owner-indexed, never its WordStore.
Journal snapshots are target writes, not a substitute for Source's journal. -/
namespace Solidity.Backend.Transient
open Solidity.Roadmap (Address)
abbrev Word := Roadmap.Word
abbrev Bank := Address → Word → Word

def empty : Bank := fun _ _ => ⟨0,by decide⟩
def put (bank : Bank) (owner : Address) (key value : Word) : Bank :=
  fun a k => if a=owner ∧ k=key then value else bank a k



structure Entry where
  owner : Address
  key : Word
  old : Word
structure State where
  machine : Evm.Machine
  bank : Bank
  journal : List Entry

def write (s : State) (a : Address) (k v : Word) : State :=
  ⟨s.machine,put s.bank a k v,⟨a,k,s.bank a k⟩::s.journal⟩
def undo (s : State) : State :=
  match s.journal with
  | [] => s
  | e::tail => ⟨s.machine,put s.bank e.owner e.key e.old,tail⟩
def undoN : Nat → State → State
  | 0,s => s
  | n+1,s => undoN n (undo s)
def rollback (mark : Nat) (s : State) : State := undoN (s.journal.length-mark) s




end Solidity.Backend.Transient
