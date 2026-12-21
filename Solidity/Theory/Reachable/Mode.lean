import Solidity.Calculus.Lifetime


namespace Solidity.Reachable

open Lifetime

variable {C : Contract} {D A : Type}

def _root_.Solidity.Lifetime.System.refuses (M : System C D A) (a : A) (tx : TTx) : Bool :=
  !M.payable a && tx.msgValue.1 != 0

def EntryState (M : System C D A) (σ : State C []) : Prop :=
  ∃ s tx a, Reachable M s ∧ s.accepts tx ∧ M.refuses a tx = false ∧ M.allowCall s a tx ∧
    s.enter tx = .ok σ

inductive StartMode (C : Contract) (D A : Type) where
  | any
  | reachable (M : System C D A)

def ValidStart : StartMode C D A → Fml C [] → Prop
  | .any, φ => Fml.Valid φ
  | .reachable M, φ => ∀ σ, EntryState M σ → holds σ φ




theorem ValidStart.of_invariant {M : System C D A} {I : World C → Prop} {J φ : Fml C []}
    (hI : Invariant M I)
    (entry : ∀ s tx a σ, I s → s.accepts tx → M.refuses a tx = false → M.allowCall s a tx →
      s.enter tx = .ok σ → holds σ J)
    (h : Fml.Valid (.imp J φ)) : ValidStart (.reachable M) φ :=
  fun σ ⟨s, tx, a, hs, acc, g, al, en⟩ => h σ (entry s tx a σ (hI.always s hs) acc g al en)


theorem EntryState.storage {M : System C D A} {σ : State C []} (h : EntryState M σ) :
    ∃ s, Reachable M s ∧ σ.storage = Storage.resetTransient s.storage :=
  let ⟨s, _, _, hs, _, _, _, en⟩ := h
  ⟨s, hs, World.enter_storage en⟩


structure PersistentFml (C : Contract) where
  fml : Fml C []
  reads : ∀ σ σ' : State C [],
    Storage.resetTransient σ.storage = Storage.resetTransient σ'.storage →
      holds σ fml → holds σ' fml


def PersistentFml.At (J : PersistentFml C) (s : World C) : Prop := holds s.observe J.fml






end Solidity.Reachable
