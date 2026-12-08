import Solidity.Correctness.Lowering.Total.OperationOverflowReference.LocalFrames
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.HeapSpaces
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Rollback

/-! Current effective state assembly; no execution/history/observation correspondence claim. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

structure StateCore (E : Source.Env) (Γ : Source.RCtx) where
  originalSnapshot : Σ Δ, Source.Locals E.layout Δ × Source.St E
  backing : Source.St E
  active : LocalFrame E Γ
  suspended : List (Σ Δ, LocalFrame E Δ)
  fnLocals : Σ Δ, SLocals E.layout Δ
  accounts : Accounts E
  transients : Transients E
  heaps : List (Nat × HeapView E)
  activeHeap : Nat
  nextHeap : Nat
  nextInvocation : Nat
  undo : List (OverlayUndo E)

def StateCore.ofSource (l : Source.Locals E.layout Γ) (s : Source.St E) : StateCore E Γ :=
  { originalSnapshot := ⟨Γ, l, s⟩, backing := s, active := .ofLocals 0 l, suspended := [],
    fnLocals := ⟨s.fnLocals.1, embedLocals s.fnLocals.2⟩,
    accounts := [], transients := [], heaps := (HeapSpaces.ofHeap s.heap).heaps,
    activeHeap := 0, nextHeap := 1, nextInvocation := 1, undo := [] }

def StateCore.journal (s : StateCore E Γ) : JournalView E :=
  ⟨s.backing.ex, s.accounts, s.transients, s.undo⟩

def StateCore.setJournal (s : StateCore E Γ) (j : JournalView E) : StateCore E Γ :=
  { s with
    backing := { s.backing with ex := j.backing }
    accounts := j.accounts
    transients := j.transients
    undo := j.undo }

def StateCore.spaces (s : StateCore E Γ) : HeapSpaces E :=
  ⟨s.heaps, s.activeHeap, s.nextHeap⟩

def StateCore.setSpaces (s : StateCore E Γ) (h : HeapSpaces E) : StateCore E Γ :=
  { s with heaps := h.heaps, activeHeap := h.active, nextHeap := h.next }

/-- Journal/log rollback only: neither heap restoration nor frame/capture cleanup. -/
def StateCore.rollback (s : StateCore E Γ) (mark : Nat × Nat) : StateCore E Γ :=
  let reached := rollbackFields s.journal s.backing.logs mark
  let updated := s.setJournal reached.1
  { updated with backing := { updated.backing with logs := reached.2 } }

theorem core_original_snapshot (l : Source.Locals E.layout Γ) (s : Source.St E) :
    (StateCore.ofSource l s).originalSnapshot = ⟨Γ, l, s⟩ := rfl

theorem core_original_views (l : Source.Locals E.layout Γ) (s : Source.St E) :
    (StateCore.ofSource l s).journal = .ofExec s.ex ∧
      (StateCore.ofSource l s).spaces = .ofHeap s.heap := ⟨rfl, rfl⟩

theorem core_journal_set (s : StateCore E Γ) (j : JournalView E) :
    (s.setJournal j).journal = j := rfl

theorem core_journal_self (s : StateCore E Γ) : s.setJournal s.journal = s := rfl

theorem core_spaces_set (s : StateCore E Γ) (h : HeapSpaces E) :
    (s.setSpaces h).spaces = h := rfl

theorem core_spaces_self (s : StateCore E Γ) : s.setSpaces s.spaces = s := rfl

theorem core_updates_commute (s : StateCore E Γ) (j : JournalView E) (h : HeapSpaces E) :
    (s.setJournal j).setSpaces h = (s.setSpaces h).setJournal j := rfl

theorem core_journal_retained (s : StateCore E Γ) (j : JournalView E) :
    (s.setJournal j).originalSnapshot = s.originalSnapshot ∧
      (s.setJournal j).active = s.active ∧ (s.setJournal j).suspended = s.suspended ∧
      (s.setJournal j).fnLocals = s.fnLocals ∧ (s.setJournal j).spaces = s.spaces ∧
      (s.setJournal j).nextInvocation = s.nextInvocation := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem core_spaces_retained (s : StateCore E Γ) (h : HeapSpaces E) :
    (s.setSpaces h).originalSnapshot = s.originalSnapshot ∧
      (s.setSpaces h).backing = s.backing ∧ (s.setSpaces h).active = s.active ∧
      (s.setSpaces h).suspended = s.suspended ∧ (s.setSpaces h).fnLocals = s.fnLocals ∧
      (s.setSpaces h).journal = s.journal ∧ (s.setSpaces h).nextInvocation = s.nextInvocation :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem core_rollback_fields (s : StateCore E Γ) (mark : Nat × Nat) :
    ((s.rollback mark).journal, (s.rollback mark).backing.logs) =
      rollbackFields s.journal s.backing.logs mark := rfl

/-- Complete returned core: every field outside the journal and log update is retained. -/
theorem core_rollback_exact (s : StateCore E Γ) (mark : Nat × Nat) :
    s.rollback mark =
      { s with
        backing := { s.backing with
          ex := (s.journal.rollback mark.1).backing
          logs := s.backing.logs.drop (s.backing.logs.length - mark.2) }
        accounts := (s.journal.rollback mark.1).accounts,
        transients := (s.journal.rollback mark.1).transients,
        undo := (s.journal.rollback mark.1).undo } := rfl

/-- Original rollback changes current state while keeping the actual entry snapshot immutable. -/
theorem core_rollback_original (l : Source.Locals E.layout Γ) (s : Source.St E)
    (mark : Nat × Nat) :
    (StateCore.ofSource l s).rollback mark =
      { StateCore.ofSource l { s with
          ex := s.ex.undoN (s.ex.journal.length - mark.1)
          logs := s.logs.drop (s.logs.length - mark.2) } with
        originalSnapshot := ⟨Γ, l, s⟩ } := by
  unfold StateCore.rollback
  have hj : (StateCore.ofSource l s).journal = JournalView.ofExec s.ex := rfl
  rw [hj]
  rw [rollback_original_fields]
  rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
