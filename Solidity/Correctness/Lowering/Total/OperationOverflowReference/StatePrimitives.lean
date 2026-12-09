import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes

/-! Closed installed-local and journal/log primitives; recording and scope cleanup remain separate. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

/-- Read the installed staged locals, not backing or function-entry locals. -/
def SM.locals : SM E Γ (SLocals E.layout Γ) :=
  ExceptT.mk fun s => (.ok s.core.active.values, s)

def SM.setLocals (l : SLocals E.layout Γ) : SM E Γ Unit :=
  ExceptT.mk fun s => (.ok (), { s with core :=
    { s.core with active := s.core.active.withValues l } })

def SM.getLocal (i : Source.Idx Γ τ) : SM E Γ (SVal E.layout τ) :=
  ExceptT.mk fun s => (.ok (s.core.active.values.get i), s)

/-- The caller has already evaluated the value and resolved the typed local index. -/
def SM.setLocal (i : Source.Idx Γ τ) (v : SVal E.layout τ) : SM E Γ Unit :=
  ExceptT.mk fun s => (.ok (), { s with core :=
    { s.core with active := s.core.active.set i v } })

/-- Explicit rollback invocation, not an implicit policy for any halt constructor. -/
def SM.rollback (mark : Nat × Nat) : SM E Γ Unit :=
  ExceptT.mk fun s => (.ok (), { s with core := s.core.rollback mark })

theorem sm_locals_run (s : StageState E Γ) :
    (SM.locals : SM E Γ _).run s = (.ok s.core.active.values, s) := rfl

theorem sm_setLocals_run (l : SLocals E.layout Γ) (s : StageState E Γ) :
    (SM.setLocals l).run s =
      (.ok (), { s with core := { s.core with active :=
        { s.core.active with values := l } } }) := rfl

theorem sm_getLocal_run (i : Source.Idx Γ τ) (s : StageState E Γ) :
    (SM.getLocal i).run s = (.ok (s.core.active.values.get i), s) := rfl

theorem sm_setLocal_run (i : Source.Idx Γ τ) (v : SVal E.layout τ)
    (s : StageState E Γ) :
    (SM.setLocal i v).run s = (.ok (), { s with core :=
      { s.core with active := { s.core.active with values := s.core.active.values.set i v } } }) := rfl

theorem sm_setLocal_get (i : Source.Idx Γ τ) (v : SVal E.layout τ)
    (s : StageState E Γ) :
    (SM.setLocal i v >>= fun _ => SM.getLocal i).run s =
      (.ok v, { s with core := { s.core with active := s.core.active.set i v } }) := by
  rw [sm_bind_run, sm_setLocal_run]
  simp only [sm_getLocal_run, LocalFrame.set, get_set]

theorem sm_setLocals_get (l : SLocals E.layout Γ) (s : StageState E Γ) :
    (SM.setLocals l >>= fun _ => SM.locals).run s =
      (.ok l, { s with core := { s.core with active := s.core.active.withValues l } }) := by
  rw [sm_bind_run, sm_setLocals_run]
  rfl

theorem sm_setLocal_halt (i : Source.Idx Γ τ) (v : SVal E.layout τ)
    (h : StageHalt E) (s : StageState E Γ) :
    (SM.setLocal i v >>= fun _ => (SM.halt h : SM E Γ α)).run s =
      (.error h, { s with core := { s.core with active := s.core.active.set i v } }) := by
  rw [sm_bind_run, sm_setLocal_run]
  rfl

theorem sm_rollback_run (mark : Nat × Nat) (s : StageState E Γ) :
    (SM.rollback mark).run s = (.ok (), { s with core := s.core.rollback mark }) := rfl

/-- Exact primitive-state update; no retained history is replayed or erased. -/
theorem sm_rollback_exact (mark : Nat × Nat) (s : StageState E Γ) :
    (SM.rollback mark).run s = (.ok (), { s with core :=
      { s.core with
        backing := { s.core.backing with
          ex := (s.core.journal.rollback mark.1).backing
          logs := s.core.backing.logs.drop (s.core.backing.logs.length - mark.2) }
        accounts := (s.core.journal.rollback mark.1).accounts
        transients := (s.core.journal.rollback mark.1).transients
        undo := (s.core.journal.rollback mark.1).undo } }) := by
  rw [sm_rollback_run, core_rollback_exact]

theorem sm_getLocal_original (i : Source.Idx Γ τ) (l : Source.Locals E.layout Γ)
    (s : Source.St E) (history : History E n) :
    (SM.getLocal i).run ⟨.ofSource l s, n, history⟩ =
      (.ok (embed (l.get i)), ⟨.ofSource l s, n, history⟩) := by
  rw [sm_getLocal_run]
  simp only [StateCore.ofSource, LocalFrame.ofLocals, get_embedLocals]

/-- Original update compatibility keeps the actual entry snapshot, not a resnapshot of the result. -/
theorem sm_setLocal_original (i : Source.Idx Γ τ) (v : Source.Val E.layout τ)
    (l : Source.Locals E.layout Γ) (s : Source.St E) (history : History E n) :
    (SM.setLocal i (embed v)).run ⟨.ofSource l s, n, history⟩ =
      (.ok (), ⟨{ StateCore.ofSource (l.set i v) s with originalSnapshot := ⟨Γ, l, s⟩ },
        n, history⟩) := by
  rw [sm_setLocal_run]
  simp only [StateCore.ofSource, LocalFrame.ofLocals, set_embedLocals]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
