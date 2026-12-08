import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StatePrimitives

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.StatePrimitives
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (s : StageState E Γ) (l : SLocals E.layout Γ) :
    (SM.locals : SM E Γ _).run s = (.ok s.core.active.values, s) ∧
      (SM.setLocals l).run s = (.ok (), { s with core :=
        { s.core with active := { s.core.active with values := l } } }) :=
  ⟨sm_locals_run s, sm_setLocals_run l s⟩

example (E : Env) (s : StageState E Γ) (i : Source.Idx Γ τ) (v : Candidate.SVal E.layout τ) :
    (SM.getLocal i).run s = (.ok (s.core.active.values.get i), s) ∧
      (SM.setLocal i v).run s = (.ok (), { s with core :=
        { s.core with active := { s.core.active with values := s.core.active.values.set i v } } }) :=
  ⟨sm_getLocal_run i s, sm_setLocal_run i v s⟩

/-- Pending value 256 stays pending at uint8; no narrowing or backing-local fallback. -/
example (E : Env) (s : StageState E [.int .u8]) :
    let v : Candidate.SVal E.layout (.int .u8) := .wideInt false (.int 256 (by decide))
    (SM.setLocal .here v >>= fun _ => SM.getLocal .here).run s =
      (.ok v, { s with core := { s.core with active := s.core.active.set .here v } }) :=
  sm_setLocal_get .here (.wideInt false (.int 256 (by decide))) s

example (E : Env) (s : StageState E Γ) (l : SLocals E.layout Γ) :
    (SM.setLocals l >>= fun _ => SM.locals).run s =
      (.ok l, { s with core := { s.core with active := s.core.active.withValues l } }) :=
  sm_setLocals_get l s

/-- Refusal after the actual local update retains the update and the full capture frame. -/
example (E : Env) (s : StageState E Γ) (i : Source.Idx Γ τ) (v : Candidate.SVal E.layout τ)
    (f : CheckFailure E) :
    (SM.setLocal i v >>= fun _ => (SM.halt (.refused f) : SM E Γ Unit)).run s =
      (.error (.refused f), { s with core := { s.core with active := s.core.active.set i v } }) :=
  sm_setLocal_halt i v (.refused f) s

example (E : Env) (s : StageState E Γ) (mark : Nat × Nat) :
    (SM.rollback mark).run s = (.ok (), { s with core := s.core.rollback mark }) :=
  sm_rollback_run mark s

/-- Rollback retains all installed pending locals/captures, heaps, resource fields and history. -/
example (E : Env) (s : StageState E Γ) (mark : Nat × Nat) :
    (SM.rollback mark).run s = (.ok (), { s with core :=
      { s.core with
        backing := { s.core.backing with
          ex := (s.core.journal.rollback mark.1).backing
          logs := s.core.backing.logs.drop (s.core.backing.logs.length - mark.2) }
        accounts := (s.core.journal.rollback mark.1).accounts
        transients := (s.core.journal.rollback mark.1).transients
        undo := (s.core.journal.rollback mark.1).undo } }) := sm_rollback_exact mark s

/-- Compare the returned value of the actual Source local-read branch. -/
example (E : Env) (F : Fr) (l : Locals E.layout Γ) (s : St E)
    (i : Source.Idx Γ τ) (history : History E n) :
    (SM.getLocal i).run ⟨.ofSource l s, n, history⟩ =
      (((Source.readLoc F (.local i)).run (l, s)).1.map embed |>.mapError StageHalt.source,
        ⟨.ofSource l s, n, history⟩) := by
  change (SM.getLocal i).run _ = (.ok (embed (l.get i)), _)
  exact sm_getLocal_original i l s history

/-- Compare the complete actual Source local-write result, retaining the original entry snapshot. -/
example (E : Env) (F : Fr) (fuel : Nat) (l : Locals E.layout Γ) (s : St E)
    (i : Source.Idx Γ τ) (v : Source.Val E.layout τ) (history : History E n) :
    let result := (Source.writeLoc F fuel (.local i) v).run (l, s)
    (SM.setLocal i (embed v)).run ⟨.ofSource l s, n, history⟩ =
      (result.1.mapError StageHalt.source,
       ⟨{ StateCore.ofSource result.2.1 result.2.2 with originalSnapshot := ⟨Γ, l, s⟩ },
        n, history⟩) := by
  change (SM.setLocal i (embed v)).run _ = (.ok (), _)
  exact sm_setLocal_original i v l s history

/-- The actual Source rollback ignores the heap saved in the mark; current heap survives. -/
example (E : Env) (l : Locals E.layout Γ) (s : St E)
    (m : Nat × Nat × Source.Heap E.layout) (history : History E n) :
    let result := (Source.rollbackTo m : EM E Γ Unit).run (l, s)
    (SM.rollback (m.1, m.2.1)).run ⟨.ofSource l s, n, history⟩ =
      (result.1.mapError StageHalt.source,
       ⟨{ StateCore.ofSource result.2.1 result.2.2 with originalSnapshot := ⟨Γ, l, s⟩ },
        n, history⟩) := by
  rw [sm_rollback_run, core_rollback_original]
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.StatePrimitives
