import Solidity.Correctness.Panic.Preimages.Checks
import Solidity.Correctness.Panic.Preimages.Frames

/-! A call that writes the mapping entry `m[1]` and completes, and a transaction that writes it
and then panics.
Overview: `Solidity/Correctness/Panic/Preimages.lean`. -/

namespace Solidity.Correctness.Panic.Preimages.Checks

open Solidity.Semantics.Panic
open Solidity.Semantics.IntrinsicStorage
open SessionLaw (transact call)

def entry (body : Prog book [] []) : ContractWorld.Entry (catalog ()) Roadmap.Bytes :=
  ⟨[], body, fun _ => .ok [], false⟩

theorem start_enters (body : Prog book [] []) :
    world.resetTransient.storage? (⟨self⟩ : ContractWorld.Handle ()) = some start.storage ∧
    world.resetTransient.enter (k := ()) self context start.storage (entry body).payable =
      .ok start := ⟨rfl, rfl⟩

/-- The entry in the world's instance. -/
def committed (w : ContractWorld.World catalog) : Option Int :=
  (w.storage? (⟨self⟩ : ContractWorld.Handle ())).bind value

/-- **Write, then succeed**: the call commits `m[1] = 5`, and lists its hash input. -/
theorem write_lists : ∃ next,
    call world.resetTransient ⟨self⟩ (entry (.cons write .nil)) context = .ok (next, []) ∧
    committed next = some 5 ∧ encoded (.entry 1 0) ∈
      (callInputs world.resetTransient ⟨self⟩ (entry (.cons write .nil)) context).slots := by
  have run : (match call world.resetTransient ⟨self⟩ (entry (.cons write .nil)) context with
    | .ok (next, r) => decide (r = [] ∧ committed next = some 5)
    | .error _ => false) = true := by decide +kernel
  split at run
  · rename_i next r ran
    obtain ⟨rfl, five⟩ := of_decide_eq_true run
    obtain ⟨st, t, hs, ht, lists⟩ := call_lists ran
    refine ⟨next, ran, five, lists _ cell ?_ _ (by rw [cell_ancestry]; exact List.mem_cons_self ..)⟩
    rw [(start_enters .nil).1] at hs
    cases hs
    have : committed next = value t := by
      simp only [committed, ContractWorld.World.storage?, ht]; rfl
    show value t ≠ value start.storage
    rw [← this, five]; decide +kernel
  · cases run

/-- **Write, then panic**: the transaction halts with the code of a division by zero and the
entry is 0 again, but its hash input stays listed. -/
theorem panic_lists : ∃ origin,
    transact world (fun w => call w ⟨self⟩ (entry (.cons write (.cons divide .nil))) context) =
      (world.resetTransient, .error (.body (.intrinsic .divZero origin))) ∧
    committed world.resetTransient = some 0 ∧
    encoded (.entry 1 0) ∈ (callInputs world.resetTransient ⟨self⟩
      (entry (.cons write (.cons divide .nil))) context).slots := by
  have ran : ∃ origin, Run.program (.cons write (.cons divide .nil)) start =
      .error (.intrinsic .divZero origin) := by
    have code : (match Run.program (.cons write (.cons divide .nil)) start with
      | .error (.intrinsic c _) => decide (c = .divZero)
      | _ => false) = true := by decide +kernel
    split at code
    · rename_i ran; cases of_decide_eq_true code; exact ⟨_, ran⟩
    · cases code
  obtain ⟨origin, ran⟩ := ran
  have halted := SessionLaw.call_body_error (w := world.resetTransient) (r := ⟨self⟩)
    (ctx := context) (entry := entry (.cons write (.cons divide .nil))) rfl (start_enters .nil).1
    (start_enters .nil).2 ran
  have rolled : transact world (fun w => call w ⟨self⟩
      (entry (.cons write (.cons divide .nil))) context) =
      (world.resetTransient, .error (.body (.intrinsic .divZero origin))) := by
    simp only [transact, halted]
  have lists := (call_rollback (congrArg Prod.snd rolled)).2
  refine ⟨origin, rolled, by decide +kernel, ?_⟩
  have h : (match Run.stmt (write (Γ := [])) start with
    | .ok o => decide (value o.st.storage = some 5)
    | .error _ => false) = true := by decide +kernel
  split at h
  · rename_i o wrote
    refine lists _ _ o.st.storage rfl (start_enters .nil).1 (start_enters .nil).2 ?_ _ cell ?_ _
      (by rw [cell_ancestry]; exact List.mem_cons_self ..)
    · show passes (.cons write (.cons divide .nil)) start _
      rw [passes]
      exact .inr (.inr ⟨o, wrote, by rw [passes]; exact .inl rfl⟩)
    · show value o.st.storage ≠ value start.storage
      rw [of_decide_eq_true h]; decide +kernel
  · cases h

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.write_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms write_lists

/-- info: 'Solidity.Correctness.Panic.Preimages.Checks.panic_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms panic_lists

end Solidity.Correctness.Panic.Preimages.Checks
