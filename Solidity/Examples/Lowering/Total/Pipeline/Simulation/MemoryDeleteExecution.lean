import Solidity.Correctness.Lowering.Total.Pipeline.Simulation.MemoryDeleteExecution

/-! Kernel-checked deletion controls. These are intrinsic execution tests, not
Source equivalence or external EVM tests. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Simulation.MemoryDeleteExecution

open Correctness.Lowering.Total.Pipeline.Simulation.MemoryDeleteExecution

abbrev B : RefTy := .array (.prim .bool)
abbrev BB : RefTy := .array (.ref B)

/-- `bool[] memory b` initially contains one true element. -/
def primState : State StandardExample [.mem B] :=
  { storage := Storage.init StandardExample
    H := [B]
    heap := (⟨[true], by decide⟩, ())
    env := (some ⟨0, rfl⟩, ()) }

def primCell : MLoc StandardExample [.mem B] (.prim .bool) :=
  .index .dyn (.var .here rfl) (.simple (.lit 0 rfl))

/-- `delete b[0]` writes false, allocating nothing and preserving the local. -/
theorem primitive_control :
    TRun.deleteMem (.loc primCell) primState =
      .ok ⟨{ primState with heap := (⟨[false], by decide⟩, ()) }, List.prefix_refl _⟩ := by
  with_unfolding_all rfl

/-- `delete b` preserves the old true object, allocates an empty array, and rebinds b. -/
def varAfter : State StandardExample [.mem B] :=
  { storage := Storage.init StandardExample
    H := [B, B]
    heap := (⟨[true], by decide⟩, (⟨[], by decide⟩, ()))
    env := (some ⟨1, rfl⟩, ()) }

/-- `delete b` returns the complete allocation state and the actual prefix witness. -/
theorem variable_control : TRun.deleteMem (.var (.here : Idx [.mem B] (.mem B)) rfl) primState =
    .ok ⟨varAfter, ⟨[B], rfl⟩⟩ := by
  with_unfolding_all rfl

/-- Two objects: a true array and an outer array referring to it. -/
def refState : State StandardExample [.mem BB] :=
  { storage := Storage.init StandardExample
    H := [B, BB]
    heap := (⟨[true], by decide⟩, (⟨[⟨0, rfl⟩], by decide⟩, ()))
    env := (some ⟨1, rfl⟩, ()) }

def refCell : MLoc StandardExample [.mem BB] (.ref B) :=
  .index .dyn (.var .here rfl) (.simple (.lit 0 rfl))

/-- Old objects survive; the outer slot points at fresh empty object 2. -/
def refAfter : State StandardExample [.mem BB] :=
  { storage := Storage.init StandardExample
    H := [B, BB, B]
    heap := (⟨[true], by decide⟩, (⟨[⟨2, rfl⟩], by decide⟩, (⟨[], by decide⟩, ())))
    env := (some ⟨1, rfl⟩, ()) }

/-- `delete outer[0]` allocates, weakens the old address, writes, and keeps outer's identity. -/
theorem reference_control : TRun.deleteMem (.loc refCell) refState =
    .ok ⟨refAfter, ⟨[B], rfl⟩⟩ := by
  with_unfolding_all rfl

/-- `delete b[1]` has a valid receiver and index expression but an out-of-bounds write. -/
theorem primitive_write_failure :
    TRun.deleteMem (.loc (.index .dyn (.var (.here : Idx [.mem B] (.mem B)) rfl)
      (.simple (.lit 1 rfl)))) primState = .error .revert := by
  with_unfolding_all rfl

/-- `delete outer[1]` reaches allocation and then fails its weakened-address write. -/
theorem reference_write_failure :
    TRun.deleteMem (.loc (.index .dyn (.var (.here : Idx [.mem BB] (.mem BB)) rfl)
      (.simple (.lit 1 rfl)))) refState = .error .revert := by
  with_unfolding_all rfl

/-- An unset receiver fails before allocation or index evaluation. -/
theorem unset_receiver_failure :
    TRun.deleteMem (.loc primCell) (primState.setLocal .here none) = .error .revert := by
  with_unfolding_all rfl

/-- Deleting the unset variable itself succeeds: it does not read the previous reference. -/
theorem unset_variable_success :
    TRun.deleteMem (.var (.here : Idx [.mem B] (.mem B)) rfl)
      (primState.setLocal .here none) = .ok ⟨varAfter, ⟨[B], rfl⟩⟩ := by
  with_unfolding_all rfl

/-- A nested receiver read can fail although its outer variable is set. -/
theorem nested_receiver_failure :
    TRun.deleteMem (.loc (.index .dyn
      (.loc (.index .dyn (.var (.here : Idx [.mem BB] (.mem BB)) rfl)
        (.simple (.lit 1 rfl)))) (.simple (.lit 0 rfl)))) refState = .error .revert := by
  with_unfolding_all rfl

/-- A valid uint array receiver for an independently failing index expression. -/
def uintState : State StandardExample [.mem (.array (.prim .uint))] :=
  { storage := Storage.init StandardExample
    H := [.array (.prim .uint)]
    heap := (⟨[⟨7, by decide⟩], by decide⟩, ())
    env := (some ⟨0, rfl⟩, ()) }

/-- `delete a[a[1]]` fails while reading its index, before any target write. -/
theorem index_expression_failure :
    TRun.deleteMem (.loc (.index .dyn
      (.var (.here : Idx [.mem (.array (.prim .uint))] (.mem (.array (.prim .uint)))) rfl)
      (.readMem (.index .dyn (.var .here rfl) (.simple (.lit 1 rfl)))))) uintState =
      .error .revert := by
  with_unfolding_all rfl

/-- Neither fuel zero nor any other fuel can exhaust this deletion atom. -/
theorem fuel_control (n : Nat) :
    Stmt.runF n (.deleteMem (.loc primCell) rfl) primState =
      .ok ⟨{ primState with heap := (⟨[false], by decide⟩, ()) }, List.prefix_refl _⟩ := by
  rw [stmt_runF]; exact primitive_control

/-- A proposed exhaustion control is impossible, separately from divergence. -/
theorem no_exhaustion {C Γ T} (p : MPath C Γ T) (σ : State C Γ) :
    TRun.deleteMem p σ ≠ .error .exhausted := (deleteMem_ends p σ).2

/-- A proposed divergence control is impossible, separately from exhaustion. -/
theorem no_divergence {C Γ T} (p : MPath C Γ T) (σ : State C Γ) :
    TRun.deleteMem p σ ≠ .error .diverge := (deleteMem_ends p σ).1

#print axioms deleteMem_var
#print axioms deleteMem_loc
#print axioms clearT_prim
#print axioms clearT_ref
#print axioms addr_index
#print axioms addr_field
#print axioms deleteMem_addr_ok
#print axioms deleteMem_addr_error
#print axioms deleteMem_prim_ok
#print axioms deleteMem_prim_write_error
#print axioms deleteMem_ref_ok
#print axioms deleteMem_ref_write_error
#print axioms field_write_ne_none
#print axioms ref_field_write_ne_none
#print axioms clearT_revertOnly
#print axioms deleteMem_ends
#print axioms deleteMem_var_lift
#print axioms deleteMem_loc_lift
#print axioms stmt_run
#print axioms stmt_runF
#print axioms primitive_control
#print axioms variable_control
#print axioms reference_control
#print axioms primitive_write_failure
#print axioms reference_write_failure
#print axioms unset_receiver_failure
#print axioms unset_variable_success
#print axioms nested_receiver_failure
#print axioms index_expression_failure
#print axioms fuel_control
#print axioms no_exhaustion
#print axioms no_divergence

end Solidity.Examples.Lowering.Total.Pipeline.Simulation.MemoryDeleteExecution
