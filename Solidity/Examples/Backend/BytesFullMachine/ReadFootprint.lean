import Solidity.Examples.Backend.BytesFullMachine.DenseLocals
import Solidity.Backend.Passes.WholeProgram.Refusal

/-!
# Accepted programs have no uniform bound on distinct indexed reads

For every finite uint context, check `require(x == 0)` for each local. Reuse
the unchanged accepted domain and its inhabited initial simulation. This
refutes a uniform static-read-count bound, not a general byte producer or
representations using temporal reuse, compression or another layout.
-/
namespace Solidity.Examples.Backend.BytesFullMachine.ReadFootprint
open Evm
open Backend.AbiWorld.PublicCompilerTotal

/-- Enumerate each local of a uint context in source-index order. -/
def indices : (n : Nat) → List (Idx (List.replicate n (.val .uint)) (.val .uint))
  | 0 => []
  | n + 1 => .here :: (indices n).map Idx.there

/-- The enumeration contains exactly the original context positions. -/
theorem positions (n : Nat) : (indices n).map Idx.toNat = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [indices, List.map_cons, List.map_map, Idx.toNat, List.range_succ_eq_map]
    rw [← ih, List.map_map]
    rfl

/-- Comparing a local with zero introduces no new binding. -/
def condition {C : Contract} {Γ : Ctx} (i : Idx Γ (.val .uint)) : Val C Γ .bool :=
  .binop .eqB rfl rfl (.simple (.local i)) (.simple (.lit 0 (by decide)))

/-- `require(x == 0);` repeated for a static list of locals. -/
def checks {C : Contract} {Γ : Ctx} : List (Idx Γ (.val .uint)) → Solidity.Prog C Γ Γ
  | [] => .nil
  | i :: rest => .cons (.require (condition i)) (checks rest)

/-- The selected `require(x == 0)` condition uses the original typed evaluator. -/
theorem condition_eval {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (i : Idx Γ (.val .uint)) :
    (condition i).evalT source = .ok (decide ((source.env.get i).val = 0)) := rfl

/-- The existing check family succeeds exactly when every selected local is zero.
Success preserves the whole source state; otherwise the original run reverts.
This is source execution, not a byte representation or producer feasibility claim. -/
theorem checks_run {C : Contract} {Γ : Ctx} (source : Solidity.State C Γ)
    (locals : List (Idx Γ (.val .uint))) :
    (checks locals).run source =
      if locals.all (fun i => decide ((source.env.get i).val = 0)) then
        .ok ⟨source, List.prefix_refl _⟩ else .error .revert := by
  induction locals with
  | nil => rfl
  | cons i rest ih =>
    change TRun.seq (TRun.require (condition i)) (checks rest).run source = _
    cases value : decide ((source.env.get i).val = 0) <;>
      simp only [TRun.seq, TRun.require, condition_eval, value, bind, Except.bind,
        pure, Except.pure, boolT, Bool.false_eq_true, ↓reduceIte,
        List.all_cons, Bool.false_and, Bool.true_and]
    rw [ih]
    split <;> rfl

#print axioms condition_eval
#print axioms checks_run

/-- Every member of the family is in the unchanged compiler domain. -/
theorem accepted {C : Contract} {Γ : Ctx} (locals : List (Idx Γ (.val .uint))) :
    ProgOk [] (checks (C := C) locals) := by
  induction locals with
  | nil => exact .nil
  | cons i rest ih => exact .cons (.require (.binop .eqB rfl rfl (.local i) (.lit 0 (by decide)))) ih

/-- The original pushes metric counts array pushes, not local reads. -/
theorem pushes {C : Contract} {Γ : Ctx} (locals : List (Idx Γ (.val .uint))) :
    Evm.Prog.pushes (checks (C := C) locals) = 0 := by
  induction locals with
  | nil => rfl
  | cons i rest ih => simpa only [checks, Evm.Prog.pushes, Stmt.pushes, Nat.zero_add] using ih

/-- The original compiler emits the indexed load for each listed source local. -/
theorem load {C : Contract} {Γ : Ctx} (locals : List (Idx Γ (.val .uint)))
    (i : Idx Γ (.val .uint)) (member : i ∈ locals) :
    Instr.mload (cellOf 0 i) ∈ compileProg 0 (checks (C := C) locals) := by
  induction locals with
  | nil => cases member
  | cons j rest ih =>
    rcases List.mem_cons.mp member with same | inside
    · subst j
      simp [checks, compileProg, compileStmt, condition, compileVal, compileSimple]
    · exact List.mem_append_right _ (ih inside)

/-- Every cell in the entire initial frame occurs in actual emitted code. -/
theorem all_loads (C : Contract) (n cell : Nat) (inside : cell < n) :
    Instr.mload cell ∈ compileProg 0 (checks (C := C) (indices n)) := by
  have position : n - 1 - cell ∈ (indices n).map Idx.toNat := by
    rw [positions]
    exact List.mem_range.mpr (by omega)
  obtain ⟨i, member, index⟩ := List.mem_map.mp position
  have coordinate : cellOf 0 i = cell := by
    simp only [cellOf, Evm.cell, lvl, Nat.zero_add, List.length_replicate]
    omega
  rw [← coordinate]
  exact load (indices n) i member

/-- No fixed bound on the number of distinct indexed reads follows from the
accepted domain plus original inhabited Input. This is static code membership;
it does not assert a global physical layout or refute temporal reuse. -/
theorem unbounded (C : Contract) (bound : Nat) :
    ∃ (n : Nat)
      (r : Compiler.Compilation 0 (Frag.init (List.replicate n (.val .uint)))
        (checks (C := C) (indices n)))
      (source : Solidity.State C (List.replicate n (.val .uint))) (machine : Machine),
      ProgOk [] (checks (C := C) (indices n)) ∧
      Compiler.compile 0 (Frag.init _) (checks (C := C) (indices n)) = some r ∧
      r.Input 1 0 (fun _ => ⟨0, W_pos⟩) source machine ∧
      Backend.Passes.WholeProgram.staticRefused r 1 0 = false ∧
      bound < (List.range n).length ∧ (List.range n).Nodup ∧
      ∀ cell ∈ List.range n, Instr.mload cell ∈ r.code := by
  let n := bound + 1
  obtain ⟨source, machine, simulation⟩ := DenseLocals.simulation C n
  obtain ⟨G, h, compiled⟩ := compile_core 0 (Matches.init _) (accepted (C := C) (indices n))
  have input : (Compiler.Compilation.core (b := 0) G h).Input 1 0 (fun _ => ⟨0, W_pos⟩)
      source machine := by
    refine ⟨simulation, ?_⟩
    change 1 + Evm.Prog.pushes (checks (C := C) (indices n)) ≤ Lmax
    rw [pushes]
    decide
  refine ⟨n, .core G h, source, machine, accepted _, compiled, input,
    Backend.Passes.WholeProgram.staticRefused_of_input _ input,
    ?_, List.nodup_range, ?_⟩
  · simp only [List.length_range, n]
    omega
  · intro cell member
    exact all_loads C n cell (List.mem_range.mp member)

#print axioms positions
#print axioms accepted
#print axioms pushes
#print axioms load
#print axioms all_loads
#print axioms unbounded
end Solidity.Examples.Backend.BytesFullMachine.ReadFootprint
