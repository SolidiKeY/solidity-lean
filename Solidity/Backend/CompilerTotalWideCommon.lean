import Solidity.Goals.TotalWide

namespace Solidity.Backend.CompilerTotalWide
open Solidity.Evm Solidity.Evm.Compiler Solidity.Goals.AcceptedCoverage

variable {C : Contract} {Γ Δ : Ctx}

/-- The public cascade order, including every branch exactly once. -/
def families : List Solidity.Goals.AcceptedCoverage.Branch :=
  [.core, .memory, .referenceArrays, .objects, .construction, .memoryLoops,
   .memoryLoopScopes, .memoryCalls, .memoryCopy, .fixedMemory, .copyConstruction]

theorem mem_families (family : Solidity.Goals.AcceptedCoverage.Branch) : family ∈ families := by
  cases family <;> simp only [families, List.mem_cons, List.not_mem_nil,
    or_false, or_true, reduceCtorEq, or_self]

/-- Re-express the unchanged public compiler as first-success selection.
In particular, a refused candidate cannot suppress a later accepted branch. -/
theorem compile_eq_select (b : Nat) (P : Prog C Γ Δ) :
    Compiler.compile b (Frag.init Γ) P =
      families.findSome? (fun family => candidate family b P) := by
  unfold Compiler.compile
  split
  · next out h =>
    have hc : candidate .core b P = some (.core out h) := by
      simp only [candidate]
      split
      · next out' h' =>
        have same : out' = out := Option.some.inj (h'.symm.trans h)
        subst same
        rfl
      · next h' =>
        exact absurd (h'.symm.trans h) (by simp only [reduceCtorEq, not_false_eq_true])
    simp only [families, List.findSome?_cons, hc]
  · next h =>
    have hc : candidate .core b P = none := by
      simp only [candidate]
      split
      · next out' h' => simp only [h, reduceCtorEq] at h'
      · rfl
    simp only [families, List.findSome?_cons, List.findSome?_nil, hc]
    -- Resolve the private helper without pinning its generated name index.
    -- The kernel checks the resulting proof term.
    run_tac
      let some body := (← Lean.getConstInfo ``Compiler.compile).value?
        | throwError "compiler definition unavailable"
      let some name := body.getUsedConstants.find? (·.getString! == "compileCopies")
        | throwError "copy fallback changed: review the branch coverage"
      Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent name)))
    simp only [candidate]
    all_goals cases h1 : Memory.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h2 : Memory.ReferenceArrays.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h3 : Memory.Objects.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h4 : Memory.Construction.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h5 : Memory.Loops.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h6 : Memory.LoopScopes.compileProg b P (Frag.init Γ) <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals by_cases hz : Evm.Prog.pushes P = 0 <;> simp_all only [dite_true, dite_false]
    all_goals cases h7 : Memory.Calls.compile b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h8 : Memory.StorageCopy.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h9 : Memory.Fixed.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]
    all_goals cases h10 : Memory.CopyConstruction.compileProg b (Frag.init Γ) P <;>
      try simp_all only [Option.map_some, Option.map_none]

/-- No accepted input is omitted from the eleven-domain union. -/
theorem domain_iff (b : Nat) (P : Prog C Γ Δ) :
    Domain b P ↔ (Compiler.compile b (Frag.init Γ) P).isSome = true := by
  rw [compile_eq_select, List.findSome?_isSome_iff]
  constructor
  · rintro ⟨family, h⟩
    exact ⟨family, mem_families family, h⟩
  · rintro ⟨family, _, h⟩
    exact ⟨family, h⟩

/-- Exact static boundary; it asserts neither dynamic input existence nor execution. -/
theorem static_iff {b : Nat} {P : Prog C Γ Δ}
    (r : Compilation b (Frag.init Γ) P) (L frame : Nat) :
    Passes.WholeProgram.staticRefused r L frame = false ↔ Fits r L frame := by
  cases r <;> simp only [Fits, Passes.WholeProgram.staticRefused,
    Passes.WholeProgram.memoryRefused_false, Compilation.requiredFrame,
    Nat.add_zero, decide_eq_false_iff_not, Nat.not_lt]

/-- A branch witness gives a public result even if a different earlier branch wins. -/
theorem branch_total (family : Solidity.Goals.AcceptedCoverage.Branch) : BranchTotal family := by
  intro C Γ Δ b P h
  obtain ⟨branchResult, hb⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨result, hr⟩ := Option.isSome_iff_exists.mp ((domain_iff b P).mp ⟨family, h⟩)
  exact ⟨branchResult, result, hb, hr, static_iff branchResult, static_iff result⟩

end Solidity.Backend.CompilerTotalWide
