import Solidity.Backend.CompilerTotalWideStructuralCoreOperands
import Solidity.Backend.CompilerTotalWideStructuralMemorySyntax
import Solidity.Evm.MemoryCompile

/-! Exact finite-memory value recognition from independent source syntax. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Backend.AbiWorld.PublicCompilerTotal (binInFrag_of unInFrag_of)
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

/-- Core operands also compile through the memory compiler's recursive clauses. -/
theorem CoreValSyntax.memoryAccepts (b : Nat) : {p : PrimTy} → {v : Val C Γ p} →
    CoreValSyntax K v → ∃ out, Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) v = some out
  | _, _, .simple h => by
    dsimp only [Evm.Memory.compileVal]
    simp only [(simpleSyntax_iff _).mp h, Evm.valIn, dite_true]
    exact ⟨_, rfl⟩
  | _, _, .read h => by
    dsimp only [Evm.Memory.compileVal]
    simp only [Evm.valIn, h.accepts, dite_true]
    exact ⟨_, rfl⟩
  | _, _, .len hp h => by
    dsimp only [Evm.Memory.compileVal]
    simp only [Evm.valIn, h.accepts, dite_true]
    exact ⟨_, rfl⟩
  | _, _, .binop op ha hr hx hy => by
    cases hr
    obtain ⟨x, ex⟩ := hx.memoryAccepts b
    obtain ⟨y, ey⟩ := hy.memoryAccepts b
    dsimp only [Evm.Memory.compileVal]
    simp only [binInFrag_of ha, dite_true, ex, ey]
    exact ⟨_, rfl⟩
  | _, _, .unop op ha hr hx => by
    cases hr
    obtain ⟨x, ex⟩ := hx.memoryAccepts b
    dsimp only [Evm.Memory.compileVal]
    simp only [unInFrag_of ha, dite_true, ex]
    exact ⟨_, rfl⟩
  | _, _, .ternary hc hx hy => by
    obtain ⟨c, ec⟩ := hc.memoryAccepts b
    obtain ⟨x, ex⟩ := hx.memoryAccepts b
    obtain ⟨y, ey⟩ := hy.memoryAccepts b
    dsimp only [Evm.Memory.compileVal]
    simp only [ec, ex, ey]
    exact ⟨_, rfl⟩

/-- Every returned typed value certificate reconstructs independent memory syntax. -/
theorem memoryValSyntax_of_cert {b : Nat} {p : PrimTy} {v : Val C Γ p}
    {code : List Evm.Instr} (h : Evm.Memory.ValFrag b (AliasEnv.toFrag Γ K) v code) :
    FiniteMemoryValSyntax K v := by
  induction h with
  | core v hv => exact .core (coreValSyntax_of v hv)
  | read src hm i code hi ih => exact .readArray (.local src hm) ih
  | length src hm => exact .length rfl (.local src hm)
  | field src hm hf => exact .field _ hf (.local src hm)
  | pathRead src ptr hp i code hi ih => exact .readArray (pointerSyntax_of_cert hp) ih
  | pathLength src ptr hp => exact .length rfl (pointerSyntax_of_cert hp)
  | pathField src hf ptr hp => exact .field _ hf (pointerSyntax_of_cert hp)
  | binary op hop ha x y left right hx hy ihx ihy => exact .binop op ha rfl ihx ihy
  | unary op hop ha x code hx ih => exact .unop op ha rfl ih
  | conditional c x y cond left right hc hx hy ihc ihx ihy => exact .ternary ihc ihx ihy

/-- The local-pointer fast cases and general pointer cases accept the same grammar. -/
theorem FiniteMemoryValSyntax.accepts {p : PrimTy} {v : Val C Γ p}
    (h : FiniteMemoryValSyntax K v) (b : Nat) :
    ∃ out, Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) v = some out := by
  induction h with
  | core h => exact h.memoryAccepts b
  | readArray hp hi ih =>
    obtain ⟨i, ei⟩ := ih
    obtain ⟨ptr, ep⟩ := hp.accepts b
    cases hp <;> dsimp only [Evm.Memory.compileVal] <;> simp only [ep, ei] <;> exact ⟨_, rfl⟩
  | length hq hp =>
    cases hq
    obtain ⟨ptr, ep⟩ := hp.accepts b
    cases hp <;> dsimp only [Evm.Memory.compileVal] <;> (try simp only [ep]) <;> exact ⟨_, rfl⟩
  | field f hf hp =>
    obtain ⟨ptr, ep⟩ := hp.accepts b
    cases hp <;> dsimp only [Evm.Memory.compileVal] <;> (try simp only [ep]) <;> exact ⟨_, rfl⟩
  | binop op ha hr hx hy ihx ihy =>
    cases hr
    obtain ⟨x, ex⟩ := ihx
    obtain ⟨y, ey⟩ := ihy
    dsimp only [Evm.Memory.compileVal]
    simp only [binInFrag_of ha, dite_true, ex, ey]
    exact ⟨_, rfl⟩
  | unop op ha hr hx ih =>
    cases hr
    obtain ⟨x, ex⟩ := ih
    dsimp only [Evm.Memory.compileVal]
    simp only [unInFrag_of ha, dite_true, ex]
    exact ⟨_, rfl⟩
  | ternary hc hx hy ihc ihx ihy =>
    obtain ⟨c, ec⟩ := ihc
    obtain ⟨x, ex⟩ := ihx
    obtain ⟨y, ey⟩ := ihy
    dsimp only [Evm.Memory.compileVal]
    simp only [ec, ex, ey]
    exact ⟨_, rfl⟩

theorem finiteMemoryValSyntax_iff (b : Nat) {p : PrimTy} (v : Val C Γ p) :
    FiniteMemoryValSyntax K v ↔ ∃ out, Evm.Memory.compileVal b (AliasEnv.toFrag Γ K) v = some out :=
  ⟨fun h => h.accepts b, fun ⟨out, _⟩ => memoryValSyntax_of_cert out.cert⟩

end Solidity.Backend.CompilerTotalWide.Structural
