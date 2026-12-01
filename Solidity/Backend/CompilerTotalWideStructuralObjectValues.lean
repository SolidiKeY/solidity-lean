import Solidity.Backend.CompilerTotalWideStructuralObjectPointers

/-! Independent object-value recognition; array indices retain core-value restrictions. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Backend.AbiWorld.PublicCompilerTotal (binInFrag_of unInFrag_of)
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

/-- Core operands also compile through the memory compiler's recursive clauses. -/
theorem CoreValSyntax.objectAccepts (b : Nat) : {p : PrimTy} → {v : Val C Γ p} →
    CoreValSyntax K v → ∃ out, Evm.Memory.Objects.compileVal b (AliasEnv.toFrag Γ K) v = some out
  | _, _, .simple h => by
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [(simpleSyntax_iff _).mp h, Evm.valIn, dite_true]
    exact ⟨_, rfl⟩
  | _, _, .read h => by
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [Evm.valIn, h.accepts, dite_true]
    exact ⟨_, rfl⟩
  | _, _, .len hp h => by
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [Evm.valIn, h.accepts, dite_true]
    exact ⟨_, rfl⟩
  | _, _, .binop op ha hr hx hy => by
    cases hr
    obtain ⟨x, ex⟩ := hx.objectAccepts b
    obtain ⟨y, ey⟩ := hy.objectAccepts b
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [binInFrag_of ha, dite_true, ex, ey]
    exact ⟨_, rfl⟩
  | _, _, .unop op ha hr hx => by
    cases hr
    obtain ⟨x, ex⟩ := hx.objectAccepts b
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [unInFrag_of ha, dite_true, ex]
    exact ⟨_, rfl⟩
  | _, _, .ternary hc hx hy => by
    obtain ⟨c, ec⟩ := hc.objectAccepts b
    obtain ⟨x, ex⟩ := hx.objectAccepts b
    obtain ⟨y, ey⟩ := hy.objectAccepts b
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [ec, ex, ey]
    exact ⟨_, rfl⟩

theorem objectValSyntax_of_cert {b : Nat} {p : PrimTy} {v : Val C Γ p}
    {code : List Evm.Instr} (h : Evm.Memory.Objects.ValFrag b (AliasEnv.toFrag Γ K) v code) :
    ObjectValSyntax K v := by
  induction h with
  | core v hv => exact .core (coreValSyntax_of v hv)
  | read a src ptr hp i hi => exact .read a (objectPointerSyntax_of_cert hp) (coreValSyntax_of i hi)
  | field src hf ptr hp => exact .field hf (objectPointerSyntax_of_cert hp)
  | length src ptr hp => exact .length rfl (objectPointerSyntax_of_cert hp)
  | binary op hop ha x y left right hx hy ihx ihy => exact .binop op ha rfl ihx ihy
  | unary op hop ha x code hx ih => exact .unop op ha rfl ih
  | conditional c x y cond left right hc hx hy ihc ihx ihy => exact .ternary ihc ihx ihy

theorem ObjectValSyntax.accepts {p : PrimTy} {v : Val C Γ p}
    (h : ObjectValSyntax K v) (b : Nat) :
    ∃ out, Evm.Memory.Objects.compileVal b (AliasEnv.toFrag Γ K) v = some out := by
  induction h with
  | core h => exact h.objectAccepts b
  | read a hp hi =>
    obtain ⟨ptr, ep⟩ := hp.accepts b
    dsimp only [Evm.Memory.Objects.compileVal]
    rw [ep]
    simp only [Option.bind_eq_bind, Option.bind_some, hi.accepts, dif_pos]
    exact ⟨_, rfl⟩
  | field hf hp =>
    obtain ⟨ptr, ep⟩ := hp.accepts b
    dsimp only [Evm.Memory.Objects.compileVal]
    rw [ep]
    exact ⟨_, rfl⟩
  | length hq hp =>
    cases hq
    obtain ⟨ptr, ep⟩ := hp.accepts b
    dsimp only [Evm.Memory.Objects.compileVal]
    rw [ep]
    exact ⟨_, rfl⟩
  | binop op ha hr hx hy ihx ihy =>
    cases hr
    obtain ⟨x, ex⟩ := ihx
    obtain ⟨y, ey⟩ := ihy
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [binInFrag_of ha, dite_true, ex, ey]
    exact ⟨_, rfl⟩
  | unop op ha hr hx ih =>
    cases hr
    obtain ⟨x, ex⟩ := ih
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [unInFrag_of ha, dite_true, ex]
    exact ⟨_, rfl⟩
  | ternary hc hx hy ihc ihx ihy =>
    obtain ⟨c, ec⟩ := ihc
    obtain ⟨x, ex⟩ := ihx
    obtain ⟨y, ey⟩ := ihy
    dsimp only [Evm.Memory.Objects.compileVal]
    simp only [ec, ex, ey]
    exact ⟨_, rfl⟩

theorem objectValSyntax_iff (b : Nat) {p : PrimTy} (v : Val C Γ p) :
    ObjectValSyntax K v ↔ ∃ out, Evm.Memory.Objects.compileVal b (AliasEnv.toFrag Γ K) v = some out :=
  ⟨fun h => h.accepts b, fun ⟨out, _⟩ => objectValSyntax_of_cert out.cert⟩

end Solidity.Backend.CompilerTotalWide.Structural
