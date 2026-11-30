import Solidity.Backend.CompilerTotalWideStructuralCoreProgramSyntax
import Solidity.Evm.MemoryPaths

/-! Leaf recognition after the structural goal was stated. These lemmas connect
independent source syntax to the executable selectors, not just certificate existence. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {Γ : Ctx}

/-- Exact simple-value boundary, including the excluded environment operand. -/
theorem simpleSyntax_iff {p : PrimTy} (s : Simple C Γ p) :
    SimpleSyntax s ↔ Evm.simpleIn s = true := by
  constructor
  · intro h
    cases h with
    | lit _ _ => rfl
    | bool _ => rfl
    | «local» _ => rfl
    | env k hp hk => simpa only [Evm.simpleIn, bne_iff_ne] using hk
  · intro h
    cases s with
    | lit n hn => exact .lit n hn
    | bool v => exact .bool v
    | «local» i => exact .local i
    | env k hp => exact .env k hp (by simpa only [Evm.simpleIn, bne_iff_ne] using h)

/-- Every pointer certificate exposes exactly the independent path grammar. -/
theorem pointerSyntax_of_cert {b : Nat} {R : RefTy} {q : MPath C Γ (.ref R)}
    {code : List Evm.Instr} (h : Evm.Memory.PtrFrag b q code) : MemoryPointerSyntax q := by
  induction h with
  | «local» i hm => exact .local i hm
  | field parent hf code h ih => exact .field parent hf ih

/-- A structural pointer always yields an actual executable selector result. -/
theorem MemoryPointerSyntax.accepts {R : RefTy} {q : MPath C Γ (.ref R)}
    (h : MemoryPointerSyntax q) (b : Nat) : ∃ out, Evm.Memory.compilePtr b q = some out := by
  induction h with
  | «local» i hm => exact ⟨_, rfl⟩
  | field parent hf h ih =>
    obtain ⟨out, hout⟩ := ih
    change ∃ result : Evm.Memory.CompiledPtr b (.loc (.field parent _ hf)), (do
      let p ← Evm.Memory.compilePtr b parent
      pure ⟨_, Evm.Memory.PtrFrag.field parent hf p.code p.cert⟩) = some result
    rw [hout]
    exact ⟨_, rfl⟩

/-- Bidirectional executable pointer recognition; no returned certificate is assumed. -/
theorem memoryPointerSyntax_iff (b : Nat) {R : RefTy} (q : MPath C Γ (.ref R)) :
    MemoryPointerSyntax q ↔ ∃ out, Evm.Memory.compilePtr b q = some out := by
  constructor
  · exact fun h => h.accepts b
  · rintro ⟨out, _⟩
    exact pointerSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
