import Solidity.Backend.CompilerTotalWideStructuralLeaves
import Solidity.Backend.CompilerTotalWideStructuralAliasState
import Solidity.Backend.AbiWorld.PublicCompilerTotal

/-! Exact core operand recognition in both directions, with free-path mode and
arbitrary alias knowledge preserved throughout the mutual source recursion. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Backend.AbiWorld.PublicCompilerTotal (binInFrag_of unInFrag_of)
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

mutual
theorem CorePathSyntax.accepts {free : Bool} : {T : Ty} → {q : SPath C Γ T} →
    CorePathSyntax K free q → Evm.spathIn (AliasEnv.toFrag Γ K) free q = true
  | _, _, .alias i h => by
    simpa only [Evm.spathIn, AliasEnv.toFrag_get] using (aliasReadable_iff free (K.at i)).mp h
  | _, _, .loc h => h.accepts

theorem CoreLocSyntax.accepts {free : Bool} : {T : Ty} → {l : Loc C Γ T} →
    CoreLocSyntax K free l → Evm.locIn (AliasEnv.toFrag Γ K) free l = true
  | _, _, .root _ _ _ => rfl
  | _, _, .field _ _ fits h => by
    simp only [Evm.locIn, decide_eq_true fits, h.accepts, Bool.and_self]
  | _, _, .map hp hi => by
    simp only [Evm.locIn, hp.accepts, hi.accepts, beq_self_eq_true, Bool.and_self]
  | _, _, .dyn hp hi => by
    simp only [Evm.locIn, hp.accepts, hi.accepts, Bool.not_false, Bool.and_self]
  | _, _, .fixed fits hp hi => by
    simp only [Evm.locIn, hp.accepts, hi.accepts, decide_eq_true fits, Bool.not_false, Bool.and_self]

theorem CoreValSyntax.accepts : {p : PrimTy} → {v : Val C Γ p} →
    CoreValSyntax K v → Evm.valIn (AliasEnv.toFrag Γ K) v = true
  | _, _, .simple h => (simpleSyntax_iff _).mp h
  | _, _, .read h => h.accepts
  | _, _, .binop _ h _ ha hb => by
    simp only [Evm.valIn, binInFrag_of h, ha.accepts, hb.accepts, Bool.and_self]
  | _, _, .unop _ h _ ha => by
    simp only [Evm.valIn, unInFrag_of h, ha.accepts, Bool.and_self]
  | _, _, .ternary hc ha hb => by
    simp only [Evm.valIn, hc.accepts, ha.accepts, hb.accepts, Bool.and_self]
  | _, _, .len _ h => h.accepts
end

mutual
theorem corePathSyntax_of {free : Bool} : {T : Ty} → (q : SPath C Γ T) →
    Evm.spathIn (AliasEnv.toFrag Γ K) free q = true → CorePathSyntax K free q
  | _, .alias i, h => .alias i ((aliasReadable_iff free (K.at i)).mpr (by
      simpa only [Evm.spathIn, AliasEnv.toFrag_get] using h))
  | _, .loc l, h => .loc (coreLocSyntax_of l h)

theorem coreLocSyntax_of {free : Bool} : {T : Ty} → (l : Loc C Γ T) →
    Evm.locIn (AliasEnv.toFrag Γ K) free l = true → CoreLocSyntax K free l
  | _, .root r hr, _ => .root free r hr
  | _, .field q f hf, h => by
    simp only [Evm.locIn, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .field f hf h.1 (corePathSyntax_of q h.2)
  | _, .index .map q i, h => by
    simp only [Evm.locIn, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hk, hq⟩, hi⟩
    have hqs := corePathSyntax_of q hq
    have his := coreValSyntax_of i hi
    cases hk
    exact .map hqs his
  | _, .index (.arr .dyn) q i, h => by
    simp only [Evm.locIn, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hfree, hq⟩, hi⟩
    have hqs := corePathSyntax_of q hq
    have his := coreValSyntax_of i hi
    cases hfree
    exact .dyn hqs his
  | _, .index (.arr .fixed) q i, h => by
    simp only [Evm.locIn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hfree, fits⟩, hq⟩, hi⟩
    have hqs := corePathSyntax_of q hq
    have his := coreValSyntax_of i hi
    cases hfree
    exact .fixed fits hqs his

theorem coreValSyntax_of : {p : PrimTy} → (v : Val C Γ p) →
    Evm.valIn (AliasEnv.toFrag Γ K) v = true → CoreValSyntax K v
  | _, .simple s, h => .simple ((simpleSyntax_iff s).mpr h)
  | _, .read l, h => .read (coreLocSyntax_of l h)
  | _, .binop op hop hret a b, h => by
    simp only [Evm.valIn, Bool.and_eq_true] at h
    exact .binop op hop hret (coreValSyntax_of a h.1.2) (coreValSyntax_of b h.2)
  | _, .unop op hop hret a, h => by
    simp only [Evm.valIn, Bool.and_eq_true] at h
    exact .unop op hop hret (coreValSyntax_of a h.2)
  | _, .ternary c a b, h => by
    simp only [Evm.valIn, Bool.and_eq_true] at h
    exact .ternary (coreValSyntax_of c h.1.1) (coreValSyntax_of a h.1.2) (coreValSyntax_of b h.2)
  | _, .len q hp, h => .len hp (corePathSyntax_of q h)
  | _, .readMem _, h => by cases h
  | _, .mlen .., h => by cases h
  | _, .modular .., h => by cases h
  | _, .hash .., h => by cases h
end

theorem corePathSyntax_iff {T : Ty} (free : Bool) (q : SPath C Γ T) :
    CorePathSyntax K free q ↔ Evm.spathIn (AliasEnv.toFrag Γ K) free q = true :=
  ⟨CorePathSyntax.accepts, corePathSyntax_of q⟩

theorem coreLocSyntax_iff {T : Ty} (free : Bool) (l : Loc C Γ T) :
    CoreLocSyntax K free l ↔ Evm.locIn (AliasEnv.toFrag Γ K) free l = true :=
  ⟨CoreLocSyntax.accepts, coreLocSyntax_of l⟩

theorem coreValSyntax_iff {p : PrimTy} (v : Val C Γ p) :
    CoreValSyntax K v ↔ Evm.valIn (AliasEnv.toFrag Γ K) v = true :=
  ⟨CoreValSyntax.accepts, coreValSyntax_of v⟩

end Solidity.Backend.CompilerTotalWide.Structural
