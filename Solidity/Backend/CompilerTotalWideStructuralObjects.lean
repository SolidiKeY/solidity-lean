import Solidity.Backend.CompilerTotalWideStructuralObjectValues
import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideCommon

/-! Independent object-language totality, exact alias transitions and public refusal bounds. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory.Objects
open Solidity.Goals
variable {C : Contract} {b : Nat}

theorem ObjectSourceSyntax.accepts {Γ : Ctx} {K : AliasEnv} {T : Ty} {v : MSrc C Γ T}
    (h : ObjectSourceSyntax K v) : ∃ out, compileSrc b (AliasEnv.toFrag Γ K) v = some out := by
  cases h with
  | val hv =>
    obtain ⟨out, ho⟩ := (objectValSyntax_iff b _).mp hv
    dsimp only [compileSrc]; rw [ho]; exact ⟨_, rfl⟩
  | ref hp =>
    obtain ⟨out, ho⟩ := (objectPointerSyntax_iff b _).mp hp
    dsimp only [compileSrc]; rw [ho]; exact ⟨_, rfl⟩

theorem objectSourceSyntax_of_cert {Γ : Ctx} {K : AliasEnv} {T : Ty} {v : MSrc C Γ T}
    {code : List Instr} (h : SrcFrag b (AliasEnv.toFrag Γ K) v code) : ObjectSourceSyntax K v := by
  cases h with
  | val v code hv => exact .val (objectValSyntax_of_cert hv)
  | ref q code hp => exact .ref (objectPointerSyntax_of_cert hp)

theorem ObjectStmtSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (h : ObjectStmtSyntax K s L) : ∃ out,
    compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  cases h with
  | rebind i hp =>
    obtain ⟨out, ho⟩ := (objectPointerSyntax_iff b _).mp hp
    change ∃ result, Option.bind (compilePtr b (AliasEnv.toFrag _ K) _) _ = some result ∧ _
    rw [ho]; exact ⟨_, rfl, rfl⟩
  | alias R x hm hp =>
    obtain ⟨out, ho⟩ := (objectPointerSyntax_iff b _).mp hp
    change ∃ result, Option.bind (compilePtr b (AliasEnv.toFrag _ K) _) _ = some result ∧ _
    rw [ho]; exact ⟨_, rfl, rfl⟩
  | write a hp hv hi =>
    obtain ⟨ptr, ep⟩ := (objectPointerSyntax_iff b _).mp hp
    obtain ⟨value, ev⟩ := hv.accepts (b := b)
    cases a <;> cases hv <;> dsimp only [Memory.Objects.compileStmt] <;>
      rw [ep] <;> simp only [Option.bind_eq_bind, Option.bind_some] <;> rw [ev] <;>
      simp only [Option.bind_some, hi.accepts, dif_pos] <;> exact ⟨_, rfl, rfl⟩
  | field hf hp hv =>
    obtain ⟨ptr, ep⟩ := (objectPointerSyntax_iff b _).mp hp
    obtain ⟨value, ev⟩ := (objectValSyntax_iff b _).mp hv
    change ∃ result, Option.bind (compilePtr b (AliasEnv.toFrag _ K) _) _ = some result ∧ _
    rw [ep]; simp only [Option.bind_some]; rw [ev]; exact ⟨_, rfl, rfl⟩
  | assign i hv =>
    obtain ⟨value, ev⟩ := (objectValSyntax_iff b _).mp hv
    dsimp only [Memory.Objects.compileStmt]; rw [ev]; exact ⟨_, rfl, rfl⟩
  | declare x hv =>
    obtain ⟨value, ev⟩ := (objectValSyntax_iff b _).mp hv
    dsimp only [Memory.Objects.compileStmt]; rw [ev]; exact ⟨_, rfl, rfl⟩

theorem objectStmtSyntax_of_cert {Γ Δ : Ctx} {K : AliasEnv} {G : Frag Δ}
    {s : Stmt C Γ Δ} {code : List Instr}
    (h : StmtFrag b (AliasEnv.toFrag Γ K) G s code) : ObjectStmtSyntax K s (AliasEnv.ofFrag G) := by
  cases h with
  | rebind F dst src code hs =>
    simpa only [AliasEnv.ofFrag_toFrag] using ObjectStmtSyntax.rebind dst (objectPointerSyntax_of_cert hs)
  | alias F x src code hs hm =>
    change ObjectStmtSyntax K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ObjectStmtSyntax.alias _ x hm (objectPointerSyntax_of_cert hs)
  | write F a dst v ptr value hd hv i hi =>
    simpa only [AliasEnv.ofFrag_toFrag] using ObjectStmtSyntax.write a
      (objectPointerSyntax_of_cert hd) (objectSourceSyntax_of_cert hv) (coreValSyntax_of i hi)
  | fieldWrite F dst v ptr value hd hv hf =>
    simpa only [AliasEnv.ofFrag_toFrag] using ObjectStmtSyntax.field hf
      (objectPointerSyntax_of_cert hd) (objectValSyntax_of_cert hv)
  | assign F dst v code hv =>
    simpa only [AliasEnv.ofFrag_toFrag] using ObjectStmtSyntax.assign dst (objectValSyntax_of_cert hv)
  | declare F x v code hv =>
    change ObjectStmtSyntax K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ObjectStmtSyntax.declare x (objectValSyntax_of_cert hv)

theorem ObjectProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → ObjectProgSyntax K P L → ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .nil K => ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .cons hs hp => by
    obtain ⟨⟨F, code, cert⟩, eh, hF⟩ := hs.accepts (b := b)
    dsimp only [CompiledStmt.frag] at hF
    subst F
    obtain ⟨tail, et, hG⟩ := hp.accepts
    dsimp only [Memory.Objects.compileProg]
    rw [eh]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
    exact ⟨_, rfl, hG⟩

theorem objectProgSyntax_of_cert {Γ Δ : Ctx} {F : Frag Γ} {G : Frag Δ}
    {P : Prog C Γ Δ} {code : List Instr} (h : ProgFrag b F G P code) :
    ObjectProgSyntax (AliasEnv.ofFrag F) P (AliasEnv.ofFrag G) := by
  induction h with
  | nil F => exact .nil _
  | cons hs hp ih =>
    exact .cons (objectStmtSyntax_of_cert (by
      simpa only [AliasEnv.toFrag_ofFrag] using hs)) ih

theorem objects_domain_iff (b : Nat) {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .objects b P ↔
      ∃ r, AcceptedCoverage.candidate .objects b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts (b := b)
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.objects out, by simp only [AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, _, _⟩ := Option.map_eq_some_iff.mp hr
    have hs := objectProgSyntax_of_cert out.cert
    have hi : AliasEnv.ofFrag (Frag.init Γ) = AliasEnv.initial Γ := by
      rw [← AliasEnv.toFrag_initial, AliasEnv.ofFrag_toFrag]
    rw [hi] at hs
    exact ⟨_, hs⟩

theorem objects_total : StructuralCoverage.BranchTotal .objects := by
  intro C Γ Δ b P
  refine ⟨objects_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .objects C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((objects_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
