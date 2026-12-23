import Solidity.Calculus.GhostState.Run
import Solidity.Calculus.Correct

/-!
# Correctness statements over ghost state

`GSpec` is `Spec` (`Calculus/Correct.lean`) read in a runtime and a ghost
state.  `base` embeds a statement that names no ghost variable; the ghost
atoms compare ghost expressions, which may read the runtime state too; the
modality runs an annotated program; `upd` and `decl` are the ghost updates
`{x := e}` the rules leave (`Rules.lean`), KeY's updates of ghost locations.
-/

namespace Solidity.GhostState

variable {C : Contract} {F : GCtx}

/-- `Spec`'s modality `m` over the program `P`. -/
def specModal {Γ Γ' : Ctx} : Modality → Prog C Γ Γ' → Spec C Γ' → Spec C Γ
  | .box => .box
  | .diamond => .diamond

/-- A correctness statement over the runtime locals `Γ` and the ghost
variables `F`, `Δ`. -/
inductive GSpec (C : Contract) (F : GCtx) : Ctx → GCtx → Type where
  /-- A statement that names no ghost variable. -/
  | base {Γ : Ctx} {Δ : GCtx} (φ : Spec C Γ) : GSpec C F Γ Δ
  | eq {Γ : Ctx} {Δ : GCtx} {T : GTy} (a b : GExp (Read C Γ) F Δ T) : GSpec C F Γ Δ
  | le {Γ : Ctx} {Δ : GCtx} (a b : GExp (Read C Γ) F Δ .int) : GSpec C F Γ Δ
  | not {Γ : Ctx} {Δ : GCtx} (φ : GSpec C F Γ Δ) : GSpec C F Γ Δ
  | and {Γ : Ctx} {Δ : GCtx} (φ ψ : GSpec C F Γ Δ) : GSpec C F Γ Δ
  | imp {Γ : Ctx} {Δ : GCtx} (φ ψ : GSpec C F Γ Δ) : GSpec C F Γ Δ
  /-- `⟨[ P ]⟩ φ` -/
  | modal {Γ Γ' : Ctx} {Δ Δ' : GCtx} (m : Modality) (P : GProg C F Γ Δ Γ' Δ')
      (φ : GSpec C F Γ' Δ') : GSpec C F Γ Δ
  /-- `{x := e} φ` -/
  | upd {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : GVar F Δ T) (e : GExp (Read C Γ) F Δ T)
      (φ : GSpec C F Γ Δ) : GSpec C F Γ Δ
  /-- `{T x := e} φ`, `x` declared. -/
  | decl {Γ : Ctx} {Δ : GCtx} {T : GTy} (x : Var) (e : Option (GExp (Read C Γ) F Δ T))
      (φ : GSpec C F Γ (T :: Δ)) : GSpec C F Γ Δ

/-- **`φ` holds in the runtime state `σ` and the ghost state `g`.**  A
modality reads its run as `holds` does (`Modality.afterRunTR`): both accept
exhaustion, neither a panic, the diamond no other halt. -/
def GSpec.sat : {Γ : Ctx} → {Δ : GCtx} → State C Γ → GSt F Δ → GSpec C F Γ Δ → Prop
  | _, _, σ, _, .base φ => φ.sat σ
  | _, _, σ, g, .eq a b => a.eval (Read.eval σ) g = b.eval (Read.eval σ) g
  | _, _, σ, g, .le a b => (show Int from a.eval (Read.eval σ) g) ≤ b.eval (Read.eval σ) g
  | _, _, σ, g, .not φ => ¬ sat σ g φ
  | _, _, σ, g, .and φ ψ => sat σ g φ ∧ sat σ g ψ
  | _, _, σ, g, .imp φ ψ => sat σ g φ → sat σ g ψ
  | _, _, σ, g, .modal m P φ => m.afterRunTR (fun o => sat o.1.st o.2 φ) (P.run σ g)
  | _, _, σ, g, .upd x e φ => sat σ (g.set x (e.eval (Read.eval σ) g)) φ
  | _, _, σ, g, .decl (T := T) x e φ => sat σ ((GhostStmt.decl T x e).run (Read.eval σ) g) φ

/-- Valid: true in every runtime state of the empty context, whatever the
ghost fields and ghost locals hold. -/
def GSpec.Valid {Δ : GCtx} (φ : GSpec C F [] Δ) : Prop :=
  ∀ (σ : State C []) (g : GSt F Δ), φ.sat σ g

/-- `Spec`'s own reading of its modality, in one form for both. -/
theorem specModal_sat {Γ Γ' : Ctx} (m : Modality) (P : Prog C Γ Γ') (φ : Spec C Γ')
    (σ : State C Γ) :
    (specModal m P φ).sat σ ↔ m.afterRunTR (fun o : Out C σ.H Γ' => φ.sat o.st) (Prog.run σ P) := by
  cases m
  all_goals
    simp only [specModal, Spec.sat, Modality.afterRunTR]
    generalize Prog.run σ P = r
    rcases r with e | o
    · cases e <;> simp [Modality.onTHalt]
    · simp

end Solidity.GhostState
