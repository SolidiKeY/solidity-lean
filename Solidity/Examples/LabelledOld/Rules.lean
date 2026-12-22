import Solidity.Calculus.LabelledOld.Syntax
import Solidity.Examples.LabelledOld.Programs

/-!
# The rules of labelled programs, printed, and the refusals

Each rule as `dl{ labelled Λ, θ ⊢ [ P ] post ⇝ φ }`, read and printed back, and
the programs the rules refuse with the reason.
-/

namespace Solidity.Examples.LabelledOld.Rules

open Solidity.LabelledOld

section Printing

variable {C : Contract} {Γ Γ₁ Γ₂ Γ' Δ : Ctx} (θ : Thin Γ Δ) (Λ : Solidity.LabelledOld.Scope Δ) (L : Name)
  (A I : Claim C Γ) (c : Val C Γ .bool) (P : Labelled C Γ Γ₁) (P' : Labelled C Γ Γ₂)
  (ω : Labelled C Γ Γ') (S : Prog C Γ Γ)

/--
info: dl{labelled {S} label L: assert A; ‹ω› } : Labelled C Γ Γ'
-/
#guard_msgs in
#check dl{ labelled {S} label L: assert A; ‹ω› }
/--
info: dl{labelled if (c) { ‹P› } else { ‹P'› } ‹ω› } : Labelled C Γ Γ'
-/
#guard_msgs in
#check dl{ labelled if (c) { ‹P› } else { ‹P'› } ‹ω› }
/--
info: dl{labelled while (c) invariant (I) { ‹P› } ‹ω› } : Labelled C Γ Γ'
-/
#guard_msgs in
#check dl{ labelled while (c) invariant (I) { ‹P› } ‹ω› }
/--
info: @Derives.emptyModality : ∀ {C : Contract} {Γ Δ : Ctx} {θ : Thin Γ Δ} {Λ : LabelledOld.Scope Δ}
  {post : LabelledOld.Post C Γ Δ} {φ : Fml C Δ},
  post Ext.refl θ Λ φ → dl{labelled Λ, θ ⊢ [ skip ] fun {Δ'} => post ⇝ φ }
-/
#guard_msgs in
#check @Derives.emptyModality
/--
info: @Derives.labelCode : ∀ {C : Contract} {Γ Γ₁ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : LabelledOld.Scope Δ} {P : Prog C Γ Γ₁}
  {Q : Labelled C Γ₁ Γ'} {post : LabelledOld.Post C Γ' Δ} {φ : Fml C (Prog.wk θ P).fst},
  dl{labelled Λ.ext (Prog.wk θ P).snd.snd.ext, (Prog.wk θ P).snd.fst ⊢ [ ‹Q› ] fun {Δ'} e =>
      post ((Prog.wk θ P).snd.snd.ext.trans e) ⇝ φ } →
    dl{labelled Λ, θ ⊢ [ {P} ‹Q› ] fun {Δ'} => post ⇝ Fml.modal Modality.box (Prog.wk θ P).snd.snd Frames.nil φ }
-/
#guard_msgs in
#check @Derives.labelCode
/--
info: @Derives.labelCapture : ∀ {C : Contract} {Γ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : LabelledOld.Scope Δ} {L : Name}
  {Q : Labelled C Γ Γ'} {post : LabelledOld.Post C Γ' Δ} {φ : Fml C (Olds ++ Δ)},
  Λ.at? (Label.named L) = none →
    dl{labelled Scope.capture (Label.named L) Λ, θ.drop.drop ⊢ [ ‹Q› ] fun {Δ'} e =>
        post ((Ext.append Δ Olds).trans e) ⇝ φ } →
      dl{labelled Λ, θ ⊢ [ label L: ‹Q› ] fun {Δ'} => post ⇝ Fml.upd Modality.box (snapAt (Label.named L)) φ }
-/
#guard_msgs in
#check @Derives.labelCapture
/--
info: @Derives.labelAssert : ∀ {C : Contract} {Γ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : LabelledOld.Scope Δ} {A : Claim C Γ}
  {Q : Labelled C Γ Γ'} {post : LabelledOld.Post C Γ' Δ} {α φ : Fml C Δ},
  Λ.resolve θ A = Except.ok α →
    dl{labelled Λ, θ ⊢ [ ‹Q› ] fun {Δ'} => post ⇝ φ } →
      dl{labelled Λ, θ ⊢ [ assert A; ‹Q› ] fun {Δ'} => post ⇝ α.and (α.imp φ) }
-/
#guard_msgs in
#check @Derives.labelAssert
/--
info: @Derives.ifElseSplit : ∀ {C : Contract} {Γ Γ₁ Γ₂ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : LabelledOld.Scope Δ}
  {c : Val C Γ PrimTy.bool} {thn : Labelled C Γ Γ₁} {els : Labelled C Γ Γ₂} {Q : Labelled C Γ Γ'}
  {post : LabelledOld.Post C Γ' Δ} {φ φ₁ φ₂ : Fml C Δ},
  dl{labelled Λ, θ ⊢ [ ‹Q› ] fun {Δ'} => post ⇝ φ } →
    dl{labelled Λ, θ ⊢ [ ‹thn› ] fun {Δ'} => Post.pop φ ⇝ φ₁ } →
      dl{labelled Λ, θ ⊢ [ ‹els› ] fun {Δ'} => Post.pop φ ⇝ φ₂ } →
        dl{labelled Λ, θ ⊢ [ if (c) { ‹thn› } else { ‹els› } ‹Q› ] fun {Δ'} => post ⇝ splitFml (Val.wk θ c) φ₁ φ₂ }
-/
#guard_msgs in
#check @Derives.ifElseSplit
/--
info: @Derives.whileInvariantBox : ∀ {C : Contract} {Γ Γ₁ Γ' Δ : Ctx} {θ : Thin Γ Δ} {Λ : LabelledOld.Scope Δ} {I : Claim C Γ}
  {c : Val C Γ PrimTy.bool} {body : Labelled C Γ Γ₁} {Q : Labelled C Γ Γ'} {post : LabelledOld.Post C Γ' Δ}
  {ι φ φ₁ : Fml C Δ} {xs : List ((t : LTy) × Idx Δ t)} {hv : Option (List Name)},
  Λ.resolve θ I = Except.ok ι →
    (Prog.wk θ body.erase).snd.snd.frame = some (xs, hv) →
      dl{labelled Λ, θ ⊢ [ ‹Q› ] fun {Δ'} => post ⇝ φ } →
        dl{labelled Λ, θ ⊢ [ ‹body› ] fun {Δ'} => Post.pop ι ⇝ φ₁ } →
          dl{labelled Λ, θ ⊢ [ while (c) invariant (I) { ‹body› } ‹Q› ] fun {Δ'} => post ⇝
            ι.and (Fml.anonHavoc xs hv (ι.imp (splitFml (Val.wk θ c) φ₁ φ))) }
-/
#guard_msgs in
#check @Derives.whileInvariantBox

/-- `labelAssert`, written as it prints. -/
example {φ α : Fml C Δ} {post : Solidity.LabelledOld.Post C Γ' Δ} (hA : Λ.resolve θ A = .ok α)
    (h : dl{ labelled Λ, θ ⊢ [ ‹ω› ] post ⇝ φ }) :
    dl{ labelled Λ, θ ⊢ [ assert A; ‹ω› ] post ⇝ .and α (.imp α φ) } := .labelAssert hA h

end Printing

/-! ## Refusals -/

/-- `if (total < age) { label here; } else { label here; } assert total == \old@here(total);`:
refused, as in Dafny: a label's scope ends with its block, though both paths have one. -/
def bothBranches : Labelled StandardExample [] [] :=
  .ite someTest (.label "here" .nil) (.label "here" .nil) (.assert sameSince .nil)

example : bothBranches.obligation .tt (.now .tt) = .error (.outOfScope (.named "here")) := rfl

/-- `label here; label here;` -/
def twice : Labelled StandardExample [] [] := .label "here" (.label "here" .nil)

example : twice.obligation .tt (.now .tt) = .error (.redeclared "here") := rfl

/-- The read after one branch misses the label on the other. -/
theorem oneBranch_misses : MissesLabel oneBranch (.now .tt) :=
  .inl ⟨_, _, .named "here", .join (.els .nil .nil) .here, .head _, by decide⟩

/-- The read after the loop misses the label where the loop is not entered. -/
theorem afterLoop_misses : MissesLabel afterLoop (.now .tt) :=
  .inl ⟨_, _, .named "here", .done .here, .head _, by decide⟩

end Solidity.Examples.LabelledOld.Rules
