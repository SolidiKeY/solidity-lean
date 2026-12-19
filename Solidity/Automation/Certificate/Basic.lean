import Solidity.Automation.LeafReflection
import Solidity.Calculus.ProvesDerive

/-!
# Small proof certificates (U04)

A certificate is the walk a search selected, written down: the rule applied
at each goal, in pre-order, named by the `Proves` constructor it is
(`Calculus/Proves.lean`), and at each leaf the proved decider that closes it
(`Witness`).  `Cert.check` follows the list and does no search: at a
modality it fires the one rule `Stmt.step` has (`Stmt.stepIn`), checks that
the certificate names that rule's kind, and hands the premise's goals to the
next entries (`Seq.premise`, with no branch refuted); a leaf's witness is
checked by its decider (`Seq.leafCheckS`, `Leaf.check`).
Every entry is consumed exactly once: the kernel's work is one `Stmt.step`
per rule entry plus each leaf's decider, with no search.  `Certificate/Sound.lean` proves an accepted certificate's goal valid.
-/

namespace Solidity.Automation.Certificate

open Solidity Decide Seq

variable {C : Contract}

/-- A proved leaf decider, chosen per leaf. -/
inductive Witness where
  /-- The walk's scoped closer (`Seq.leafCheckS`: `Seq.checkCore` on the
  wrapped sequent, once no modality is left). -/
  | scoped
  /-- Reflected leaf checking, every premise dropped (`Leaf.check Leaf.dropAll`). -/
  | reflectAll
  /-- Reflected leaf checking, closed-spec policy (`Leaf.check Leaf.dropTrue`). -/
  | reflectTrue
  deriving DecidableEq, Repr

/-- A rule of the scoped calculus, by its `Proves` constructor's name
(`intro` is `impRight`, `allIntro` `allRight`, `empty` `emptyModality`).  At a
modality the taclet is the one `Stmt.step` fires, which is a function of the
statement (`Taclet.toStep`), so the name is that of its premise's kind:
`update` for `localValueAssign` and `storageRootWriteStore` alike.  `merge`,
`updRw` and `rewrite` are not certified. -/
inductive RuleName where
  | intro | notLeft | hideLeft | andIntro | allIntro | updIntro | bindIntro | allocIntro
  | empty | closeTrue | closeFalse
  | update | updates | guardedUpdates | unfold | bind | split | check | done | branches
  | cases | inv | inline | allocBranches
  deriving DecidableEq, Repr

/-- One entry of a certificate: a rule application, or a leaf closed by
`Proves.closeHolds` with the decider `w`. -/
inductive Step where
  | rule (r : RuleName)
  | closeHolds (w : Witness)
  deriving DecidableEq, Repr

/-- The `Proves` rule that takes a premise of this kind. -/
def _root_.Solidity.Premise.rule {Γ Γ' : Ctx} (p : Premise C Γ Γ') : RuleName :=
  Premise.casesOn (motive := fun _ _ => RuleName) p (fun _ => .update) (fun _ _ => .updates)
    (fun _ _ => .unfold) (fun _ _ _ => .bind) (fun _ _ _ _ _ => .split) (fun _ => .check)
    (fun _ => .done) (fun _ => .branches) (fun _ _ => .cases)
    (fun _ _ _ _ _ _ _ _ _ _ _ => .inv) (fun _ _ => .inline) (fun _ _ _ => .guardedUpdates)
    (fun _ _ _ _ _ _ => .allocBranches)

/-- `true` exactly for `some true`. -/
def isTrue : Option Bool → Bool
  | some true => true
  | _ => false

theorem isTrue_eq {o : Option Bool} (h : isTrue o = true) : o = some true := by
  cases o with
  | none => cases h
  | some b => cases b <;> first | rfl | cases h

/-- What the witness's decider says of the leaf `H ⊢ φ`. -/
def Witness.decide (w : Witness) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) : Bool :=
  match w with
  | .scoped => isTrue (leafCheckS H φ)
  | .reflectAll => (H.wrap φ).modalFree && isTrue (Leaf.check Leaf.dropAll (H.wrap φ))
  | .reflectTrue => (H.wrap φ).modalFree && isTrue (Leaf.check Leaf.dropTrue (H.wrap φ))

/-- A step that applies to any goal: a leaf closed by its witness, or
`closeFalse`; otherwise `other`, the step read on the goal's shape. -/
def anyGoal (st : Step) {Γ : Ctx} (H : Hyps C [] Γ) (φ : Fml C Γ) (b : Nat)
    (ff : Nat → Option (List Unit × Nat)) (other : Option (List Unit × Nat)) :
    Option (List Unit × Nat) :=
  match st with
  | .closeHolds w => cond (w.decide H φ) (some ([], b)) none
  | .rule .closeFalse => ff b
  | _ => other

/-- `x` when the step is the rule `r`. -/
def when (st : Step) (r : RuleName) (x : Option (List Unit × Nat)) : Option (List Unit × Nat) :=
  cond (st == .rule r) x none

/-- **The certificate's walk**: the entry at position `b` of `cs` is the
rule applied to the goal `H ⊢ φ` (`k` the largest index `H` binds); the
result is the position after the goal's subtree.  Fuel `n` bounds the
depth; nothing is searched. -/
def walk (R : RuleSet) (cs : List Step) :
    Nat → {Γ : Ctx} → Hyps C [] Γ → Nat → Fml C Γ → Nat → Option (List Unit × Nat)
  | 0, _, _, _, _, _ => none
  | n + 1, _, H, k, φ, b =>
    match cs[b]? with
    | none => none
    | some st => anyGoal st H φ (b + 1) (walk R cs n H k .ff) <|
      Fml.casesOn (motive := fun Γ _ => Hyps C [] Γ → Option (List Unit × Nat)) φ
        (tt := fun H => cond (st == .rule .closeTrue && H.boxOnly) (some ([], b + 1)) none)
        (eq := fun _ _ _ => none) (wellFormed := fun _ _ => none) (not := fun _ _ => none)
        (and := fun ψ χ H => when st .andIntro
          (both (walk R cs n H k ψ) (walk R cs n H k χ) (b + 1)))
        (imp := fun a ψ H => match st with
          | .rule .intro => walk R cs n (H.pre a) (max k a.maxIdx) ψ (b + 1)
          | .rule .hideLeft => walk R cs n H k ψ (b + 1)
          | .rule .notLeft => match a.negModal? with
            | some X => walk R cs n H k X (b + 1)
            | none => none
          | _ => none)
        (upd := fun m U ψ H => when st .updIntro (walk R cs n (H.upd m U) (max k U.maxIdx) ψ (b + 1)))
        (modal := fun m P κ ψ H =>
          Prog.casesOn (motive_2 := fun Γ Γ₁ _ => Frames C Γ₁ _ → Hyps C [] Γ →
              Option (List Unit × Nat)) P
            (fun κ H => when st .empty (walk R cs n H k (κ.exit m ψ) (b + 1)))
            (fun s ω κ H => match s.stepIn R (freshK k (.modal m (.cons s ω) κ ψ)) m with
              | some p => when st p.rule
                  (premise (fun H k φ b => walk R cs n H k φ b) (fun _ _ => false) H k m ω κ ψ p
                    (b + 1))
              | none => none) κ H)
        (havoc := fun _ _ => none)
        (all := fun x p ψ H => when st .allIntro (walk R cs n (H.all x p) (max k x.idx) ψ (b + 1)))
        (bind := fun m x t ψ H => when st .bindIntro
          (walk R cs n (H.bind m x t) (max k x.idx) ψ (b + 1)))
        (anon := fun _ _ _ => none)
        (allocAll := fun x A ψ H => when st .allocIntro
          (walk R cs n (H.allocAll x A) (max k x.idx) ψ (b + 1)))
        (grow := fun _ _ => none) H

/-- A certificate: a goal, and the walk that proves it under `rules`. -/
structure Cert (C : Contract) where
  goal : Fml C []
  steps : List Step
  rules : RuleSet := .all

/-- **The checker**: the walk from the empty context consumes every entry. -/
def Cert.check (c : Cert C) : Bool :=
  match walk c.rules c.steps (c.steps.length + 1) .nil 0 c.goal 0 with
  | some (_, b) => b == c.steps.length
  | none => false

end Solidity.Automation.Certificate
