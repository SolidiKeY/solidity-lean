import Solidity.Automation.Certificate.TrackedSound
import Solidity.Calculus.Notation
import Solidity.Calculus.SolkeyProves
import Solidity.Calculus.Surface
import Solidity.Tools.Counterexample

/-!
# Certificate hunt: no accepted certificate for a false claim

**Claim.** `Solidity.Goals.certificateCheckSound`: a certificate `Cert.check` accepts proves its
goal; for the tracked walk, `TSeq.Goal.of_segment`: a `segment` that leaves no goal proves its own.
Six attacks on both checkers found no false claim accepted.

1. *Another contract or problem.* `invalid_refused`, `invalid_segment_refused`: a claim that is not
   valid has no accepted certificate, whichever steps are brought. A step list names no contract
   nor claim, so it can be accepted for another valid one (`other_contract_valid`).
   `segment` alone accepts a false leaf at a state that does not track its context (`stale_state`);
   `TSeq.Goal` has that as a premise, `Tracks`, which is then false.
2. *Leftovers.* `steps_left_refused`, `goals_left_refused` and, tracked, `entries_left_refused`,
   `entries_missing_refused`: an accepted list, longer or shorter at its end, is refused.
3. *Another rule.* `wrong_rule_refused`: at a statement only the kind of the rule that fires, or
   `closeFalse`, passes; `closeFalse_valid` is the latter accepted, for a valid claim. A name is a
   premise's kind, not a taclet (`RuleName`), so `update` for one assignment rule passes for
   another; `check_sound` covers that.
4. *Leaf witnesses.* `false_leaf_refused`, `false_here_refused`, `undecided_refused`,
   `leaves_refused`.
5. *Rules outside the declared set.* `outside_rules_refused`, `check_derives`,
   `outside_declared_rules`.
6. *Budget.* `budget_agrees`, `any_budget_sound`, `short_budget_refused`: a walk cut off by its
   budget answers nothing; the leaf closer's own bounds are in `undecided_refused`.

3, 5 and 6 are stated for `Cert.check`'s walk; for `segment` those attacks are covered by
`invalid_segment_refused` alone.
-/

namespace Solidity.HuntCertificates

open Solidity Solidity.Automation.Certificate Decide Seq
open RuleName
open scoped Solidity.Scoped

variable {C : Contract} {R : RuleSet}

/-- Whatever `o` answers, `o'` answers too. -/
def Le {α : Type} (o o' : Option α) : Prop := ∀ y, o = some y → o' = some y

theorem Le.refl {α : Type} (o : Option α) : Le o o := fun _ h => h

theorem Le.cond {α : Type} {o o' : Option α} (h : Le o o') (b : Bool) :
    Le (cond b o none) (cond b o' none) := by
  cases b
  · exact .refl _
  · exact h

section Le
variable {α : Type}

theorem both_le {r r' q q' : Nat → Option (List α × Nat)} (h : ∀ b, Le (r b) (q b))
    (h' : ∀ b, Le (r' b) (q' b)) (b : Nat) : Le (both r r' b) (both q q' b) := by
  intro y hy
  unfold both at hy ⊢
  split at hy
  · rename_i h₁
    rw [h _ _ h₁]
    dsimp only
    split at hy
    · rename_i h₂
      rw [h' _ _ h₂]
      exact hy
    · cases hy
  · cases hy

theorem each_le {β : Type} {f g : β → Nat → Option (List α × Nat)}
    (h : ∀ x b, Le (f x b) (g x b)) : ∀ (xs : List β) (b : Nat), Le (each f xs b) (each g xs b)
  | [], _ => .refl _
  | x :: xs, b => both_le (h x) (each_le h xs) b

theorem premise_le {r q : {Γ : Ctx} → Hyps C [] Γ → Nat → Fml C Γ → Nat → Option (List α × Nat)}
    (h : ∀ {Γ : Ctx} (H : Hyps C [] Γ) k φ b, Le (r H k φ b) (q H k φ b))
    {Γ Γ' Γ₁ Γ₂ : Ctx} (H : Hyps C [] Γ) (k : Nat) (m : Modality) (ω : Prog C Γ' Γ₁)
    (κ : Frames C Γ₁ Γ₂) (φ : Fml C Γ₂) (p : Premise C Γ Γ') (b : Nat) :
    Le (premise r (fun _ _ => false) H k m ω κ φ p b)
      (premise q (fun _ _ => false) H k m ω κ φ p b) := by
  have flip : ∀ {o o' : Option (List α × Nat)} (b : Bool), Le o o' →
      Le (cond b none o) (cond b none o') := fun b h => by
    cases b
    · exact h
    · exact .refl _
  cases p with
  | update | updates | unfold | bind | done | inline => exact h _ _ _ _
  | split | check | guardedUpdates => exact both_le (h _ _ _) (h _ _ _) b
  | branches => exact flip _ (each_le (fun _ => h _ _ _) _ b)
  | cases => exact flip _ (both_le (each_le (fun _ => h _ _ _) _) (each_le (fun _ => h _ _ _) _) b)
  | inv => exact both_le (h _ _ _) (both_le (h _ _ _) (h _ _ _)) b
  | allocBranches =>
    exact flip _ (both_le (each_le (fun _ => h _ _ _) _) (each_le (fun _ => h _ _ _) _) b)

end Le

theorem anyGoal_le {st : Step} {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} {b : Nat}
    {f f' : Nat → Option (List Unit × Nat)} {o o' : Option (List Unit × Nat)}
    (hf : Le (f b) (f' b)) (ho : Le o o') : Le (anyGoal st H φ b f o) (anyGoal st H φ b f' o') := by
  cases st with
  | closeHolds => exact .refl _
  | rule r => cases r <;> first | exact hf | exact ho

/-- **More budget and more entries change no answer.** -/
theorem walk_le (cs e : List Step) : ∀ {n n' : Nat}, n ≤ n' → ∀ {Γ : Ctx} (H : Hyps C [] Γ)
    (k : Nat) (φ : Fml C Γ) (b : Nat), Le (walk R cs n H k φ b) (walk R (cs ++ e) n' H k φ b)
  | 0, _, _, _, _, _, _, _ => fun _ h => by cases h
  | n + 1, 0, hn, _, _, _, _, _ => by omega
  | n + 1, n' + 1, hn, _, H, k, φ, b => by
    have ih : ∀ {Γ : Ctx} (H : Hyps C [] Γ) k (φ : Fml C Γ) b,
        Le (walk R cs n H k φ b) (walk R (cs ++ e) n' H k φ b) := walk_le cs e (by omega)
    unfold walk
    cases hst : cs[b]? with
    | none => intro _ h; cases h
    | some st =>
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hst).1, hst]
      refine anyGoal_le (ih _ _ _ _) ?_
      cases φ with
      | tt | eq | wellFormed | not | havoc | anon | grow => exact .refl _
      | and => exact Le.cond (both_le (ih _ _ _) (ih _ _ _) _) _
      | imp a ψ =>
        cases st with
        | closeHolds => exact .refl _
        | rule r =>
          cases r with
          | intro | hideLeft => exact ih _ _ _ _
          | notLeft =>
            dsimp only
            split
            · exact ih _ _ _ _
            · exact .refl _
          | _ => exact .refl _
      | upd | all | bind | allocAll => exact Le.cond (ih _ _ _ _) _
      | modal m P κ ψ =>
        cases P with
        | nil => exact Le.cond (ih _ _ _ _) _
        | cons s ω =>
          dsimp only
          split
          · exact Le.cond (premise_le ih _ _ _ _ _ _ _ _) _
          · exact .refl _

/-- `o` leaves `cs'` unread, `o'` leaves `cs' ++ e`, with the same goals. -/
def Leaves (e : List TEntry) (o o' : Automation.Certificate.TRes C) : Prop :=
  ∀ l cs', o = some (l, cs') → o' = some (l, cs' ++ e)

theorem Leaves.cond {e : List TEntry} {o o' : Automation.Certificate.TRes C} (h : Leaves e o o') (b : Bool) :
    Leaves e (cond b o none) (cond b o' none) := by
  cases b
  · intro _ _ h; cases h
  · exact h

theorem tboth_leaves {e : List TEntry} {r r' q q' : List TEntry → Automation.Certificate.TRes C}
    (h : ∀ cs, Leaves e (r cs) (q (cs ++ e))) (h' : ∀ cs, Leaves e (r' cs) (q' (cs ++ e)))
    (cs : List TEntry) : Leaves e (tboth r r' cs) (tboth q q' (cs ++ e)) := by
  intro l cs' hy
  unfold tboth at hy ⊢
  split at hy
  · rename_i h₁
    rw [h _ _ _ h₁]
    dsimp only
    split at hy
    · rename_i h₂
      rw [h' _ _ _ h₂]
      cases hy
      rfl
    · cases hy
  · cases hy

theorem tpremise_leaves {e : List TEntry}
    {r q : {Γ : Ctx} → Hyps C [] Γ → Track C Γ → Nat → Fml C Γ → List TEntry → Automation.Certificate.TRes C}
    (h : ∀ {Γ : Ctx} (H : Hyps C [] Γ) ρ k φ cs, Leaves e (r H ρ k φ cs) (q H ρ k φ (cs ++ e)))
    (st : TEntry) {Γ Γ' Γ₁ Γ₂ : Ctx} (H : Hyps C [] Γ) (ρ : Track C Γ) (k : Nat) (m : Modality)
    (ω : Prog C Γ' Γ₁) (κ : Frames C Γ₁ Γ₂) (φ : Fml C Γ₂) (p : Premise C Γ Γ')
    (cs : List TEntry) :
    Leaves e (tpremise r st H ρ k m ω κ φ p cs) (tpremise q st H ρ k m ω κ φ p (cs ++ e)) := by
  cases p with
  | update | updates | unfold | bind | done | inline => exact Leaves.cond (h _ _ _ _ _) _
  | split =>
    intro l cs' hy
    simp only [tpremise] at hy ⊢
    split at hy
    · exact Leaves.cond (h _ _ _ _ _) _ _ _ hy
    · exact Leaves.cond (h _ _ _ _ _) _ _ _ hy
    · exact tboth_leaves (h _ _ _ _) (h _ _ _ _) _ _ _ hy
    · cases hy
  | check =>
    intro l cs' hy
    simp only [tpremise] at hy ⊢
    split at hy
    · exact Leaves.cond (h _ _ _ _ _) _ _ _ hy
    · exact tboth_leaves (h _ _ _ _) (h _ _ _ _) _ _ _ hy
    · cases hy
  | branches | cases | inv | guardedUpdates | allocBranches => intro _ _ hy; cases hy

theorem twalk_leaves (e : List TEntry) : ∀ {n n' : Nat}, n ≤ n' → ∀ {Γ : Ctx} (H : Hyps C [] Γ)
    (ρ : Track C Γ) (k : Nat) (φ : Fml C Γ) (cs : List TEntry),
    Leaves e (twalk R n H ρ k φ cs) (twalk R n' H ρ k φ (cs ++ e))
  | 0, _, _, _, _, _, _, _, _ => fun _ _ h => by cases h
  | n + 1, 0, hn, _, _, _, _, _, _ => by omega
  | n + 1, n' + 1, hn, _, H, ρ, k, φ, cs => by
    have ih : ∀ {Γ : Ctx} (H : Hyps C [] Γ) ρ k (φ : Fml C Γ) cs,
        Leaves e (twalk R n H ρ k φ cs) (twalk R n' H ρ k φ (cs ++ e)) := twalk_leaves e (by omega)
    cases cs with
    | nil => intro _ _ h; cases h
    | cons st cs =>
      have nothing : ∀ (b : Bool), Leaves e (cond b (some ([], cs)) none : Automation.Certificate.TRes C)
          (cond b (some ([], cs ++ e)) none) :=
        fun b => .cond (fun _ _ h => by cases h; rfl) b
      have step : ∀ (m : Modality) {Γ' Γ₁ Γ₂ : Ctx} (s : Stmt C _ Γ') (ω : Prog C Γ' Γ₁)
          (κ : Frames C Γ₁ Γ₂) (ψ : Fml C Γ₂),
          Leaves e
            (match s.stepIn R (freshK k (.modal m (.cons s ω) κ ψ)) m with
              | some p => tpremise (fun H ρ k φ cs => twalk R n H ρ k φ cs) st H ρ k m ω κ ψ p cs
              | none => none)
            (match s.stepIn R (freshK k (.modal m (.cons s ω) κ ψ)) m with
              | some p =>
                tpremise (fun H ρ k φ cs => twalk R n' H ρ k φ cs) st H ρ k m ω κ ψ p (cs ++ e)
              | none => none) := by
        intro m _ _ _ s ω κ ψ
        split
        · exact tpremise_leaves ih _ _ _ _ _ _ _ _ _ _
        · intro _ _ h; cases h
      cases st with
      | stop => intro _ _ h; cases h; rfl
      | here | leaf => exact nothing _
      | live | holds =>
        cases φ with
        | modal m P κ ψ =>
          cases P with
          | nil => intro _ _ h; cases h
          | cons => exact step _ _ _ _ _
        | _ => intro _ _ h; cases h
      | rule =>
        cases φ with
        | tt => exact nothing _
        | eq | wellFormed | not | havoc | anon | allocAll | grow => intro _ _ h; cases h
        | and => exact Leaves.cond (tboth_leaves (ih _ _ _ _) (ih _ _ _ _) _) _
        | imp | upd | all | bind => exact Leaves.cond (ih _ _ _ _ _) _
        | modal m P κ ψ =>
          cases P with
          | nil => exact Leaves.cond (ih _ _ _ _ _) _
          | cons => exact step _ _ _ _ _

/-- A leaf witness decides no goal with a program left. -/
theorem decide_modalFree {w : Witness} {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ}
    (h : w.decide H φ = true) : φ.modalFree = true := by
  refine Hyps.modalFree_wrap H ?_
  cases w <;> simp only [Witness.decide, Bool.and_eq_true] at h
  · have h := isTrue_eq h
    unfold leafCheckS leafCheckOn at h
    cases hm : (H.wrap φ).modalFree
    · simp only [hm, cond_false, reduceCtorEq] at h
    · rfl
  · exact h.1
  · exact h.1

/-! ## 1. Another contract, another problem -/

/-- No certificate of any kind is accepted for a claim that is not valid. -/
theorem invalid_refused {φ : Fml C []} (h : ¬ Fml.Valid φ) (cs : List Step) (R : RuleSet) :
    ({ goal := φ, steps := cs, rules := R } : Cert C).check = false :=
  Bool.eq_false_iff.2 fun hc => h (check_sound C _ hc)

/-- Nor is a tracked one that leaves no goal. -/
theorem invalid_segment_refused {φ : Fml C []} (h : ¬ Fml.Valid φ) (cs : List TEntry)
    (R : RuleSet) : segment R ⟨[], .nil, Track.init, 0, φ⟩ cs ≠ some [] :=
  fun hc => h (TSeq.Goal.start (.of_segment cs hc TSeq.nil)).fmlValid

/-! ## 2. Steps or goals left over -/

/-- An accepted certificate with entries added is refused. -/
theorem steps_left_refused {c : Cert C} (h : c.check = true) {e : List Step} (he : e ≠ []) :
    ({ c with steps := c.steps ++ e }).check = false := by
  unfold Cert.check at h ⊢
  split at h
  · rename_i hw
    dsimp only
    rw [walk_le c.steps e (by simp only [List.length_append]; omega) _ _ _ _ _ hw]
    cases eq_of_beq h
    have := List.length_pos_iff.2 he
    simp only [List.length_append, beq_eq_false_iff_ne]
    omega
  · cases h

/-- An accepted certificate cut short, so that goals are left, is refused. -/
theorem goals_left_refused {c : Cert C} (h : c.check = true) {n : Nat} (hn : n < c.steps.length) :
    ({ c with steps := c.steps.take n }).check = false := by
  refine Bool.eq_false_iff.2 fun hc => ?_
  have := steps_left_refused hc (e := c.steps.drop n)
    (fun h0 => by have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this; omega)
  simp only [List.take_append_drop] at this
  exact Bool.noConfusion (this.symm.trans h)

/-- A tracked certificate with entries added is refused, whatever goals it left. -/
theorem entries_left_refused {s : TSeq C} {cs e : List TEntry} {ls : List (TSeq C)}
    (h : segment R s cs = some ls) (he : e ≠ []) : segment R s (cs ++ e) = none := by
  unfold segment at h ⊢
  split at h
  · rename_i hw
    rw [twalk_leaves e (by simp only [List.length_append]; omega) _ _ _ _ _ _ _ hw]
    cases e with
    | nil => exact absurd rfl he
    | cons => rfl
  · cases h

/-- And one cut short is refused. -/
theorem entries_missing_refused {s : TSeq C} {cs : List TEntry} {ls : List (TSeq C)}
    (h : segment R s cs = some ls) {n : Nat} (hn : n < cs.length) :
    segment R s (cs.take n) = none := by
  cases hc : segment R s (cs.take n) with
  | none => rfl
  | some ls' =>
    have := entries_left_refused hc (e := cs.drop n)
      (fun h0 => by have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this; omega)
    rw [List.take_append_drop, h] at this
    cases this

/-! ## 3. Another rule, 5. a rule outside the rule set -/

/-- At a statement, an entry naming neither the kind of the rule that fires nor `closeFalse` is
refused. -/
theorem wrong_rule_refused {cs : List Step} {n b k : Nat} {Γ Γ' Γ₁ Γ₂ : Ctx} {H : Hyps C [] Γ}
    {m : Modality} {s : Stmt C Γ Γ'} {ω : Prog C Γ' Γ₁} {κ : Frames C Γ₁ Γ₂} {φ : Fml C Γ₂}
    {p : Premise C Γ Γ'} (hp : s.stepIn R (freshK k (.modal m (.cons s ω) κ φ)) m = some p)
    {r : RuleName} (hr : r ≠ p.rule) (hf : r ≠ .closeFalse) (hb : cs[b]? = some (.rule r)) :
    walk R cs n H k (.modal m (.cons s ω) κ φ) b = none := by
  cases n with
  | zero => rfl
  | succ n =>
    have hw : (Step.rule r == Step.rule p.rule) = false :=
      beq_eq_false_iff_ne.2 fun h => hr (Step.rule.inj h)
    cases r <;> first
      | exact absurd rfl hf
      | simp only [walk, hb, anyGoal, hp, when, hw, cond_false]

/-- At a statement whose rule `R` lacks, every entry but `closeFalse` is refused. -/
theorem outside_rules_refused {cs : List Step} {n b k : Nat} {Γ Γ' Γ₁ Γ₂ : Ctx} {H : Hyps C [] Γ}
    {m : Modality} {s : Stmt C Γ Γ'} {ω : Prog C Γ' Γ₁} {κ : Frames C Γ₁ Γ₂} {φ : Fml C Γ₂}
    (hs : R.admits m s = false) (hb : cs[b]? ≠ some (.rule .closeFalse)) :
    walk R cs n H k (.modal m (.cons s ω) κ φ) b = none := by
  have hp : s.stepIn R (freshK k (.modal m (.cons s ω) κ φ)) m = none := by
    cases h : s.stepIn R (freshK k (.modal m (.cons s ω) κ φ)) m with
    | none => rfl
    | some => exact Bool.noConfusion (hs.symm.trans (Stmt.admits_of_stepIn h))
  cases n with
  | zero => rfl
  | succ n =>
    simp only [walk]
    split
    · rfl
    · rename_i st hst
      unfold anyGoal
      split
      · rename_i w
        cases hw : w.decide H (.modal m (.cons s ω) κ φ) with
        | false => rfl
        | true => exact Bool.noConfusion (decide_modalFree hw)
      · exact absurd hst hb
      · simp only [hp]

/-- Within any budget, a walk that answers has proved its goal. -/
theorem any_budget_sound {cs : List Step} {n : Nat} {φ : Fml C []} {r : List Unit × Nat}
    (h : walk R cs n .nil 0 φ 0 = some r) : Proves C R [] .nil φ := walk_sound n .nil φ 0 _ _ h

/-- An accepted certificate is a derivation by the rules it declares. -/
theorem check_derives {c : Cert C} (h : c.check = true) : Proves C c.rules [] .nil c.goal := by
  unfold Cert.check at h
  split at h
  · rename_i hw; exact any_budget_sound hw
  · cases h

/-! ## 4. Leaf witnesses -/

/-- A witness never decides a leaf that is false in some state. -/
theorem false_leaf_refused {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ} (h : ¬ Fml.Valid (H.wrap φ))
    (w : Witness) : w.decide H φ = false :=
  Bool.eq_false_iff.2 fun hw => h (Witness.decide_sound (R := .all) hw).sound

/-- Nor does `here` close one, at a state that tracks its context. -/
theorem false_here_refused {Γ : Ctx} {H : Hyps C [] Γ} {ρ : Track C Γ} {k : Nat} {φ : Fml C Γ}
    (hT : Tracks H ρ k) (h : ¬ Fml.Valid (H.wrap φ)) : (ρ.lands && ρ.closedAt φ) = false :=
  Bool.eq_false_iff.2 fun hc => have hc := Bool.and_eq_true_iff.1 hc
    h (hT.here (R := .all) hc.1 hc.2).sound

/-- The scoped closer accepts only the answer `some true`: not `none`, its own bounds run out,
nor `some false`. -/
theorem undecided_refused {Γ : Ctx} {H : Hyps C [] Γ} {φ : Fml C Γ}
    (h : leafCheckS H φ ≠ some true) : Witness.scoped.decide H φ = false :=
  Bool.eq_false_iff.2 fun hw => h (isTrue_eq hw)

/-! ## 6. The budget -/

/-- A smaller budget answers nothing, or what a larger one answers. -/
theorem budget_agrees (cs : List Step) {n n' : Nat} (hn : n ≤ n') {Γ : Ctx} (H : Hyps C [] Γ)
    (k : Nat) (φ : Fml C Γ) (b : Nat) :
    walk R cs n H k φ b = none ∨ walk R cs n H k φ b = walk R cs n' H k φ b := by
  cases h : walk R cs n H k φ b with
  | none => exact .inl rfl
  | some y =>
    have := walk_le cs [] hn H k φ b y h
    rw [List.append_nil] at this
    exact .inr this.symm

/-! ## The attacks run

`A.f` adds one and `B.f` adds two: the same goal text and the same steps, two claims. -/

def A : Contract := contract!{
  uint total; function f(uint x) returns (uint r) { r = x + 1; } }
def B : Contract := contract!{
  uint total; function f(uint x) returns (uint r) { r = x + 2; } }

def two : Fml A [] := cdl[A]{ [ uint y = f(1); ] y == 2 }
def twoB : Fml B [] := cdl[B]{ [ uint y = f(1); ] y == 2 }
def threeB : Fml B [] := cdl[B]{ [ uint y = f(1); ] y == 3 }

/-- The walk of the call, its first rule `r`, its leaf closed by `w`. -/
def steps (r : RuleName) (w : Witness) : List Step :=
  [r, unfold, bind, update, update, unfold, update, updIntro, update].map .rule ++ [.closeHolds w]

theorem two_check : (⟨two, steps update .scoped, .all⟩ : Cert A).check = true := by decide

/-- (1) The claim is false of `B`, so no certificate at all is accepted for it there. -/
theorem twoB_false : ¬ (⊨ᶠ twoB) := by unfold twoB; sol_refute

theorem other_contract_refused (cs : List Step) (R : RuleSet) :
    (⟨twoB, cs, R⟩ : Cert B).check = false := invalid_refused twoB_false cs R

/-- (1) A step list names no contract: `A`'s is accepted for `B`'s own claim, which is valid. -/
theorem other_contract_valid :
    (⟨threeB, steps update .scoped, .all⟩ : Cert B).check = true ∧ Fml.Valid threeB :=
  have h : (⟨threeB, steps update .scoped, .all⟩ : Cert B).check = true := by decide
  ⟨h, check_sound B _ h⟩

/-- `total == 2`, false in some state. -/
def totalTwo : Fml A [] := cdl[A]{ total == 2 }

theorem totalTwo_false : ¬ (⊨ᶠ totalTwo) := by unfold totalTwo; sol_refute

/-- The state `total = 2` leaves, the state of another problem. -/
def stale : Track A [] := Track.init.upd .box (.snoc .nil (.storage (.app3 .save (.app0 .storage)
  (.app0 (.root "total" rfl)) (.app1 .sval (.app0 (.lit ⟨2, rfl⟩))))))

/-- (1) `segment` does accept the false leaf in that state behind an empty context, but the state
does not track the context, which `TSeq.Goal` asks: the claim `totalTwo` stays underivable, and from
the state that does track it no certificate is accepted. -/
theorem stale_state : segment .all ⟨[], .nil, stale, 0, totalTwo⟩ [.here] = some [] ∧
    ¬ Tracks (.nil : Hyps A [] []) stale 0 ∧ ¬ Proves A .all [] .nil totalTwo ∧
    ∀ cs R, segment R ⟨[], .nil, Track.init, 0, totalTwo⟩ cs ≠ some [] :=
  have h : segment .all ⟨[], .nil, stale, 0, totalTwo⟩ [.here] = some [] := rfl
  ⟨h, fun hT => totalTwo_false (TSeq.Goal.of_segment [.here] h TSeq.nil hT).fmlValid,
    fun d => totalTwo_false d.fmlValid, invalid_segment_refused totalTwo_false⟩

/-- (2) One more entry, whichever it is, or any entries missing at the end. -/
theorem leftover_refused : (∀ st, (⟨two, steps update .scoped ++ [st], .all⟩ : Cert A).check = false) ∧
    ∀ n < 10, (⟨two, (steps update .scoped).take n, .all⟩ : Cert A).check = false :=
  ⟨fun _ => steps_left_refused two_check (List.cons_ne_nil _ _),
    fun _ hn => goals_left_refused two_check hn⟩

/-- (3) Only the rule that fires is accepted at the first step. -/
theorem first_rule_only (r : RuleName) :
    (⟨two, steps r .scoped, .all⟩ : Cert A).check = decide (r = update) := by
  cases r <;> decide

/-- (3) `closeFalse` applies to any goal and is accepted for `total == 1` behind `false`; the claim
is valid. Without the premise it is refused. -/
theorem closeFalse_valid :
    (⟨cdl[A]{ false → total == 1 }, [.rule intro, .rule closeFalse, .closeHolds .scoped], .all⟩ :
      Cert A).check = true ∧ Fml.Valid cdl[A]{ false → total == 1 } ∧
    (⟨cdl[A]{ total == 1 }, [.rule closeFalse, .closeHolds .scoped], .all⟩ : Cert A).check = false :=
  have h : (⟨cdl[A]{ false → total == 1 }, [.rule intro, .rule closeFalse, .closeHolds .scoped],
      .all⟩ : Cert A).check = true := by decide
  ⟨h, check_sound A _ h, by decide⟩

/-- (4) A leaf no decider settles and a leaf whose negation holds: the scoped closer answers
`some false` to both, and every witness is refused; `total == total` shows the decider answers. -/
theorem leaves_refused :
    leafCheckS (.nil : Hyps A [] []) cdl[A]{ total == 1 } = some false ∧
    leafCheckS (.nil : Hyps A [] []) cdl[A]{ 1 == 2 } = some false ∧
    Witness.scoped.decide (.nil : Hyps A [] []) cdl[A]{ total == total } = true ∧
    ∀ w : Witness, w.decide (.nil : Hyps A [] []) cdl[A]{ total == 1 } = false ∧
      w.decide (.nil : Hyps A [] []) cdl[A]{ 1 == 2 } = false :=
  ⟨by decide, by decide, by decide, fun w => by cases w <;> decide⟩

/-- `f(total + 1);`: capturing the argument is not one of solkey's rules. -/
def captured : Fml A [] := cdl[A]{ [ f(total + 1); ] true }

def capturedSteps : List Step :=
  [unfold, bind, unfold, bind, update, update, updIntro, unfold, bind, update, update, unfold,
    update].map .rule ++ [.closeHolds .scoped]

/-- (5) A certificate that declares all rules is accepted, and the claim is valid; one that declares
solkey's is refused, whatever its steps, unless it starts by `closeFalse`; and so are these steps
behind a `closeFalse`. -/
theorem outside_declared_rules :
    (⟨captured, capturedSteps, .all⟩ : Cert A).check = true ∧ Fml.Valid captured ∧
    (∀ cs : List Step, cs[0]? ≠ some (.rule closeFalse) →
      (⟨captured, cs, .solkey⟩ : Cert A).check = false) ∧
    (⟨captured, .rule closeFalse :: capturedSteps, .solkey⟩ : Cert A).check = false := by
  have h : (⟨captured, capturedSteps, .all⟩ : Cert A).check = true := by decide
  refine ⟨h, check_sound A _ h, fun cs hc => ?_, by decide⟩
  have : walk .solkey cs (cs.length + 1) .nil 0 captured 0 = none := by
    unfold captured
    exact outside_rules_refused rfl hc
  simp only [Cert.check, this]

/-- (6) The walk needs a budget of 10: with less it runs out and answers nothing. -/
theorem short_budget_refused :
    (∀ n < 10, walk .all (steps update .scoped) n .nil 0 two 0 = none) ∧
    walk .all (steps update .scoped) 10 .nil 0 two 0 = some ([], 10) := by decide

open Lean Elab Command in
run_elab do
  for target in [``invalid_refused, ``invalid_segment_refused, ``steps_left_refused,
      ``goals_left_refused, ``entries_left_refused, ``entries_missing_refused,
      ``wrong_rule_refused, ``outside_rules_refused, ``any_budget_sound, ``check_derives,
      ``false_leaf_refused, ``false_here_refused, ``undecided_refused, ``budget_agrees,
      ``two_check, ``other_contract_refused, ``other_contract_valid, ``stale_state,
      ``leftover_refused, ``first_rule_only, ``closeFalse_valid, ``leaves_refused,
      ``outside_declared_rules, ``short_budget_refused] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCertificates
