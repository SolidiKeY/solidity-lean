import Solidity.PredicateSpec.Meaning

/-!
# Accepted declarations

* `accepted_body`: with the predicates `translate` gives, each body is the
  translation of its declaration, whatever their order.
* `accepted_call`: a call means that body under the translated arguments.
* `accepted_acyclic`: no accepted predicate calls itself, however many calls
  lead back.
-/

namespace Solidity.PredicateSpec

open Solidity.SpecPred

variable {C : Contract}

/-- A clause translates in one way with more predicates, and those it calls
are there. -/
theorem form_mono {E E' : Env C} (hE : ∀ P a, E.find P = some a → E'.find P = some a) :
    (φ : Clause) → {sc : SpecCtx C} → {Γ : NCtx} → {ψ : Form C Γ.ctx} → φ.form E sc Γ = .ok ψ →
      φ.form E' sc Γ = .ok ψ ∧ ∀ P ∈ φ.calls, (E.find P).isSome := by
  intro φ
  induction φ with
  | expr e => exact fun h => ⟨h, nofun⟩
  | call P es =>
    intro sc Γ ψ h
    unfold Clause.form at h ⊢
    split at h <;> try cases h
    next a ha =>
    rw [hE P a ha]
    exact ⟨h, fun Q hQ => by cases List.mem_singleton.1 hQ; rw [ha]; rfl⟩
  | readAt x L e φ ih =>
    intro sc Γ ψ h
    unfold Clause.form at h ⊢
    split at h <;> try cases h
    next hx =>
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    obtain ⟨⟨_ | _, t⟩, ht, h⟩ := bind_ok.1 h <;> try cases h
    obtain ⟨t', ht', h⟩ := bind_ok.1 h
    obtain ⟨χ, hχ, h⟩ := bind_ok.1 h
    rw [if_neg hx]
    exact ⟨bind_ok.2 ⟨s, hs, bind_ok.2 ⟨_, ht, bind_ok.2 ⟨t', ht', bind_ok.2 ⟨χ, (ih hχ).1, h⟩⟩⟩⟩,
      (ih hχ).2⟩
  | old L φ ih =>
    intro sc Γ ψ h
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    exact ⟨bind_ok.2 ⟨s, hs, (ih h).1⟩, (ih h).2⟩
  | since L φ ih =>
    intro sc Γ ψ h
    obtain ⟨s, hs, h⟩ := bind_ok.1 h
    obtain ⟨χ, hχ, h⟩ := bind_ok.1 h
    exact ⟨bind_ok.2 ⟨s, hs, bind_ok.2 ⟨χ, (ih hχ).1, h⟩⟩, (ih hχ).2⟩
  | not φ ih =>
    intro sc Γ ψ h
    obtain ⟨χ, hχ, h⟩ := bind_ok.1 h
    exact ⟨bind_ok.2 ⟨χ, (ih hχ).1, h⟩, (ih hχ).2⟩
  | and φ φ' ih ih' | imp φ φ' ih ih' =>
    intro sc Γ ψ h
    obtain ⟨χ, hχ, h⟩ := bind_ok.1 h
    obtain ⟨χ', hχ', h⟩ := bind_ok.1 h
    exact ⟨bind_ok.2 ⟨χ, (ih hχ).1, bind_ok.2 ⟨χ', (ih' hχ').1, h⟩⟩,
      fun P hP => (List.mem_append.1 hP).elim ((ih hχ).2 P) ((ih' hχ').2 P)⟩
  | all p x φ ih =>
    intro sc Γ ψ h
    unfold Clause.form at h ⊢
    split at h <;> try cases h
    next hx =>
    obtain ⟨χ, hχ, h⟩ := bind_ok.1 h
    exact ⟨by rw [if_neg hx]; exact bind_ok.2 ⟨χ, (ih hχ).1, h⟩, (ih hχ).2⟩

/-- Each entry is its declaration translated by those before it, under a new name. -/
def Env.WF : Env C → Prop
  | [] => True
  | a :: E => Env.find E a.decl.name = none ∧ a.decl.translate E = .ok a ∧ WF E

theorem translate_ok {E : Env C} {d : PredDecl} {a : Entry C} (h : d.translate E = .ok a) :
    a.decl = d ∧ a.decl.body.form E a.decl.ctx a.decl.scope = .ok a.pred.body := by
  unfold PredDecl.translate at h
  split at h <;> try cases h
  obtain ⟨φ, hφ, h⟩ := bind_ok.1 h
  cases h
  exact ⟨rfl, hφ⟩

/-- Erasing the first one found keeps the others. -/
theorem mem_eraseP {α : Type} {p : α → Bool} {a b : α} : {l : List α} → l.find? p = some a →
    b ∈ l → b ≠ a → b ∈ l.eraseP p
  | c :: l, h, hb, hn => by
    have ih := mem_eraseP (p := p) (a := a) (b := b) (l := l)
    rw [List.find?_cons] at h
    rw [List.eraseP_cons]
    grind

/-- What `build` accepts: well-formed, over what was there, with every declaration. -/
theorem build_ok : (n : Nat) → (rest : List PredDecl) → {E E' : Env C} → build n rest E = .ok E' →
    E.WF → E'.WF ∧ (∀ a ∈ E, a ∈ E') ∧ ∀ d ∈ rest, ∃ a ∈ E', a.decl = d
  | 0, [], _, _, h, hE | _ + 1, [], _, _, h, hE => by cases h; exact ⟨hE, fun _ h => h, nofun⟩
  | 0, _ :: _, _, _, h, _ => by cases h
  | n + 1, d₀ :: ds, E, E', h, hE => by
    unfold build at h
    split at h <;> try cases h
    next d hd =>
    split at h <;> try cases h
    next hn =>
    split at h <;> try cases h
    next a ha =>
    obtain ⟨rfl, _⟩ := translate_ok ha
    obtain ⟨h₁, h₂, h₃⟩ := build_ok n _ h ⟨by simpa using hn, ha, hE⟩
    refine ⟨h₁, fun b hb => h₂ b (.tail _ hb), fun d' hd' => ?_⟩
    by_cases hdd : d' = a.decl
    · exact ⟨a, h₂ a (.head _), hdd.symm⟩
    · exact h₃ d' (mem_eraseP hd hd' hdd)

/-- `P` calls `Q` in the declarations `ds`. -/
def Calls (ds : List PredDecl) (P Q : String) : Prop := ∃ d ∈ ds, d.name = P ∧ Q ∈ d.body.calls

/-- How many entries are there up to that of `P`. -/
def Env.rank : Env C → String → Nat
  | [], _ => 0
  | a :: E, P => if a.decl.name = P then E.length + 1 else rank E P

theorem Env.rank_le : (E : Env C) → (P : String) → E.rank P ≤ E.length
  | [], _ => Nat.le_refl _
  | a :: E, P => by have := rank_le E P; unfold Env.rank; split <;> simp only [List.length_cons] <;> omega

/-- An entry is found by its name, its body is its declaration's translation
with all the predicates, and it calls earlier entries only. -/
theorem Env.WF.entry : {E : Env C} → E.WF → ∀ a ∈ E, Env.find E a.decl.name = some a ∧
    a.decl.body.form E a.decl.ctx a.decl.scope = .ok a.pred.body ∧
    ∀ Q ∈ a.decl.body.calls, Env.rank E Q < Env.rank E a.decl.name
  | b :: E, ⟨hn, ht, hE⟩, a, ha => by
    have new : ∀ {P c}, Env.find E P = some c → b.decl.name ≠ P := fun h e => by
      rw [← e, hn] at h; cases h
    have up : ∀ P c, Env.find E P = some c → Env.find (b :: E) P = some c := fun P c h =>
      (List.find?_cons_of_neg (by simpa using new h)).trans h
    have low : ∀ {P c}, Env.find E P = some c → Env.rank (b :: E) P = Env.rank E P := fun h =>
      if_neg (new h)
    cases ha with
    | head =>
      obtain ⟨h, hc⟩ := form_mono up _ (translate_ok ht).2
      refine ⟨List.find?_cons_of_pos (by simp), h, fun Q hQ => ?_⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hc Q hQ)
      rw [low hc]
      exact Nat.lt_of_le_of_lt (Env.rank_le E Q) (by simp [Env.rank])
    | tail _ ha =>
      obtain ⟨h₁, h₂, h₃⟩ := hE.entry a ha
      obtain ⟨h, hc⟩ := form_mono up _ h₂
      refine ⟨up _ _ h₁, h, fun Q hQ => ?_⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hc Q hQ)
      rw [low hc, low h₁]
      exact h₃ Q hQ

theorem translate_wf {ds : List PredDecl} {E : Env C} (h : translate C ds = .ok E) :
    E.WF ∧ ∀ d ∈ ds, ∃ a ∈ E, a.decl = d := by
  unfold translate at h
  split at h <;> try cases h
  obtain ⟨h₁, _, h₃⟩ := build_ok _ _ h (by unfold Env.WF; trivial)
  exact ⟨h₁, h₃⟩

/-- **Each accepted declaration is there, and its body is translated with all
the predicates**, whatever the order they were declared in. -/
theorem accepted_body {ds : List PredDecl} {E : Env C} (h : translate C ds = .ok E) :
    ∀ d ∈ ds, ∃ a, E.find d.name = some a ∧ a.decl = d ∧
      a.decl.body.form E a.decl.ctx a.decl.scope = .ok a.pred.body := fun d hd => by
  obtain ⟨a, ha, rfl⟩ := (translate_wf h).2 d hd
  have := (translate_wf h).1.entry a ha
  exact ⟨a, this.1, rfl, this.2.1⟩

/-- **A call of an accepted declaration means its declared body**, translated,
under the translated arguments. -/
theorem accepted_call {ds : List PredDecl} {E : Env C} (h : translate C ds = .ok E) {d : PredDecl}
    (hd : d ∈ ds) {sc : SpecCtx C} {Γ : NCtx} {es : List SpecExpr} {φ : Form C Γ.ctx}
    (hφ : (Clause.call d.name es).form E sc Γ = .ok φ) :
    ∃ (b : Form C d.scope.ctx) (θ : Binding C Γ.ctx d.scope.ctx),
      d.body.form E d.ctx d.scope = .ok b ∧ bindCall sc Γ d es = .ok θ ∧
      (∀ σ, holds σ φ.toFml ↔ holds σ (b.inst θ).toFml) ∧
      ∀ σ st n e, θ.Binds σ st n e → (holds σ φ.toFml ↔ holds (frame σ st n e) b.toFml) := by
  obtain ⟨a, ha, rfl, hb⟩ := accepted_body h d hd
  obtain ⟨a', θ, ha', hθ, _, h₁, h₂⟩ := call_ok hφ
  cases ha.symm.trans ha'
  exact ⟨a.pred.body, θ, hb, hθ, h₁, h₂⟩

/-- **Accepted declarations have no cycle**: no predicate calls itself, however
many calls lead back. -/
theorem accepted_acyclic {ds : List PredDecl} {E : Env C} (h : translate C ds = .ok E) (P : String) :
    ¬ Relation.TransGen (Calls ds) P P := by
  have one : ∀ {P Q}, Calls ds P Q → E.rank Q < E.rank P := fun ⟨d, hd, e, hQ⟩ => by
    obtain ⟨a, ha, rfl⟩ := (translate_wf h).2 d hd
    exact e ▸ ((translate_wf h).1.entry a ha).2.2 _ hQ
  have lt : ∀ {P Q}, Relation.TransGen (Calls ds) P Q → E.rank Q < E.rank P := fun h => by
    induction h with
    | single h => exact one h
    | tail _ h ih => exact Nat.lt_trans (one h) ih
  exact fun h => Nat.lt_irrefl _ (lt h)

end Solidity.PredicateSpec
