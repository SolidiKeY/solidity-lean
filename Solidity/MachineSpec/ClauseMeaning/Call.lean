import Solidity.MachineSpec.ClauseMeaning

/-!
# A function's clause, read over two states

What the clause a machine adds to a function (`Machine.callClause`) says of the
state the call starts from and the one it commits: `f` moves the machine
(`Machine.Moves`). And what the constructor's says of the deployed world.
-/

namespace Solidity.MachineSpec.Machine

open Lifetime Semantics

variable {C : Contract} {m : Machine} {s t : World C} {Γ : NCtx} {σ : State C Γ.ctx}

/-- Where the translation accepts a function `d`, no context over `d`'s parameters
and returns hides the machine's variable or enum. -/
theorem Visible.reads {d : FunDecl} (h : m.Visible d) {ctx : SpecCtx C}
    (locals : ∀ x ∈ ctx.locals, ∃ T, (x.1, T) ∈ d.params)
    (refs : ∀ x ∈ ctx.refs, ∃ T, (x.1, T) ∈ d.params)
    (rets : ∀ x ∈ ctx.rets, ∃ T, (x.1, T) ∈ d.rets) : m.Reads ctx := by
  have none_of : ∀ {α : Type} {y : String} {l : List (String × α)}, (∀ x ∈ l, x.1 ≠ y) →
      lookupBy y l = none := by
    intro α y l
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro hl
      rw [lookupBy, if_neg fun e => hl x (.head _) e.symm]
      exact ih fun x h => hl x (.tail _ h)
  have var : ∀ {x : String} {T}, (x, T) ∈ d.params → x ≠ m.var := fun h' =>
    h.1 _ (List.mem_append_left _ h')
  refine ⟨none_of fun x hx => (locals x hx).elim fun _ => var,
    none_of fun x hx => (refs x hx).elim fun _ => var, ?_,
    none_of fun x hx => (locals x hx).elim fun _ => h.2 _,
    none_of fun x hx => (refs x hx).elim fun _ => h.2 _⟩
  refine List.find?_eq_none.2 fun x hx => ?_
  obtain ⟨T, hT⟩ := rets x hx
  exact fun e => h.1 _ (List.mem_append_right _ hT) (beq_iff_eq.1 e)

private theorem term_old (acc : m.Accepted C) {ctx : SpecCtx C} (hr : m.Reads ctx)
    (he : ctx.ensures = true) (k : Bool) :
    (SpecExpr.old m.here).term C ctx k =
      .ok (.prim .uint, .find (.pv oldVar) (.root m.var)) := by
  have h : m.Reads ctx.old := ⟨hr.1, hr.2, hr.3, hr.4, hr.5⟩
  rw [SpecExpr.term, he]
  exact term_here acc h k

private def Reading.old (h : C.rootType m.var = some (.prim .uint)) (σ : State C Γ.ctx)
    {i : Idx Γ.ctx .old} (hi : Γ.findAny oldVar = .ok ⟨.old, i⟩) :
    Reading m (.find (.pv oldVar) (.root m.var)) σ (TEnv.get i σ.env : Storage C) where
  root := h
  tm := .app2 .find (.pvS i) (.app0 (.root m.var h))
  syn := rfl
  resolve := by
    simp only [NTerm.find, NSTerm.pv, NTm.pvS, NTm.syn, root_resolve h, hi]
    rfl
  denote := rfl

/-- `VAR == \old(VAR)`, once compiled: the variable is what it was. -/
private theorem holds_same (acc : m.Accepted C) {ctx : SpecCtx C} (hr : m.Reads ctx)
    (hs : ctx.storage = .storage) (he : ctx.ensures = true) {i : Idx Γ.ctx .old}
    (hi : Γ.findAny oldVar = .ok ⟨.old, i⟩) {φ : NRead C} {ψ : Fml C Γ.ctx}
    (hφ : (SpecExpr.binop .eqB m.here (.old m.here)).fml C ctx = .ok φ)
    (hψ : φ Γ = .ok ψ) (h : holds σ ψ) (S : Name) :
    m.Holds (TEnv.get i σ.env : Storage C) S ↔ m.Holds σ.storage S := by
  have r := Reading.now acc.enumVar.1 σ
  have r' := Reading.old acc.enumVar.1 σ hi
  simp only [SpecExpr.fml, SpecExpr.termPair, term_here acc hr, term_old acc hr he, hs] at hφ
  cases hφ
  obtain ⟨z, hz, rfl⟩ := r.eq (fun _ => ⟨_, r'.resolve⟩) hψ
  cases hz.symm.trans r'.check
  have e := (r.denote.symm.trans h).trans r'.denote
  simp only [Holds, Option.some.inj e]

/-- What `e` says of `σ` wherever it compiles. -/
private def Says (ctx : SpecCtx C) (σ : State C Γ.ctx) (e : SpecExpr) (Q : Prop) : Prop :=
  ∀ φ ψ, e.fml C ctx = .ok φ → φ Γ = .ok ψ → holds σ ψ → Q

private theorem Says.or {ctx : SpecCtx C} {a b : SpecExpr} {Q : Prop} (ha : Says ctx σ a Q)
    (hb : Says ctx σ b Q) : Says ctx σ (.binop .or a b) Q := by
  intro φ ψ hφ hψ h
  simp only [SpecExpr.fml, bind_eq_ok] at hφ
  obtain ⟨φ₁, h₁, φ₂, h₂, e⟩ := hφ
  cases e
  simp only [NRead.not, NRead.and, bind_eq_ok] at hψ
  obtain ⟨_, ⟨_, ⟨ψ₁, g₁, e₁⟩, _, ⟨ψ₂, g₂, e₂⟩, e⟩, e'⟩ := hψ
  cases e₁; cases e₂; cases e; cases e'
  exact Classical.byContradiction fun hQ =>
    h ⟨fun h => hQ (ha _ _ h₁ g₁ h), fun h => hQ (hb _ _ h₂ g₂ h)⟩

private theorem Says.and {ctx : SpecCtx C} {a b : SpecExpr} {P Q : Prop} (ha : Says ctx σ a P)
    (hb : Says ctx σ b Q) : Says ctx σ (.binop .and a b) (P ∧ Q) := by
  intro φ ψ hφ hψ h
  simp only [SpecExpr.fml, bind_eq_ok] at hφ
  obtain ⟨φ₁, h₁, φ₂, h₂, e⟩ := hφ
  cases e
  simp only [NRead.and, bind_eq_ok] at hψ
  obtain ⟨ψ₁, g₁, ψ₂, g₂, e⟩ := hψ
  cases e
  exact ⟨ha _ _ h₁ g₁ h.1, hb _ _ h₂ g₂ h.2⟩

private theorem Says.lines {ctx : SpecCtx C} {Q : Prop} : (ls : List Line) → {e : SpecExpr} →
    Says ctx σ e Q → (∀ l ∈ ls, Says ctx σ (m.lineClause l) Q) →
    Says ctx σ (ls.foldl (fun e l => .binop .or e (m.lineClause l)) e) Q
  | [], _, he, _ => he
  | l :: ls, _, he, hl =>
    Says.lines ls (he.or (hl l (.head _))) fun l' h => hl l' (.tail _ h)

/-- The states a line of the machine names are the enum's. -/
private theorem line_known (acc : m.Accepted C) {f : Name} {l : Line} (hl : l ∈ m.linesOf f) :
    (∀ S ∈ l.sources, S ∈ m.states C) ∧ l.target ∈ m.states C := by
  obtain ⟨⟨g, l⟩, h, rfl⟩ := List.mem_map.1 hl
  have k : ∀ S ∈ l.sources ++ [l.target], S ∈ m.states C := fun S hS =>
    acc.known (s!"a transition of {g}", S) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨(g, l), (List.mem_filter.1 h).1, List.mem_map.2 ⟨S, hS, rfl⟩⟩))
  exact ⟨fun S h => k S (List.mem_append_left _ h), k _ (List.mem_append_right _ (.head _))⟩

/-- **A function's clause, read over two states.** The clause compiled for `f`
holds in the final state `σ`, whose `old` is the storage a call in the world
`s` enters with (`World.enter_storage`): then `f` moves `s` to the world the
call commits, along one of its lines. Without a line the clause says only that
the variable is what it was, so `stay` supplies the state `Moves` names: `s` is
in a declared state, by the constructor's clause (`at_of_initialClause`) and
then by each transition (`Moves.stays`); waiting and a call that reverts keep it
(`at_atTime`). -/
theorem moves_of_callClause (acc : m.Accepted C) {f : Name} {ctx : SpecCtx C} (hr : m.Reads ctx)
    (hs : ctx.storage = .storage) (he : ctx.ensures = true) {i : Idx Γ.ctx .old}
    (hi : Γ.findAny oldVar = .ok ⟨.old, i⟩)
    (hold : (TEnv.get i σ.env : Storage C) = Storage.resetTransient s.storage)
    (stay : m.linesOf f = [] → ∃ S, m.At s S) {φ : NRead C} {ψ : Fml C Γ.ctx}
    (hφ : (m.callClause f).fml C ctx = .ok φ) (hψ : φ Γ = .ok ψ) (h : holds σ ψ) :
    m.Moves f s (World.ofState σ) := by
  have old : ∀ {S}, m.Holds (TEnv.get i σ.env : Storage C) S → S ∈ m.states C → m.At s S :=
    fun h hS => (at_iff acc).2 ⟨hS, by rw [hold] at h; exact h⟩
  cases hl : m.linesOf f with
  | nil =>
    obtain ⟨S, hS⟩ := stay hl
    simp only [callClause, hl] at hφ
    refine .inr ⟨hl, S, hS, (at_ofState acc).2 ⟨((at_iff acc).1 hS).1, ?_⟩⟩
    exact (holds_same acc hr hs he hi hφ hψ h S).1 (by rw [hold]; exact ((at_iff acc).1 hS).2)
  | cons l ls =>
    have line : ∀ l ∈ m.linesOf f, Says ctx σ (m.lineClause l) (m.Moves f s (World.ofState σ)) := by
      intro l hl φ ψ hφ hψ h
      have ⟨src, tgt⟩ := line_known acc hl
      have key := Reading.old acc.enumVar.1 σ hi
      obtain ⟨⟨S, hS, h₁⟩, h₂⟩ := Says.and (ctx := ctx)
        (fun _ _ hφ hψ h => (holds_member acc hr (term_old acc hr he false) key src hφ hψ).1 h)
        (fun _ _ hφ hψ h => (holds_state acc hr tgt hs hφ hψ).1 h) φ ψ hφ hψ h
      exact .inl ⟨l, hl, S, hS, old h₁ (src S hS), (at_ofState acc).2 ⟨tgt, h₂⟩⟩
    rw [hl] at line
    simp only [callClause, hl] at hφ
    exact Says.lines ls (line l (.head _)) (fun l' h => line l' (.tail _ h)) φ ψ hφ hψ h

/-- **The constructor's clause**: the deployed world is in an initial state. -/
theorem at_of_initialClause (acc : m.Accepted C) {ctx : SpecCtx C} (hr : m.Reads ctx)
    (hs : ctx.storage = .storage) {φ : NRead C} {ψ : Fml C Γ.ctx}
    (hφ : m.initialClause.fml C ctx = .ok φ) (hψ : φ Γ = .ok ψ) (h : holds σ ψ) :
    ∃ S ∈ m.initial, m.At (World.ofState σ) S := by
  have known : ∀ S ∈ m.initial, S ∈ m.states C := fun S hS => acc.known ("the constructor", S)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨S, hS, rfl⟩)))
  obtain ⟨S, hS, h⟩ := (holds_member acc hr (hs ▸ term_here acc hr false)
    (Reading.now acc.enumVar.1 σ) known hφ hψ).1 h
  exact ⟨S, hS, (at_ofState acc).2 ⟨known S hS, h⟩⟩

/-- Waiting keeps the state. -/
theorem at_atTime (acc : m.Accepted C) {S : Name} (now : PrimTy.uint.Denote) :
    m.At (s.atTime now) S ↔ m.At s S := by
  rw [at_iff acc, at_iff acc]
  exact Iff.rfl

/-- A transition ends in a state, whether `f` has a line or not. -/
theorem Moves.stays {f : Name} (h : m.Moves f s t) : ∃ S, m.At t S :=
  h.elim (fun ⟨l, _, _, _, _, h⟩ => ⟨l.target, h⟩) fun ⟨_, S, _, h⟩ => ⟨S, h⟩

/-- info: 'Solidity.MachineSpec.Machine.moves_of_callClause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms moves_of_callClause

/-- info: 'Solidity.MachineSpec.Machine.at_of_initialClause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_of_initialClause

end Solidity.MachineSpec.Machine
