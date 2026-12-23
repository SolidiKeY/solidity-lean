import Solidity.MachineSpec.ObligationRun.Blind

/-!
# What a clause names

`Fit K F L e`: the clause `e` names no state variable outside `K` but the locals
`L`, and no transaction field unless `F` holds. Its parts fit too. `Plain` are the
contexts an invariant and its parts are compiled in: no `\old`, `\result` or reference parameter.
-/

namespace Solidity.MachineSpec

open Semantics

variable {C : Contract} {K : Name → Prop} {F : Prop} {L : List (String × PrimTy)}
  {Γ Δ : NCtx} {σ : State C Γ.ctx} {τ : State C Δ.ctx}

/-- The clauses `stateFml` compiles, and their parts: no `\old`, no `\result`, no parameter. -/
structure Plain (ctx : SpecCtx C) : Prop where
  storage : ctx.storage = .storage
  ensures : ctx.ensures = false
  refs : ctx.refs = []
  ledger : ctx.ledger = none

theorem memPath_none {ctx : SpecCtx C} (hc : Plain ctx) : ∀ (e : SpecExpr) {r},
    e.memPath C ctx = .ok r → r = none
  | .name x, r, h => by
    simp only [SpecExpr.memPath, hc.refs, lookupBy] at h
    split at h
    · cases h
    · cases h; rfl
  | .field e f, r, h => by
    simp only [SpecExpr.memPath] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    cases memPath_none hc e hp
    cases h; rfl
  | .index e k, r, h => by
    simp only [SpecExpr.memPath] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    cases memPath_none hc e hp
    cases h; rfl
  | .num _, _, h | .uintLit _, _, h | .bool _, _, h | .result, _, h | .old _, _, h | .net _, _, h
  | .unop .., _, h | .binop .., _, h | .imp .., _, h | .iff .., _, h | .all .., _, h | .ex .., _, h
  | .member .., _, h | .memberFilter .., _, h => by
    simp only [SpecExpr.memPath] at h; cases h; rfl

/-- A transaction field, as in `Persistent`. -/
def envNode : SpecExpr → Option Bool
  | .field (.name b) k => if (EnvKey.ofParts b k).isSome then some true else none
  | _ => none

/-- `e` names no state variable outside `K`, and no transaction field unless `F` holds. -/
structure Fit (K : Name → Prop) (F : Prop) (L : List (String × PrimTy)) (e : SpecExpr) : Prop where
  names : ∀ x ∈ e.names, lookupBy x L = none → K x
  env : F ∨ e.any envNode = false

theorem Fit.sub {e k : SpecExpr} (h : Fit K F L e) (names : ∀ x ∈ k.names, x ∈ e.names)
    (env : e.any envNode = false → k.any envNode = false) : Fit K F L k :=
  ⟨fun x hx => h.names x (names x hx), h.env.imp id env⟩

theorem foldl_or {α : Type} {f : α → Bool} : ∀ {xs : List α} {b : Bool},
    xs.foldl (fun acc x => acc || f x) b = false → b = false ∧ ∀ x ∈ xs, f x = false
  | [], _, h => ⟨h, nofun⟩
  | x :: xs, b, h => by
    obtain ⟨h, k⟩ := foldl_or (xs := xs) h
    rw [Bool.or_eq_false_iff] at h
    exact ⟨h.1, List.forall_mem_cons.2 ⟨h.2, k⟩⟩

/-- A direct part of a clause fits where the clause does. -/
scoped macro "fit_part" h:term : tactic => `(tactic| exact Fit.sub $h
  (fun x hx => by
    rw [SpecExpr.names]
    first | exact hx | exact List.mem_append_left _ hx | exact List.mem_append_right _ hx)
  (fun h => by
    simp only [SpecExpr.any, SpecExpr.foldMap, envNode, Bool.or_eq_false_iff] at h ⊢
    first | exact h | exact h.1 | exact h.2))

theorem Fit.field {e : SpecExpr} {f : String} (h : Fit K F L (.field e f)) : Fit K F L e := by
  cases e with
  | name x =>
    exact h.sub (fun _ hy => by simp only [SpecExpr.names] at hy ⊢; exact hy)
      fun _ => by simp only [SpecExpr.any, SpecExpr.foldMap, envNode, Option.getD_none]
  | _ => fit_part h

/-- What `e` compiles to in `ctx` reads no more than `Sees` keeps. -/
def TermBlind (K : Name → Prop) (F : Prop) (ctx : SpecCtx C) (e : SpecExpr) : Prop :=
  Fit K F ctx.locals e → ∀ {k v t}, e.term C ctx k = .ok (v, t) → Blind K F ctx.locals t

theorem Fit.index {a b : SpecExpr} (h : Fit K F L (.index a b)) : Fit K F L a ∧ Fit K F L b :=
  ⟨by fit_part h, by fit_part h⟩

theorem Fit.binop {op : BinOp} {a b : SpecExpr} (h : Fit K F L (.binop op a b)) :
    Fit K F L a ∧ Fit K F L b := ⟨by fit_part h, by fit_part h⟩

theorem Fit.under {e k : SpecExpr} {x : String} {p : PrimTy} (h : Fit K F L e)
    (names : ∀ y ∈ k.names, y ≠ x → y ∈ e.names) (env : e.any envNode = false → k.any envNode = false) :
    Fit K F ((x, p) :: L) k := by
  refine ⟨fun y hy hl => ?_, h.env.imp id env⟩
  simp only [lookupBy] at hl
  split at hl
  · cases hl
  · exact h.names y (names y hy ‹_›) hl

theorem Fit.member {p : PrimTy} {key : SpecExpr} {items : List SpecExpr}
    (h : Fit K F L (.member p key items)) : Fit K F L key ∧ ∀ i ∈ items, Fit K F L i := by
  have any : (SpecExpr.member p key items).any envNode = false →
      key.any envNode = false ∧ ∀ i ∈ items, i.any envNode = false := fun h => by
    simp only [SpecExpr.any, SpecExpr.foldMap, envNode] at h
    exact foldl_or h
  exact ⟨h.sub (fun _ hx => by rw [SpecExpr.names]; exact List.mem_append_left _ hx) fun h => (any h).1,
    fun i hi => h.sub (fun _ hx => by
      rw [SpecExpr.names]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, hx⟩))
      fun h => (any h).2 i hi⟩

theorem Fit.memberFilter {p : PrimTy} {key : SpecExpr} {x : String} {items : List SpecExpr}
    {guard : SpecExpr} (h : Fit K F L (.memberFilter p key x items guard)) :
    Fit K F L key ∧ Fit K F ((x, p) :: L) guard := by
  have any : (SpecExpr.memberFilter p key x items guard).any envNode = false →
      key.any envNode = false ∧ guard.any envNode = false := fun h => by
    simp only [SpecExpr.any, SpecExpr.foldMap, envNode, Bool.or_eq_false_iff] at h
    exact ⟨(foldl_or h.1).1, h.2⟩
  refine ⟨h.sub (fun _ hx => ?_) fun h => (any h).1, h.under (fun y hy hn => ?_) fun h => (any h).2⟩
  · rw [SpecExpr.names]; exact List.mem_append_left _ (List.mem_append_left _ hx)
  · rw [SpecExpr.names]
    exact List.mem_append_right _ (List.mem_filter.2 ⟨hy, bne_iff_ne.2 hn⟩)

end Solidity.MachineSpec
