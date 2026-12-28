import Solidity.MachineSpec.ClauseMeaning.Paths

/-!
# A persistent clause is compiled to terms that read the same

By recursion on the clause: a path from a persistent variable, a read below
one, and every value it names is `Good` (`term_good`).
-/

namespace Solidity.MachineSpec.Clause

open Lifetime Semantics

variable {C : Contract} {F : Prop} {N : List String}

/-! ## A clause that reads nothing transient is compiled to such terms -/

/-- `net(a)` or `this.balance` occurs: what a payment changes. -/
def readsFunds (e : SpecExpr) : Bool :=
  e.any fun | .net _ => some true | .field (.name "this") "balance" => some true | _ => none

/-- `e` names no transient variable but a local of `N`, no transaction field,
and reads the funds only where `F` holds. -/
def Quiet (F : Prop) (C : Contract) (N : List String) (e : SpecExpr) : Prop :=
  (∀ x ∈ e.names, x ∈ N ∨ x ∉ C.transientRoots) ∧
    e.any (fun | .field (.name b) k => if (EnvKey.ofParts b k).isSome then some true else none
               | _ => none) = false ∧ (F ∨ readsFunds e = false)

theorem Quiet.field {a : SpecExpr} {f : String} (h : Quiet F C N (.field a f)) :
    Quiet F C N a ∧ (∀ b, a = .name b → EnvKey.ofParts b f = none) ∧
      (a = .name "this" → f = "balance" → F) := by
  obtain ⟨hn, he, hf⟩ := h
  simp only [SpecExpr.names] at hn
  simp only [SpecExpr.any, SpecExpr.foldMap] at he
  have hf' : F ∨ readsFunds a = false ∧ ¬(a = .name "this" ∧ f = "balance") := by
    refine hf.imp_right fun hf => ?_
    simp only [readsFunds, SpecExpr.any, SpecExpr.foldMap] at hf
    split at hf
    · split at ‹_ = some _› <;> cases ‹_ = some _› <;> cases hf
    · refine ⟨hf, ?_⟩
      rintro ⟨rfl, rfl⟩
      cases ‹_ = none›
  split at he
  · rename_i r hr
    split at hr
    · split at hr <;> cases hr; cases he
    · cases hr
  · rename_i hr
    refine ⟨⟨hn, he, hf'.imp_right (·.1)⟩, ?_, fun h h' => hf'.resolve_right fun k => k.2 ⟨h, h'⟩⟩
    rintro b rfl
    simp only at hr
    split at hr
    · cases hr
    · exact Option.not_isSome_iff_eq_none.1 ‹_›

theorem Quiet.index {a b : SpecExpr} (h : Quiet F C N (.index a b)) :
    Quiet F C N a ∧ Quiet F C N b := by
  obtain ⟨hn, he, hf⟩ := h
  simp only [SpecExpr.names, List.mem_append] at hn
  simp only [readsFunds, SpecExpr.any, SpecExpr.foldMap, Bool.or_eq_false_iff] at he hf
  exact ⟨⟨fun x hx => hn x (.inl hx), he.1, hf.imp_right (·.1)⟩,
    ⟨fun x hx => hn x (.inr hx), he.2, hf.imp_right (·.2)⟩⟩

theorem Quiet.binop {op : BinOp} {a b : SpecExpr} (h : Quiet F C N (.binop op a b)) :
    Quiet F C N a ∧ Quiet F C N b :=
  Quiet.index (by simpa only [Quiet, readsFunds, SpecExpr.names, SpecExpr.any, SpecExpr.foldMap] using h)

theorem Quiet.net {a : SpecExpr} (h : Quiet F C N (.net a)) : F ∧ Quiet F C N a := by
  obtain ⟨hn, he, hf⟩ := h
  simp only [SpecExpr.names] at hn
  simp only [readsFunds, SpecExpr.any, SpecExpr.foldMap] at he hf
  have hF : F := hf.resolve_right (by decide)
  exact ⟨hF, hn, he, .inl hF⟩

theorem Quiet.unop {op : UnOp} {a : SpecExpr} (h : Quiet F C N (.unop op a)) :
    Quiet F C N a := by
  simpa only [Quiet, readsFunds, SpecExpr.names, SpecExpr.any, SpecExpr.foldMap] using h

private theorem unless_ok {β : Type} {c : Prop} [Decidable c] {e : String}
    {k : PUnit → Except String β} {b : β}
    (h : (if c then pure PUnit.unit >>= k else throw e >>= k) = .ok b) : k ⟨⟩ = .ok b := by
  split at h
  · exact h
  · cases h

/-- The contexts of an invariant and of what stands below its quantifiers. -/
structure Base (ctx : SpecCtx C) (N : List String) : Prop where
  storage : ctx.storage = .storage
  ensures : ctx.ensures = false
  refs : ctx.refs = []
  ledger : ctx.ledger = none
  names : ctx.locals.map (·.1) = N

private theorem isSome_lookupBy {α : Type} {x : String} : {l : List (String × α)} →
    ((lookupBy x l).isSome ↔ x ∈ l.map (·.1))
  | [] => by simp only [lookupBy, Option.isSome_none, Bool.false_eq_true, List.map_nil, List.not_mem_nil]
  | (y, v) :: l => by
    unfold lookupBy
    split
    · subst_vars; simp only [Option.isSome_some, List.map_cons, List.mem_cons, true_or]
    · rw [isSome_lookupBy]
      simp only [List.map_cons, List.mem_cons, ‹¬x = y›, false_or]

section Compile

variable {ctx : SpecCtx C} (hb : Base ctx N)
include hb

theorem memPath_none : (e : SpecExpr) → {r : _} → e.memPath C ctx = .ok r → r = none
  | .name x, r, h => by
    simp only [SpecExpr.memPath, hb.refs, lookupBy] at h
    split at h <;> cases h
    rfl
  | .field e f, r, h => by
    simp only [SpecExpr.memPath, bind_eq_ok] at h
    obtain ⟨q, hq, h⟩ := h
    cases memPath_none e hq
    cases h; rfl
  | .index e k, r, h => by
    simp only [SpecExpr.memPath, bind_eq_ok] at h
    obtain ⟨q, hq, h⟩ := h
    cases memPath_none e hq
    cases h; rfl
  | .num _, _, h | .uintLit _, _, h | .bool _, _, h | .result, _, h | .old _, _, h | .net _, _, h
  | .unop _ _, _, h | .binop _ _ _, _, h | .imp _ _, _, h | .iff _ _, _, h | .all _ _ _, _, h
  | .ex _ _ _, _, h | .member _ _ _, _, h | .memberFilter _ _ _ _ _, _, h => by
    simp only [SpecExpr.memPath] at h
    cases h; rfl

theorem path_good (e : SpecExpr)
    (ih : ∀ e', sizeOf e' < sizeOf e → Quiet F C N e' → ∀ {v t k}, e'.term C ctx k = .ok (v, t) → Good F N t)
    (hq : Quiet F C N e) {T p} (h : e.path C ctx = .ok (T, p)) : Good F N p := by
  match e with
  | .name x =>
    simp only [SpecExpr.path, hb.refs, lookupBy] at h
    split at h
    · cases h
    · rename_i hx
      simp only [pure_bind] at h
      split at h
      · cases h
        rw [isSome_lookupBy, hb.names] at hx
        exact good_root ((hq.1 x (by simp only [SpecExpr.names, List.mem_singleton])).resolve_left hx)
      · cases h
  | .field e f =>
    simp only [SpecExpr.path, bind_eq_ok] at h
    obtain ⟨⟨T', q⟩, hp, h⟩ := h
    have g := path_good e (fun e' he => ih e' (by simp only [SpecExpr.field.sizeOf_spec]; omega))
      hq.field.1 hp
    split at h
    · split at h
      · cases h; exact good_field g
      · cases h
    · cases h
  | .index e k =>
    simp only [SpecExpr.path, bind_eq_ok] at h
    obtain ⟨⟨T', q⟩, hp, h⟩ := h
    have g := path_good e (fun e' he => ih e' (by simp only [SpecExpr.index.sizeOf_spec]; omega))
      hq.index.1 hp
    have gk : ∀ {v t}, k.term C ctx = .ok (v, t) → Good F N t := fun h =>
      ih k (by simp only [SpecExpr.index.sizeOf_spec]; omega) hq.index.2 h
    split at h
    · simp only [bind_eq_ok] at h
      obtain ⟨⟨v, t⟩, ht, h⟩ := h
      split at h
      · cases h; exact good_at g (gk ht)
      · cases h
    · simp only [bind_eq_ok] at h
      obtain ⟨⟨v, t⟩, ht, h⟩ := h
      cases h; exact good_at g (gk ht)
    · simp only [bind_eq_ok] at h
      obtain ⟨⟨v, t⟩, ht, h⟩ := h
      cases h; exact good_at g (gk ht)
    · cases h
  | .num _ | .uintLit _ | .bool _ | .result | .old _ | .net _ | .unop _ _ | .binop _ _ _
  | .imp _ _ | .iff _ _ | .all _ _ _ | .ex _ _ _ | .member _ _ _ | .memberFilter _ _ _ _ _ =>
    simp only [SpecExpr.path] at h
    cases h

theorem read_good (e : SpecExpr)
    (ih : ∀ e', sizeOf e' < sizeOf e → Quiet F C N e' → ∀ {v t k}, e'.term C ctx k = .ok (v, t) → Good F N t)
    (hq : Quiet F C N e) {q t} (h : e.read C ctx = .ok (q, t)) : Good F N t := by
  unfold SpecExpr.read at h
  split at h
  · rename_i e
    simp only [bind_eq_ok] at h
    obtain ⟨r, hr, h⟩ := h
    cases memPath_none hb e hr
    simp only [bind_eq_ok] at h
    obtain ⟨_, _, ⟨T, p⟩, hp, h⟩ := h
    have g := path_good hb e
      (fun e' he => ih e' (by simp only [SpecExpr.field.sizeOf_spec]; omega)) hq.field.1 hp
    split at h
    · cases h; rw [hb.storage]; exact good_len g
    · cases h; exact good_num _
    · cases h
  · simp only [bind_eq_ok] at h
    obtain ⟨r, hr, h⟩ := h
    cases memPath_none hb _ hr
    simp only [bind_eq_ok] at h
    obtain ⟨_, _, ⟨T, p⟩, hp, h⟩ := h
    have g := path_good hb _ ih hq hp
    split at h
    · cases h; rw [hb.storage]; exact good_find g
    · cases h

theorem term_good (e : SpecExpr) (hq : Quiet F C N e) {v t k} (h : e.term C ctx k = .ok (v, t)) :
    Good F N t := by
  have ih : ∀ e', sizeOf e' < sizeOf e → Quiet F C N e' → ∀ {v t k}, e'.term C ctx k = .ok (v, t) →
    Good F N t := fun e' _ hq _ _ _ h => term_good e' hq h
  match e with
  | .num n => simp only [SpecExpr.term] at h; cases h; exact good_num _
  | .uintLit n =>
    simp only [SpecExpr.term, bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    cases h; exact good_app0 fun _ _ _ _ => rfl
  | .bool b => simp only [SpecExpr.term] at h; cases h; exact good_app0 fun _ _ _ _ => rfl
  | .result => simp only [SpecExpr.term, hb.ensures] at h; cases h
  | .old e => simp only [SpecExpr.term, hb.ensures] at h; cases h
  | .net e =>
    simp only [SpecExpr.term, hb.ledger, bind_eq_ok] at h
    obtain ⟨⟨p, t'⟩, ht, h⟩ := h
    have g := ih e (by simp only [SpecExpr.net.sizeOf_spec]; omega) hq.net.2 ht
    split at h
    · cases h
      exact good_app1 g hq.net.1 fun _ _ hn _ _ h => by
        cases h
        simp only [SameDen, Op1.denote, hn]
    · cases h
  | .name x =>
    simp only [SpecExpr.term, hb.ensures] at h
    split at h
    · cases h
      exact good_pv (hb.names ▸ isSome_lookupBy.1 (Option.isSome_iff_exists.2 ⟨_, ‹_›⟩))
    · split at h
      · cases h; exact good_app0 fun _ _ _ h => congrArg some h
      · simp only [bind_eq_ok] at h
        obtain ⟨⟨q, t'⟩, ht, h⟩ := h
        cases h; exact read_good hb _ ih hq ht
  | .field a f =>
    have hr : ∀ {q t'}, (SpecExpr.field a f).read C ctx = .ok (q, t') → Good F N t' := read_good hb _ ih hq
    cases a with
    | name b =>
      simp only [SpecExpr.term] at h
      split at h
      · simp only [hq.field.2.1 _ rfl] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          cases h
          exact good_app0 fun _ _ h _ =>
            congrArg some (h (hq.field.2.2 (congrArg _ hc.1) hc.2))
        · split at h
          · split at h
            · exact (Prod.mk.inj (Except.ok.inj h)).2 ▸ good_num _
            · cases h
          · cases h
      · simp only [bind_eq_ok] at h
        obtain ⟨_, _, ⟨q, t'⟩, ht, h⟩ := h
        cases h; exact hr ht
    | _ =>
      simp only [SpecExpr.term, bind_eq_ok] at h
      obtain ⟨⟨q, t'⟩, ht, h⟩ := h
      cases h; exact hr ht
  | .index a b =>
    simp only [SpecExpr.term, bind_eq_ok] at h
    obtain ⟨⟨q, t'⟩, ht, h⟩ := h
    cases h; exact read_good hb _ ih hq ht
  | .unop op a =>
    by_cases hn : op = .neg ∧ ∃ n, a = .num n
    · obtain ⟨rfl, n, rfl⟩ := hn
      simp only [SpecExpr.term] at h
      split at h
      · cases h; exact good_app0 fun _ _ _ _ => rfl
      · exact (Prod.mk.inj (Except.ok.inj h)).2 ▸ good_num _
    · rw [SpecExpr.term.eq_def] at h
      split at h
      all_goals first | (rename_i e; cases e; done) | skip
      · rename_i e; cases e; exact absurd ⟨rfl, _, rfl⟩ hn
      rename_i e
      cases e
      simp only [bind_eq_ok] at h
      obtain ⟨⟨p, t'⟩, ht, h⟩ := h
      have g := ih a (by simp only [SpecExpr.unop.sizeOf_spec]; omega) hq.unop ht
      split at h
      · cases h; exact good_sub (good_num 0) g
      · simp only [pure_bind] at h
        split at h
        · exact (Prod.mk.inj (Except.ok.inj (unless_ok h))).2 ▸ good_unop g
        · cases h
  | .binop op a b =>
    simp only [SpecExpr.term, SpecExpr.termPair, bind_eq_ok] at h
    obtain ⟨⟨⟨pa, ta⟩, ⟨pb, tb⟩⟩, ⟨x, ha, y, hb', e⟩, h⟩ := h
    cases e
    have ga := ih a (by simp only [SpecExpr.binop.sizeOf_spec]; omega) hq.binop.1 ha
    have gb := ih b (by simp only [SpecExpr.binop.sizeOf_spec]; omega) hq.binop.2 hb'
    suffices e : t = NTerm.binop op ta tb from e ▸ good_binop ga gb
    have ok : ∀ {w : NTm.VSort} {u : NTerm C}, (pure (w, u) : Except String _) = .ok (v, t) →
      t = u := fun h => (Prod.mk.inj (Except.ok.inj h)).2.symm
    clear ih ga gb ha hb' hq
    split at h
    · replace h := unless_ok h
      split at h
      · exact ok h
      · rw [pure_bind] at h
        split at h
        · exact ok h
        · cases h
    · split at h
      · exact ok (unless_ok (unless_ok h))
      · cases h
  | .imp _ _ | .iff _ _ | .all _ _ _ | .ex _ _ _ | .member _ _ _ | .memberFilter _ _ _ _ _ =>
    simp only [SpecExpr.term] at h
    cases h
termination_by sizeOf e

end Compile

end Solidity.MachineSpec.Clause
