import Solidity.TokenSpec.Conservation
import Solidity.Calculus.Sum.Update
import Solidity.TokenSpec.Clauses

/-! # What the compiled terms of the token clauses read -/
namespace Solidity.TokenSpec
open MappingSum
variable {D : Contract} {Γ : NCtx} {σ : State D Γ.ctx} {a b t : NTerm D} {u w : Word}
  {φ : Fml D Γ.ctx}
/-- `t` reads the `uint` `k`, its sort synthesized or checked. -/
def Reads (t : NTerm D) (Γ : NCtx) (σ : State D Γ.ctx) (k : Word) : Prop :=
  ∃ x : Tm D Γ.ctx (.val .uint), x.eval σ = some k ∧ t.resolve Γ = .ok ⟨_, x⟩ ∧
    t.check (.val .uint) Γ = .ok x
theorem Reads.resolveV (h : Reads t Γ σ u) :
    ∃ x : Tm D Γ.ctx (.val .uint), x.eval σ = some u ∧ t.resolveV Γ = .ok ⟨.prim .uint, x⟩ := by
  obtain ⟨x, e, r, _⟩ := h
  exact ⟨x, e, by unfold NTm.resolveV; rw [r]; rfl⟩
theorem ok_bind {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩
/-- An equation of two such terms compares the values. -/
theorem Reads.eq (ha : Reads a Γ σ u) (hb : Reads b Γ σ w) (h : NRead.eq a b Γ = .ok φ) :
    holds σ φ ↔ u = w := by
  obtain ⟨x, ex, rx⟩ := ha.resolveV
  obtain ⟨y, ey, ry⟩ := hb.resolveV
  obtain ⟨x', ex', _, cx⟩ := ha
  obtain ⟨y', ey', sy, cy⟩ := hb
  obtain ⟨p, hp, h⟩ := ok_bind h
  unfold NTm.resolvePairV at hp
  rw [rx, ry] at hp
  split at hp
  · obtain ⟨_, e, hp⟩ := ok_bind hp; cases e
    obtain ⟨_, e, hp⟩ := ok_bind hp; cases cx.symm.trans e
    cases hp; cases h; exact holds_eq_of_eval ex' ey
  · obtain ⟨_, e, hp⟩ := ok_bind hp; cases e
    dsimp only at hp
    split at hp
    · obtain ⟨_, e, hp⟩ := ok_bind hp; cases cy.symm.trans e
      cases hp; cases h; exact holds_eq_of_eval ex ey'
    · rename_i n; unfold NTm.check at cy
      rw [Option.not_isSome_iff_eq_none.mp n] at cy
      rw [sy] at hp cy
      obtain ⟨_, e, hp⟩ := ok_bind hp; cases e
      obtain ⟨_, e, hp⟩ := ok_bind hp; cases e
      cases hp; cases h; exact holds_eq_of_eval ex ey'
/-- Only a `uint` is used at `uint`. -/
theorem widen_uint {text : String} {Δ : Ctx} {s : Srt} {x : Tm D Δ s} {y : Tm D Δ (.val .uint)}
    (h : NTm.widen text s (.val .uint) x = .ok y) : ∃ e : s = .val .uint, y = e ▸ x := by
  cases s with
  | val p => cases p with
    | uint => cases h; exact ⟨rfl, rfl⟩
    | _ => cases h
  | sv T => rcases T with _ | (_ | _ | _ | _) <;> cases h
  | _ => cases h
/-- A `uint` or a KeY `int`, as an integer. -/
noncomputable def intOf {Δ : Ctx} (σ : State D Δ) : (r : (s : Srt) × Tm D Δ s) → Option Int
  | ⟨.val .uint, x⟩ => (x.denote σ).map (·.1)
  | ⟨.kint, x⟩ => x.denote σ
  | _ => none
/-- The amount a clause's operand reads: a numeral as a `uint`, else at its own sort. -/
noncomputable def amountOf (t : NTerm D) (Γ : NCtx) (σ : State D Γ.ctx) : Option Int :=
  match if t.checkAt?.isSome then (t.check (.val .uint) Γ).map (⟨_, ·⟩) else t.resolve Γ with
  | .ok r => intOf σ r
  | .error _ => none
theorem amountOf_check {x : Tm D Γ.ctx (.val .uint)} (c : t.checkAt?.isSome = true)
    (h : t.check (.val .uint) Γ = .ok x) : amountOf t Γ σ = intOf σ ⟨_, x⟩ := by
  unfold amountOf; rw [if_pos c, h]; rfl
theorem amountOf_resolve {r} (c : ¬ t.checkAt?.isSome = true) (h : t.resolve Γ = .ok r) :
    amountOf t Γ σ = intOf σ r := by
  unfold amountOf; rw [if_neg c, h]
/-- A pair of a `uint` read and an amount, at `uint` or both widened. -/
inductive Pair (σ : State D Γ.ctx) (t : NTerm D) (u : Word) :
    (v : NTm.VSort) → Tm D Γ.ctx v.srt → Tm D Γ.ctx v.srt → Prop
  | uint {x y : Tm D Γ.ctx (.val .uint)} : x.eval σ = some u →
      amountOf t Γ σ = (y.denote σ).map (·.1) → Pair σ t u (.prim .uint) x y
  | kint {x : Tm D Γ.ctx (.val .uint)} {y : Tm D Γ.ctx .kint} : x.eval σ = some u →
      amountOf t Γ σ = y.denote σ → Pair σ t u .kint (.app1 .toInt x) y
theorem Reads.pair (ha : Reads a Γ σ u) (na : a.checkAt? = none) {p}
    (h : NTm.resolvePairV a t Γ = .ok p) : Pair σ t u p.1 p.2.1 p.2.2 := by
  obtain ⟨x, ex, rx⟩ := ha.resolveV
  unfold NTm.resolvePairV at h
  simp only [na, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, e, h⟩ := ok_bind h; cases rx.symm.trans e
  dsimp only at h
  split at h
  · obtain ⟨y, e, h⟩ := ok_bind h; cases h
    exact .uint ex (amountOf_check ‹_› e)
  · rename_i nt
    obtain ⟨_, e, h⟩ := ok_bind h; cases e
    obtain ⟨⟨q, y⟩, r, h⟩ := ok_bind h
    have am := amountOf_resolve (σ := σ) nt r
    by_cases k : q = .kint
    · subst k; cases h; exact .kint ex am
    · have h : (NTm.widen t.text q (.val .uint) y >>= fun y => pure ⟨.prim .uint, x, y⟩) =
          Except.ok p := by cases q <;> first | exact h | exact absurd rfl k
      obtain ⟨_, w, h⟩ := ok_bind h
      obtain ⟨rfl, rfl⟩ := widen_uint w
      cases h; exact .uint ex am
theorem Reads.pair' (ha : Reads a Γ σ u) (na : a.checkAt? = none) {p}
    (h : NTm.resolvePairV t a Γ = .ok p) : Pair σ t u p.1 p.2.2 p.2.1 := by
  obtain ⟨x, ex, rx⟩ := ha.resolveV
  obtain ⟨x', ex', sx, cx⟩ := ha
  unfold NTm.resolvePairV at h
  simp only [na, Option.isSome_none, Option.isNone_none, Bool.and_true] at h
  split at h
  · obtain ⟨_, e, h⟩ := ok_bind h; cases rx.symm.trans e
    obtain ⟨y, e, h⟩ := ok_bind h; cases h
    exact .uint ex (amountOf_check ‹_› e)
  · rename_i nt
    obtain ⟨v, r, h⟩ := ok_bind h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, e, h⟩ := ok_bind h; cases e
    obtain ⟨_, e, h⟩ := ok_bind h; cases sx.symm.trans e
    unfold NTm.resolveV at r
    obtain ⟨⟨s, y⟩, e, r⟩ := ok_bind r
    have am := amountOf_resolve (σ := σ) nt e
    cases s with
    | val q => 
      cases r
      cases q with
      | uint => cases h; exact .uint ex' am
      | _ => cases h
    | kint => cases r; cases h; exact .kint ex' am
    | _ => cases r
theorem ofInt_val {n : Int} {v : Word} (h : PrimTy.uint.ofInt? n = some v) : v.1 = n := by
  obtain ⟨_, h⟩ := Option.dite_none_right_eq_some.mp h; cases h; rfl
/-- `b == a ⊕ t`, a sum or difference: no side overflows, or it is false. -/
theorem Reads.sum {op : BinOp} (hop : op = .add ∨ op = .sub) (hb : Reads b Γ σ w)
    (nb : b.checkAt? = none) (ha : Reads a Γ σ u) (na : a.checkAt? = none)
    (h : NRead.eq b (.binop op a t) Γ = .ok φ) (hφ : holds σ φ) :
    ∃ z, amountOf t Γ σ = some z ∧ w.1 = op.evalZ u.1 z := by
  obtain ⟨⟨_, bx, ry⟩, hp, h⟩ := ok_bind h
  have am : amountOf (NTerm.binop op a t) Γ σ = some w.1 := by
    have P := hb.pair nb hp
    cases P with
    | uint ex am => cases h; rw [am, ← hφ, Tm.denote_eval σ _ _ ex]; rfl
    | @kint x _ ex am =>
      cases h
      have e : x.denote σ = some w := Tm.denote_eval σ _ _ ex
      have hφ : ((x.denote σ).map (·.1) >>= fun a => ry.denote σ >>= fun b =>
        some (BinOp.cmpZ .eqB a b)) = some true := hφ
      rw [am]
      rw [e] at hφ
      cases hy : ry.denote σ with
      | none => rw [hy] at hφ; cases hφ
      | some z =>
        rw [hy] at hφ; exact congrArg some (of_decide_eq_true (Option.some.inj hφ)).symm
  cases r : (NTerm.binop op a t).resolve Γ with
  | error => unfold amountOf at am; rw [if_neg (by exact Bool.false_ne_true), r] at am; cases am
  | ok q =>
    rw [amountOf_resolve (by exact Bool.false_ne_true) r] at am
    obtain ⟨⟨_, ax, ty⟩, hp, r⟩ := ok_bind r
    have P := ha.pair na hp
    cases P with
    | uint ex am' =>
      have e : Tm.denote (Γ := Γ.ctx) (s := .val .uint) σ ax = some u := Tm.denote_eval σ _ _ ex
      rw [am']
      rcases hop with rfl | rfl <;> cases r
      all_goals
        obtain ⟨v, hv, am⟩ := Option.map_eq_some_iff.mp am
        obtain ⟨_, e', hv⟩ := Option.bind_eq_some_iff.mp hv
        cases e.symm.trans e'
        obtain ⟨z, hz, hv⟩ := Option.bind_eq_some_iff.mp hv
        exact ⟨z.1, by rw [hz]; rfl, am.symm.trans (ofInt_val hv)⟩
    | @kint x _ ex am' =>
      have e : x.denote σ = some u := Tm.denote_eval σ _ _ ex
      rw [am']
      rcases hop with rfl | rfl <;> cases r
      all_goals
        obtain ⟨_, e', am⟩ := Option.bind_eq_some_iff.mp am
        obtain ⟨_, e'', e'⟩ := Option.map_eq_some_iff.mp e'
        cases e.symm.trans e''; cases e'
        obtain ⟨z, hz, am⟩ := Option.bind_eq_some_iff.mp am
        exact ⟨z, hz, (Option.some.inj am).symm⟩
/-- `t <= a`. -/
theorem Reads.le (ha : Reads a Γ σ u) (na : a.checkAt? = none)
    (h : NRead.bool (.binop .le t a) Γ = .ok φ) (hφ : holds σ φ) :
    ∃ z, amountOf t Γ σ = some z ∧ z ≤ u.1 := by
  obtain ⟨p, hp, h⟩ := ok_bind h
  obtain ⟨⟨_, y⟩, r, hp⟩ := ok_bind hp
  obtain ⟨⟨_, y⟩, r, r'⟩ := ok_bind r
  obtain ⟨⟨_, ty, ax⟩, hq, r⟩ := ok_bind r
  have P := ha.pair' na hq
  cases P with
  | uint ex am =>
    have e : Tm.denote (Γ := Γ.ctx) (s := .val .uint) σ ax = some u := Tm.denote_eval σ _ _ ex
    rw [am]
    cases r; cases r'; cases hp; cases h
    obtain ⟨z, hz, hφ⟩ := Option.bind_eq_some_iff.mp hφ
    obtain ⟨_, e', hφ⟩ := Option.bind_eq_some_iff.mp hφ
    cases e.symm.trans e'
    exact ⟨z.1, congrArg (Option.map _) hz, of_decide_eq_true (Option.some.inj hφ)⟩
  | @kint x _ ex am =>
    have e : x.denote σ = some u := Tm.denote_eval σ _ _ ex
    rw [am]
    cases r; cases r'; cases hp; cases h
    obtain ⟨z, hz, hφ⟩ := Option.bind_eq_some_iff.mp hφ
    obtain ⟨_, e', hφ⟩ := Option.bind_eq_some_iff.mp hφ
    obtain ⟨_, e'', e'⟩ := Option.map_eq_some_iff.mp e'
    cases e.symm.trans e''; cases e'
    exact ⟨z, hz, of_decide_eq_true (Option.some.inj hφ)⟩
/-! ## Storage reads -/
/-- `S` is the storage `s`. -/
def Stores (S : NSTerm D) (Γ : NCtx) (σ : State D Γ.ctx) (s : Storage D) : Prop :=
  ∃ x : Tm D Γ.ctx .st, x.eval σ = some s ∧ S.resolve Γ = .ok ⟨_, x⟩
theorem root_resolve {r : Name} {T : Ty} (h : D.rootType r = some T) :
    (NPTerm.root r : NPTerm D).resolve Γ = .ok ⟨_, .app0 (.root r h)⟩ := by
  change (match h : D.rootType r with | some _ => _ | none => _) = _
  split
  · rename_i h'; cases h.symm.trans h'; rfl
  · rename_i h'; cases h.symm.trans h'
variable {S : NSTerm D} {s : Storage D} {q : NPTerm D}
theorem Stores.find (hS : Stores S Γ σ s) {x : Tm D Γ.ctx (.path (.prim .uint))} {p : SRef D _}
    (hx : x.eval σ = some p) (rx : q.resolve Γ = .ok ⟨_, x⟩) (tot : (s.find p).isSome = true) :
    ∃ v, Reads (.find S q) Γ σ v ∧ readWord s p = v.1 := by
  obtain ⟨y, ey, ry⟩ := hS
  obtain ⟨⟨v⟩, hv⟩ := Option.isSome_iff_exists.mp tot
  have r : (NTerm.find S q).resolve Γ = .ok ⟨_, .app2 .find y x⟩ := by
    change (S.resolve Γ >>= fun _ => q.resolve Γ >>= _) = _
    rw [ry, rx]; rfl
  refine ⟨v, ⟨_, ?_, r, ?_⟩, by unfold readWord; rw [hv]⟩
  · change ((y.eval σ).bind fun a => (x.eval σ).bind fun b => (a.find b).bind _) = _
    rw [ey, hx]; simp only [Option.bind_some, hv]; rfl
  · change ((NTerm.find S q).resolve Γ >>= _) = _
    rw [r]; rfl
theorem Stores.root {r : Name} (hS : Stores S Γ σ s) (h : D.rootType r = some (.prim .uint)) :
    ∃ v, Reads (.find S (.root r)) Γ σ v ∧ readWord s (.ofRoot r h) = v.1 :=
  hS.find rfl (root_resolve h) rfl
theorem Stores.cell (hS : Stores S Γ σ s) (m : MapSlot D) {k : Word} (hk : Reads t Γ σ k) :
    ∃ v, Reads (.find S (.at (.root m.name) t)) Γ σ v ∧ readWord s (m.cell k) = v.1 := by
  obtain ⟨x, ex, _, cx⟩ := hk
  refine hS.find (x := .app2 (.at .map) (.app0 (.root _ m.typed)) x) ?_ ?_ (m.total s k)
  · change (Option.bind (some _) fun a => (x.eval σ).bind fun b => _) = _
    rw [ex]; simp only [Option.bind_some, Storage.atT, Storage.checkIndex]
    rw [show σ.glob.storage.find (SRef.ofRoot m.name m.typed) = some (σ.glob.storage.get m.typed) from rfl]
    simp only [Storage.inBounds, bind, Option.bind_some, SRef.index, SRef.append, Path.index_map,
      SRef.ofRoot, Path.append_nil]; rfl
  · change ((NPTerm.root m.name : NPTerm D).resolve Γ >>= _) = _
    rw [root_resolve m.typed]
    change (t.check _ Γ >>= _) = _
    rw [cx]; rfl
end Solidity.TokenSpec
