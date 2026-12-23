import Solidity.Calculus.CloseFrame
import Solidity.Calculus.SpecPredicates.Lemmas

/-!
# Closed predicate calls under the diamond

`applyOnPred` takes an update into the bindings of closed calls under the
box.  Under the diamond the update must also return, written `⟨U⟩ true`:

* `holds_diamond_iff`: `⟨U⟩ φ` is `[U] φ` and `⟨U⟩ true`, for every update
  and every formula.
* `applyOnPredTotal`: `applyOnPred` under the diamond.
* `updReturnsB`: a check that an update returns in every state.
* `useBox`, `usePred`, `usePredChecked`, `useReturns`: the forms on a sequent
  `H ⟹ ⟨U⟩ φ`, "the update returns" a premise of its own.

`⟨U⟩ true` holds where `U` lands and where it is out of gas (`Upd.exh`),
which both modalities accept (`holds_updReturns`): the diamond's own reading,
so the equivalence has no exception.
-/

namespace Solidity.SpecPred

open Solidity

variable {C : Contract} {Γ Δ : Ctx}

/-! ## The diamond is the box and a return -/

/-- `⟨U⟩ true`: the update returns, or is out of gas. -/
abbrev updReturns (U : Upd C Γ Δ) : Fml C Γ := .upd .diamond U .tt

/-- After `U` under the diamond: after `U` under the box, and `U` returns. -/
theorem afterT_diamond_iff (U : Upd C Γ Δ) (σ : State C Γ) (p : State C Δ → Prop) :
    U.afterT .diamond σ p ↔ U.afterT .box σ p ∧ U.afterT .diamond σ (fun _ => True) :=
  ⟨fun h => ⟨Upd.afterT_intro (fun _ => trivial) fun _ _ hL => h.of_lands hL,
      Upd.afterT_imp h fun _ _ => trivial⟩,
    fun h => Upd.afterT_introX (fun he => h.2.of_none he) fun _ _ hL => h.1.of_lands hL⟩

/-- **`⟨U⟩ φ` is `[U] φ` and `⟨U⟩ true`**, for every update and formula. -/
theorem holds_diamond_iff (U : Upd C Γ Δ) (φ : Fml C Δ) (σ : State C Γ) :
    holds σ (.upd .diamond U φ) ↔ holds σ (.upd .box U φ) ∧ holds σ (updReturns U) :=
  afterT_diamond_iff U σ (holds · φ)

/-- What `⟨U⟩ true` says: `U` lands, or it is out of gas. -/
theorem holds_updReturns (U : Upd C Γ Δ) (σ : State C Γ) :
    holds σ (updReturns U) ↔ (∃ g, U.globT σ = some g) ∨ U.exh σ = true := by
  constructor
  · intro h
    cases hg : U.globT σ with
    | some g => exact .inl ⟨g, rfl⟩
    | none => exact .inr ((Upd.afterT.of_none h hg).resolve_left id)
  · rintro (⟨g, hg⟩ | hx)
    · exact Upd.afterT_intro (fun he => by rw [hg] at he; cases he) fun _ _ _ => trivial
    · exact Upd.afterT_introX (fun _ => .inr hx) fun _ _ _ => trivial

/-! ## An update through a closed call, under the diamond -/

/-- **`⟨U⟩ φ` from `φ[U]` and `⟨U⟩ true`**: `applyOnPred` under the diamond.
Every call stays closed. -/
theorem applyOnPredTotal {U : Upd C Γ Δ} {η : Binding C Γ Δ} (hη : updBinding? U = some η)
    (φ : Form C Δ) (σ : State C Γ) (returns : holds σ (updReturns U))
    (h : holds σ (φ.inst η).toFml) : holds σ (.upd .diamond U φ.toFml) :=
  (holds_diamond_iff U _ σ).2 ⟨applyOnPred hη φ σ h, returns⟩

/-! ## Updates that return in every state -/

/-- A unary symbol that returns where its argument does. -/
def op1ReturnsB {a s : Srt} : Op1 C a s → Bool
  | .unop .. | .next | .wt | .cleanTail => false
  | _ => true

/-- A mapping's entry, which is always there. -/
def mapB {R : RefTy} {k : PrimTy} {V : Ty} : IndexTy R k V → Bool
  | .map => true
  | .arr _ => false

/-- A binary symbol that returns where its arguments do, a path argument
going through no array slot: a storage read or delete, a mapping's entry,
KeY's `int` arithmetic. -/
def op2ReturnsB {a b s : Srt} : Op2 C a b s → Bool
  | .find | .sfind | .delAt | .zbin .. | .zcmp .. => true
  | .at it => mapB it
  | _ => false

/-- The same for a ternary symbol: a storage write, a mapping's entry. -/
def op3ReturnsB {a b c s : Srt} : Op3 C a b c s → Bool
  | .save => true
  | .atIn it => mapB it
  | _ => false

/-- A term that returns in every state (`returnsB`, with the storage's reads
and writes at a state variable, its members and its mappings' entries). -/
def tmReturnsB : {s : Srt} → Tm C Γ s → Bool
  | _, .pvV _ | _, .pvS _ | _, .pvZ _ | _, .app0 _ => true
  | _, .netOf _ a => tmReturnsB a
  | _, .app1 o x => op1ReturnsB o && tmReturnsB x
  | _, .app2 o x y => op2ReturnsB o && (tmReturnsB x && tmReturnsB y)
  | _, .app3 o x y z => op3ReturnsB o && (tmReturnsB x && (tmReturnsB y && tmReturnsB z))
  | _, .pvP _ | _, .pvI _ => false

def rhsReturnsB : {t : LTy} → Rhs C Γ t → Bool
  | _, .val t => tmReturnsB t
  | _, .path p => tmReturnsB p
  | _, .mref i => tmReturnsB i
  | _, .store s => tmReturnsB s
  | _, .zint t => tmReturnsB t
  | _, .unset | _, .saveNet | _, .saveNetMt => true

def elemReturnsB : UpdElem C Γ Δ → Bool
  | .local _ r => rhsReturnsB r
  | .storage s => tmReturnsB s
  | .memory m => tmReturnsB m
  | .setBalance a => tmReturnsB a
  | .net r _ a | .pay r a | .netMt r a => tmReturnsB r && tmReturnsB a
  | .selfBalance .. => false

/-- **The update returns in every state**, read off its terms.  A check, not
a decision: it may refuse an update that always returns.  Among others it
refuses a Solidity operator (also one that cannot overflow, a comparison), a balance
moved by an amount, a place in an array, a `push` or `pop`, a read or write
of memory, and an alias or memory local read (it may be unset). -/
def updReturnsB : {Δ : Ctx} → Upd C Γ Δ → Bool
  | _, .nil => true
  | _, .snoc U e => updReturnsB U && elemReturnsB e
  | _, .decl U _ r => updReturnsB U && rhsReturnsB r
  | _, .pop U _ | _, .drop U _ => updReturnsB U

/-- What the check says of a value: a path goes through no array slot. -/
def NoSlot {H : HTy} : (s : Srt) → s.Den C H → Prop
  | .path _, r => r.path.total = true
  | _, _ => True

theorem _root_.Solidity.Path.total_append : {T U W : Ty} → (p : Path T U) → (q : Path U W) →
    p.total = true → q.total = true → (p.append q).total = true
  | _, _, _, .nil, _, _, hq => by rw [Path.append_nil]; exact hq
  | _, _, _, .field _ p, q, hp, hq => by
    rw [Path.append_field]; exact Path.total_append p q hp hq
  | _, _, _, .key _ p, q, hp, hq => by
    rw [Path.append_key]; exact Path.total_append p q hp hq
  | _, _, _, .at .., _, hp, _ | _, _, _, .atF .., _, hp, _ => by cases hp

theorem _root_.Solidity.Path.total_index_map {k : PrimTy} {V : Ty} (i : k.Denote) :
    (Path.index (IndexTy.map (V := V)) i).total = true := by
  rw [Path.index_map]; simp only [Path.total]

theorem op1ReturnsB_eval (g : State C []) {a s : Srt} (o : Op1 C a s) (h : op1ReturnsB o = true)
    (v : a.Den C g.H) (hv : NoSlot a v) : ∃ w, o.eval g (some v) = some w ∧ NoSlot s w := by
  rw [Op1.eval_eq_evalM]
  cases o with
  | field hf => exact ⟨_, rfl, Path.total_append _ _ hv rfl⟩
  | unop | next | wt | cleanTail => cases h
  | _ => exact ⟨_, rfl, trivial⟩

theorem op2ReturnsB_eval (g : State C []) {a b s : Srt} (o : Op2 C a b s)
    (h : op2ReturnsB o = true) (v : a.Den C g.H) (w : b.Den C g.H) (hv : NoSlot a v)
    (hw : NoSlot b w) : ∃ x, o.eval g (some v) (some w) = some x ∧ NoSlot s x := by
  rw [Op2.eval_eq_evalM]
  cases o with
  | find | sfind =>
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total v w hw)
    simp only [Op2.evalM, Option.bind_eq_bind, Option.bind_some, hx]
    exact ⟨_, rfl, trivial⟩
  | delAt =>
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Storage.delete_ne_none_total v w hw)
    exact ⟨x, hx, trivial⟩
  | «at» it =>
    cases it with
    | arr => cases h
    | map =>
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total g.storage v hv)
      simp only [Op2.evalM, Storage.atT, Storage.checkIndex, Option.bind_eq_bind,
        Option.bind_some, hx]
      exact ⟨_, rfl, Path.total_append _ _ hv (Path.total_index_map w)⟩
  | zbin | zcmp => exact ⟨_, rfl, trivial⟩
  | _ => cases h

theorem op3ReturnsB_eval (g : State C []) {a b c s : Srt} (o : Op3 C a b c s)
    (h : op3ReturnsB o = true) (v : a.Den C g.H) (w : b.Den C g.H) (u : c.Den C g.H)
    (hw : NoSlot b w) : ∃ x, o.eval g (some v) (some w) (some u) = some x ∧ NoSlot s x := by
  rw [Op3.eval_eq_evalM]
  cases o with
  | save =>
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Storage.write_ne_none_total v w hw u)
    exact ⟨x, hx, trivial⟩
  | atIn it =>
    cases it with
    | arr => cases h
    | map =>
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (Storage.find_ne_none_total v w hw)
      simp only [Op3.evalM, Storage.atT, Storage.checkIndex, Option.bind_eq_bind,
        Option.bind_some, hx]
      exact ⟨_, rfl, Path.total_append _ _ hw (Path.total_index_map u)⟩
  | _ => cases h

theorem tmReturnsB_eval (σ : State C Γ) {s : Srt} (t : Tm C Γ s) (h : tmReturnsB t = true) :
    ∃ v, t.eval σ = some v ∧ NoSlot s v := by
  induction t with
  | pvV _ | pvS _ | pvZ _ => exact ⟨_, rfl, trivial⟩
  | app0 o =>
    rw [Tm.eval_app0, Op0.eval_eq_evalM]
    cases o with
    | root => exact ⟨_, rfl, rfl⟩
    | _ => exact ⟨_, rfl, trivial⟩
  | netOf i a ih =>
    obtain ⟨v, hv, -⟩ := ih h
    exact ⟨_, by show (a.eval σ).bind _ = _; rw [hv]; rfl, trivial⟩
  | app1 o x ih =>
    obtain ⟨ho, hx⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨v, hv, nv⟩ := ih hx
    rw [Tm.eval_app1, hv]
    exact op1ReturnsB_eval σ.glob o ho v nv
  | app2 o x y ihx ihy =>
    obtain ⟨ho, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨v, hv, nv⟩ := ihx hx
    obtain ⟨w, hw, nw⟩ := ihy hy
    rw [Tm.eval_app2, hv, hw]
    exact op2ReturnsB_eval σ.glob o ho v w nv nw
  | app3 o x y z ihx ihy ihz =>
    obtain ⟨ho, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hx, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hy, hz⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨v, hv, -⟩ := ihx hx
    obtain ⟨w, hw, nw⟩ := ihy hy
    obtain ⟨u, hu, -⟩ := ihz hz
    rw [Tm.eval_app3, hv, hw, hu]
    exact op3ReturnsB_eval σ.glob o ho v w u nw
  | _ => cases h

theorem rhsReturnsB_eval (σ : State C Γ) {t : LTy} (r : Rhs C Γ t) (h : rhsReturnsB r = true) :
    ∃ v, r.eval σ = some v := by
  cases r with
  | unset | saveNet | saveNetMt => exact ⟨_, rfl⟩
  | val t | zint t =>
    obtain ⟨v, hv, -⟩ := tmReturnsB_eval σ t h
    exact ⟨v, hv⟩
  | path t | mref t | store t =>
    obtain ⟨v, hv, -⟩ := tmReturnsB_eval σ t h
    exact ⟨_, by show (t.eval σ).bind _ = _; rw [hv]; rfl⟩

theorem elemReturnsB_okB (σ : State C Γ) (e : UpdElem C Γ Δ) (h : elemReturnsB e = true) :
    e.okB σ = true := by
  have tm : ∀ {s : Srt} (t : Tm C Γ s), tmReturnsB t = true → (t.eval σ).isSome = true :=
    fun t ht => by obtain ⟨v, hv, -⟩ := tmReturnsB_eval σ t ht; rw [hv]; rfl
  cases e with
  | «local» _ r =>
    obtain ⟨v, hv⟩ := rhsReturnsB_eval σ r h
    show (r.eval σ).isSome = true
    rw [hv]; rfl
  | storage t | «memory» t | setBalance t => exact tm t h
  | net r _ a | pay r a | netMt r a =>
    obtain ⟨hr, ha⟩ := Bool.and_eq_true_iff.1 h
    exact Bool.and_eq_true_iff.2 ⟨tm r hr, tm a ha⟩
  | selfBalance => cases h

/-- **`updReturnsB` is sound**: the update lands in every state, so it is not
out of gas either. -/
theorem updReturnsB_globT (σ : State C Γ) : {Δ : Ctx} → (U : Upd C Γ Δ) →
    updReturnsB U = true → ∃ g, U.globT σ = some g
  | _, .nil, _ => ⟨_, rfl⟩
  | _, .snoc U e, h => by
    obtain ⟨hU, he⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨g, hg⟩ := updReturnsB_globT σ U hU
    show ∃ g, (U.globT σ).bind (e.globT σ) = some g
    rw [hg]
    exact Option.isSome_iff_exists.1 ((e.globT_isSome σ g).trans (elemReturnsB_okB σ e he))
  | _, .decl U _ r, h => by
    obtain ⟨hU, hr⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨g, hg⟩ := updReturnsB_globT σ U hU
    obtain ⟨v, hv⟩ := rhsReturnsB_eval σ r hr
    exact ⟨g, by
      show (U.globT σ).bind (fun g => (r.eval σ).bind fun _ => some g) = _
      rw [hg, hv]; rfl⟩
  | _, .pop U _, h | _, .drop U _, h => updReturnsB_globT σ U h

theorem updReturnsB_holds {U : Upd C Γ Δ} (h : updReturnsB U = true) (σ : State C Γ) :
    holds σ (updReturns U) :=
  (holds_updReturns U σ).2 (.inl (updReturnsB_globT σ U h))

/-! ## On a sequent

`(H.upd .diamond U).wrap φ` is `H.wrap (.upd .diamond U φ)` by definition, so
each form applies at the leaf a diamond proof leaves (`Proves.closeHolds`). -/

/-- **The diamond on a sequent** `H ⟹ ⟨U⟩ φ`, for every update and formula:

```
"Returns":  H ⟹ ⟨U⟩ true
"Box":      H ⟹ [U] φ
``` -/
theorem useBox (H : Hyps C [] Γ) (U : Upd C Γ Δ) (φ : Fml C Δ)
    (returns : Fml.Valid (H.wrap (updReturns U)))
    (box : Fml.Valid (H.wrap (.upd .box U φ))) : Fml.Valid (H.wrap (.upd .diamond U φ)) :=
  fun σ => H.wrap_and (fun τ hr hb => (holds_diamond_iff U φ τ).2 ⟨hb, hr⟩) σ (returns σ) (box σ)

/-- **`applyOnPredTotal` on a sequent** `H ⟹ ⟨U⟩ φ`, `φ`'s calls closed:

```
"Returns":  H ⟹ ⟨U⟩ true
"Spec":     H ⟹ φ[U]
``` -/
theorem usePred {U : Upd C Γ Δ} {η : Binding C Γ Δ} (hη : updBinding? U = some η)
    (H : Hyps C [] Γ) (φ : Form C Δ) (returns : Fml.Valid (H.wrap (updReturns U)))
    (spec : Fml.Valid (H.wrap (φ.inst η).toFml)) :
    Fml.Valid (H.wrap (.upd .diamond U φ.toFml)) :=
  fun σ => H.wrap_and (applyOnPredTotal hη φ) σ (returns σ) (spec σ)

/-- `usePred` with "Returns" by the check. -/
theorem usePredChecked {U : Upd C Γ Δ} {η : Binding C Γ Δ} (hη : updBinding? U = some η)
    (returns : updReturnsB U = true) (H : Hyps C [] Γ) (φ : Form C Δ)
    (spec : Fml.Valid (H.wrap (φ.inst η).toFml)) :
    Fml.Valid (H.wrap (.upd .diamond U φ.toFml)) :=
  fun σ => H.wrap_mono (fun τ => applyOnPredTotal hη φ τ (updReturnsB_holds returns τ)) σ (spec σ)

/-- A formula true in every state after `U`, as a lemma's "Returns" or "Post"
branch often is: only "the update returns" is owed. -/
theorem useReturns (H : Hyps C [] Γ) (U : Upd C Γ Δ) {φ : Fml C Δ} (valid : ∀ τ, holds τ φ)
    (returns : Fml.Valid (H.wrap (updReturns U))) : Fml.Valid (H.wrap (.upd .diamond U φ)) :=
  fun σ => H.wrap_mono (φ := updReturns U) (ψ := .upd .diamond U φ)
    (fun _ h => Upd.afterT_imp h fun τ _ => valid τ) σ (returns σ)

/-- "Returns" by the check, behind a context with no diamond of its own. -/
theorem returnsChecked {H : Hyps C [] Γ} (hb : H.boxOnly = true) {U : Upd C Γ Δ}
    (h : updReturnsB U = true) : Fml.Valid (H.wrap (updReturns U)) :=
  H.wrap_valid (φ := updReturns U) hb (updReturnsB_holds h)

end Solidity.SpecPred
