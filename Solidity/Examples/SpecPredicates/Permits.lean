import Solidity.Calculus.SpecPredicates.Print
import Solidity.Calculus.SpecPredicates.TotalUpdates
import Solidity.Calculus.Sound
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Examples.TotalSpecs.Support

/-!
# A predicate over a nested mapping: `canUse(o, s, v)`

```
mapping(uint => mapping(uint => uint)) allowed;
function permit(uint o, uint s, uint v) public { allowed[o][s] = v; }
function use(uint o, uint s, uint v) public { require(v <= allowed[o][s]); allowed[o][s] -= v; }

predicate canUse(uint o, uint s, uint v) = v <= allowed[o][s];
lemma canUseLess(o, s, v, w) requires canUse(o, s, v) ∧ w <= v ensures canUse(o, s, w)
```

* `less`, `permit_grants_less`: the lemma and two uses of it.
* `permit_grants`, `permit_returns`: `permit(o, s, v)` establishes `canUse(o, s, v)`.
* `use_returns`, `use_rejects`: `use(o, s, v)` returns (exhaustion aside) where `canUse(o, s, v)`
  holds and never elsewhere; `use_returns_iff`: the exact form, of its body run from `o, s, v`.
* `permit_keeps`, `use_keeps`: both keep `canUse(p, q, w)` where `(p, q)` is not `(o, s)`;
  `…_other_owner` and `…_other_spender`: also where only one of the two keys differs.
* `use_same_pair_fails`: the control, the claim of `use_keeps` for the same pair, is false.

`permitWalk`, `permitWalk₆` and `useWalk₆` run the two bodies by the calculus before **any**
specification `φ` and unfold nothing in `φ`: the updates go into the binding of the closed
call.  `canUse` is unfolded, by definitional equality, only here:

* `useWalk₆`: `canUse(o, s, v)` once, as the condition of `use`'s `require`;
* `canUseLess`: in `requires` and in `ensures`, in the lemma's proof;
* `permit_grants`: once, on the storage `permit` leaves;
* `permit_grants_less`: once, to carry `canUse(o, s, v)` under the binder of `w`;
* `permit_keeps`, `use_keeps`: before the call and on the storage the call leaves, and in
  `use_keeps` also `canUse(o, s, v)`, which `useWalk₆` hands over;
* `use_returns`, `use_rejects`, `use_total`: in the precondition;
* `use_same_pair_fails`: evaluated at the state `five`.
-/

namespace Solidity.Examples.SpecPredicates.Permits

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred Solidity.Scoped

def Permits : Contract := contract!{
  mapping(uint => mapping(uint => uint)) allowed;
  function permit(uint o, uint s, uint v) public { allowed[o][s] = v; }
  function use(uint o, uint s, uint v) public {
    require(v <= allowed[o][s]);
    allowed[o][s] -= v;
  }
}

local instance : InContract := ⟨Permits⟩

variable {Γ Δ Θ : Ctx}

/-! ## The predicate -/

abbrev U : LTy := .val .uint
abbrev B : LTy := .val .bool
abbrev A : LTy := .alias (.mapping .uint (.prim .uint))
abbrev Three : Ctx := [U, U, U]
abbrev Four : Ctx := [U, U, U, U]
abbrev Six : Ctx := [U, U, U, U, U, U]

/-- The value local `n` declarations back: `v# 0` is the last one. -/
local macro "v# " n:num : term => do
  let mut i ← `(Idx.here)
  for _ in [0:n.getNat] do i ← `(Idx.there $i)
  `(Tm.pvV $i)

/-- `p[s]` -/
abbrev below (p : Tm Permits Γ (.path (.ref (.mapping .uint (.prim .uint)))))
    (s : Tm Permits Γ (.val .uint)) : Tm Permits Γ (.path (.prim .uint)) := .app2 (.at .map) p s
/-- `allowed[o][s]`, the path -/
abbrev entry (o s : Tm Permits Γ (.val .uint)) : Tm Permits Γ (.path (.prim .uint)) :=
  below (.app2 (.at .map) (.app0 (.root "allowed" rfl)) o) s
/-- `find(storage, p)` -/
abbrev valueAt (p : Tm Permits Γ (.path (.prim .uint))) : Tm Permits Γ (.val .uint) :=
  .app2 .find (.app0 .storage) p
/-- `save(storage, p, x)` -/
abbrev saved (p : Tm Permits Γ (.path (.prim .uint))) (x : Tm Permits Γ (.val .uint)) :
    Tm Permits Γ .st := .app3 .save (.app0 .storage) p (.app1 .sval x)
abbrev minus (a b : Tm Permits Γ (.val .uint)) : Tm Permits Γ (.val .uint) :=
  .app2 (.binop .sub rfl) a b
/-- `save(storage, allowed[o][s], allowed[o][s] - v)` -/
abbrev spent (o s v : Tm Permits Γ (.val .uint)) : Tm Permits Γ .st :=
  saved (entry o s) (minus (valueAt (entry o s)) v)
abbrev atMost (a b : Tm Permits Γ (.val .uint)) : Tm Permits Γ (.val .bool) :=
  .app2 (.binop .le rfl) a b
abbrev yes : Tm Permits Γ (.val .bool) := .app0 (.lit true)

/-- `canUse(o, s, v) = v <= allowed[o][s]` -/
def canUse : Pred Permits Three := ⟨"canUse", .eq (atMost (v# 0) (valueAt (entry (v# 2) (v# 1)))) yes⟩

/-- The closed call `canUse(o, s, v)` -/
abbrev can (o s v : Tm Permits Γ (.val .uint)) : Form Permits Γ :=
  canUse.call { args := args![.val v, .val s, .val o] }

/-! ## Updates before any specification -/

/-- The binding that passes over the newest locals `ts`. -/
def past (ts : Ctx) (Γ : Ctx) : Binding Permits (ts ++ Γ) Γ :=
  match ts with
  | [] => .id Γ
  | _ :: ts => ⟨.app0 .storage, .net, (past ts Γ).args.map (Arg.wk (.drop .refl))⟩

/-- `g = true → φ[κ]` -/
def when (g : Tm Permits Γ (.val .bool)) (φ : Form Permits Δ) (κ : Binding Permits Γ Δ) :
    Form Permits Γ := .imp (.eq g yes) (φ.inst κ)

theorem when_inst (g : Tm Permits Γ (.val .bool)) (φ : Form Permits Θ) (κ : Binding Permits Γ Θ)
    (η : Binding Permits Δ Γ) (σ : State Permits Δ) :
    holds σ ((when g φ κ).inst η).toFml ↔ holds σ (when (instTm η g) φ (κ.comp η)).toFml := by
  rw [Form.holds_toFml, Form.holds_toFml]
  refine imp_congr Iff.rfl ?_
  rw [Form.sem_inst, Form.sem_inst, Form.sem_inst, rd_comp]

/-- An update goes into the guard and the binding. -/
theorem through {U : Upd Permits Γ Δ} {H : Hyps Permits [] Γ} {φ : Form Permits Θ}
    {g : Tm Permits Δ (.val .bool)} {κ : Binding Permits Δ Θ} {η : Binding Permits Γ Δ}
    (g' : Tm Permits Γ (.val .bool)) (κ' : Binding Permits Γ Θ)
    (hη : updBinding? U = some η) (hg : instTm η g = g') (hκ : κ.comp η = κ')
    (spec : Fml.Valid (H.wrap (when g' φ κ').toFml)) :
    Fml.Valid ((H.upd .box U).wrap (when g φ κ).toFml) := by
  subst hg hκ
  exact fun σ => H.wrap_mono (fun τ h => applyOnPred hη _ τ ((when_inst g φ κ η τ).2 h)) σ (spec σ)

theorem past_rd {t : LTy} (σ : State Permits Γ) (v : t.TDenote Permits σ.H) :
    (past [t] Γ).rd (base (σ.push v)) (.of (σ.push v)) = Reading.of σ := by
  have h := rdArgs_wk (b := base σ) (.of σ) (rdLocal t v) (ArgList.vars Γ)
  rw [rdArgs_vars] at h
  exact congrArg (fun e => (⟨(some σ.storage, σ.storage.obs), σ.net, e⟩ :
    Solidity.SpecPred.Reading Permits (base σ).H Γ)) h

/-- A hidden local that neither the guard nor the binding reads is dropped. -/
theorem hidden {m : Modality} {x : Var} {t : LTy} {H : Hyps Permits [] Γ} {φ : Form Permits Θ}
    {g : Tm Permits (t :: Γ) (.val .bool)} {κ : Binding Permits (t :: Γ) Θ}
    (g' : Tm Permits Γ (.val .bool)) (κ' : Binding Permits Γ Θ)
    (hg : g = instTm (past [t] Γ) g') (hκ : κ = κ'.comp (past [t] Γ))
    (spec : Fml.Valid (H.wrap (when g' φ κ').toFml)) :
    Fml.Valid ((H.bind m x t).wrap (when g φ κ).toFml) := by
  subst hg hκ
  refine fun σ => H.wrap_mono (ψ := .bind m x t _) (fun τ h => ?_) σ (spec σ)
  refine Modality.forallB_intro fun v => ?_
  rw [← when_inst, Form.holds_toFml, Form.sem_inst]
  rw [Form.holds_toFml] at h
  exact (past_rd τ v).symm ▸ h

/-- An update that sets a hidden local, both at once. -/
theorem letIn {m : Modality} {x : Var} {t : LTy} {U : Upd Permits (t :: Γ) Δ}
    {H : Hyps Permits [] Γ} {φ : Form Permits Θ} {g : Tm Permits Δ (.val .bool)}
    {κ : Binding Permits Δ Θ} {η : Binding Permits (t :: Γ) Δ}
    (g' : Tm Permits Γ (.val .bool)) (κ' : Binding Permits Γ Θ) (hη : updBinding? U = some η)
    (hg : instTm η g = instTm (past [t] Γ) g') (hκ : κ.comp η = κ'.comp (past [t] Γ))
    (spec : Fml.Valid (H.wrap (when g' φ κ').toFml)) :
    Fml.Valid (((H.bind m x t).upd .box U).wrap (when g φ κ).toFml) :=
  through (H := H.bind m x t) _ _ hη hg hκ (hidden g' κ' rfl rfl spec)

theorem start {H : Hyps Permits [] Θ} {φ : Form Permits Θ}
    (spec : Fml.Valid (H.wrap (when yes φ (.id Θ)).toFml)) : Fml.Valid (H.wrap φ.toFml) :=
  fun σ => H.wrap_mono (fun τ h => by
    rw [Form.holds_toFml] at h ⊢
    have h := h rfl
    rwa [Form.sem_inst, rd_id] at h) σ (spec σ)

/-- The assumption `g = true` becomes the guard. -/
theorem assume {H : Hyps Permits [] Γ} {φ : Form Permits Θ} {g : Tm Permits Γ (.val .bool)}
    {κ : Binding Permits Γ Θ} (spec : Fml.Valid (H.wrap (when g φ κ).toFml)) :
    Fml.Valid ((H.pre (.eq g yes)).wrap (when yes φ κ).toFml) := by
  refine fun σ => H.wrap_mono (ψ := .imp (.eq g yes) (when yes φ κ).toFml) (fun τ h => ?_) σ (spec σ)
  rw [Form.holds_toFml] at h
  intro hg
  rw [Form.holds_toFml]
  refine fun _ => h ?_
  show (rd _ _ g).2 = (rd _ _ yes).2
  rw [rd_of, rd_of]; exact hg

/-! ## The two bodies before any specification -/

/-- One update or hidden local: the locals passed over, then the storage written so far. -/
local macro "push " l:ident g:term:max ts:term:max st:term:max : tactic =>
  `(tactic| refine $l $g { past $ts _ with st := $st } rfl rfl rfl ?_)

/-- `permit`'s body by its taclets, then its updates into the binding of `φ`. -/
local macro "permit_walk " φ:term:max : tactic => `(tactic| (
  refine Proves.fmlValid (R := .all) ?_
  repeat apply Proves.allIntro
  apply Proves.intro
  apply unfold .internalCallExpand
  iterate 3 (apply unfold .localValueDeclInitDrop; apply update .localValueAssign)
  apply unfold .blockEmpty
  apply unfold .storageIndexWriteCaptureAllComplexRecv
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply unfold .storageLocalDeclInitDrop
  apply update .storageIndexReadMappingBindLocalRoot
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply update .storageIndexWriteMappingSave
  refine Proves.closeHolds (φ := Form.toFml $φ) ?_
    (Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩)
  refine start (φ := $φ) ?_
  push through yes [U, U, U] (.app0 .storage)
  push through yes [U, U, U] (.app0 .storage)
  push through yes [U, A, U, U, U, U] (.app0 .storage)
  push through yes [U, A, U, U, U, U] (saved (below (.pvP (.there .here)) (v# 0)) (v# 2))
  push letIn yes [A, U, U, U, U] (saved (below (.pvP .here) (v# 3)) (v# 1))
  push letIn yes [U, U, U, U] (saved (entry (v# 3) (v# 2)) (v# 0))
  push letIn yes [U, U, U] (saved (entry (v# 2) (v# 1)) (v# 0))
  push letIn yes [U, U] (saved (entry (v# 1) (v# 0)) (v# 2))
  push letIn yes [U] (saved (entry (v# 0) (v# 2)) (v# 1))
  push letIn yes [] (saved (entry (v# 2) (v# 1)) (v# 0))))

/-- `[ permit(o, s, v); ] φ` from `φ` on the storage `permit` leaves. -/
theorem permitWalk (φ : Form Permits Three) : Fml.Valid dl![.box]{
    ∀ uint o; ∀ uint s; ∀ uint v;
    ‹(φ.inst { st := saved (entry (v# 2) (v# 1)) (v# 0), args := .vars _ }).toFml› →
    [ permit(o, s, v); ] ‹φ.toFml› } := by
  permit_walk φ
  exact fun _ _ _ _ h _ => h

/-- The same where `φ` also reads three parameters `p`, `q`, `w` of its own. -/
theorem permitWalk₆ (φ : Form Permits Six) : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    ‹(φ.inst { st := saved (entry (v# 2) (v# 1)) (v# 0), args := .vars _ }).toFml› →
    [ permit(o, s, v); ] ‹φ.toFml› } := by
  permit_walk φ
  exact fun _ _ _ _ _ _ _ h _ => h

/-- `[ use(o, s, v); ] φ` from `canUse(o, s, v) → φ` on the storage `use` leaves. -/
theorem useWalk₆ (φ : Form Permits Six) : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    ‹(Form.imp (can (v# 2) (v# 1) (v# 0))
      (φ.inst { st := spent (v# 2) (v# 1) (v# 0), args := .vars _ })).toFml› →
    [ use(o, s, v); ] ‹φ.toFml› } := by
  refine Proves.fmlValid (R := .all) ?_
  repeat apply Proves.allIntro
  apply Proves.intro
  apply unfold .internalCallExpand
  iterate 3 (apply unfold .localValueDeclInitDrop; apply update .localValueAssign)
  apply unfold .blockEmpty
  apply unfold .requireConditionCapture
  apply unfold .localValueDeclInitDrop
  apply unfold .binopUnfoldRight
  apply unfold .localValueDeclInitDrop
  refine Proves.unfold rfl ?_
  apply unfold .storageLocalDeclInitDrop
  apply update .storageIndexReadMappingBindLocalRoot
  apply update .storageIndexReadMappingFind
  apply update .binopAssignment
  apply splitBox .requireSimple
  case els =>
    apply done .revertBox
    exact .closeTrue rfl
  case thn =>
    apply unfold .storageIndexOpAssignUnfoldLeftFst
    apply unfold .storageLocalDeclInitDrop
    apply update .storageIndexReadMappingBindLocalRoot
    apply update .storageIndexMappingOpAssign
    refine Proves.closeHolds (φ := φ.toFml) ?_
      (Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩)
    refine start (φ := φ) ?_
    push through yes [U, U, U] (.app0 .storage)
    push through yes [U, U, U] (.app0 .storage)
    push through yes [A, U, U, U] (.app0 .storage)
    push through yes [A, U, U, U] (saved (below (.pvP .here) (v# 2))
      (minus (valueAt (below (.pvP .here) (v# 2))) (v# 1)))
    push letIn yes [U, U, U] (spent (v# 2) (v# 1) (v# 0))
    push through yes [B, U, U, U] (spent (v# 3) (v# 2) (v# 1))
    push through yes [B, U, U, U] (spent (v# 3) (v# 2) (v# 1))
    refine assume ?_
    push through (v# 1) [U, B, U, U, U] (spent (v# 4) (v# 3) (v# 2))
    push through (atMost (v# 2) (v# 0)) [U, B, U, U, U] (spent (v# 4) (v# 3) (v# 2))
    push through (atMost (v# 3) (v# 1)) [A, U, B, U, U, U] (spent (v# 5) (v# 4) (v# 3))
    push through (atMost (v# 3) (valueAt (below (.pvP .here) (v# 4)))) [A, U, B, U, U, U]
      (spent (v# 5) (v# 4) (v# 3))
    push letIn (atMost (v# 2) (valueAt (entry (v# 4) (v# 3)))) [U, B, U, U, U]
      (spent (v# 4) (v# 3) (v# 2))
    refine hidden (atMost (v# 1) (valueAt (entry (v# 3) (v# 2))))
      { past [B, U, U, U] _ with st := spent (v# 3) (v# 2) (v# 1) } rfl rfl ?_
    refine hidden (atMost (v# 0) (valueAt (entry (v# 2) (v# 1))))
      { past [U, U, U] _ with st := spent (v# 2) (v# 1) (v# 0) } rfl rfl ?_
    push letIn (atMost (v# 2) (valueAt (entry (v# 1) (v# 0)))) [U, U] (spent (v# 1) (v# 0) (v# 2))
    push letIn (atMost (v# 1) (valueAt (entry (v# 0) (v# 2)))) [U] (spent (v# 0) (v# 2) (v# 1))
    push letIn (atMost (v# 0) (valueAt (entry (v# 2) (v# 1)))) [] (spent (v# 2) (v# 1) (v# 0))
    exact fun _ _ _ _ _ _ _ h hu => h hu

/-! ## The lemma: a smaller amount -/

local macro "by_core" : tactic => `(tactic| (sol_prove <;> (sol_leaf; sol_close)))

theorem less_core : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v; ∀ uint w;
    v <= allowed[o][s] → w <= v → w <= allowed[o][s] } := by by_core

/-- `lemma canUseLess(o, s, v, w) requires canUse(o, s, v) ∧ w <= v ensures canUse(o, s, w)` -/
def canUseLess : Lemma Permits Four where
  name := "canUseLess"
  requires := .and (can (v# 3) (v# 2) (v# 1)) (.eq (atMost (v# 0) (v# 1)) yes)
  ensures := can (v# 3) (v# 2) (v# 0)
  proved := fun ⟨st, H, hp, (w, v, s, o, _), n, sb, tx⟩ h =>
    less_core ⟨st, H, hp, (), n, sb, tx⟩ o s v w h.1 h.2

/-- `canUse(o, s, v) → w <= v → canUse(o, s, w)` by the lemma, both calls closed. -/
theorem less : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v; ∀ uint w;
    ‹(can (v# 3) (v# 2) (v# 1)).toFml› → w <= v → ‹(can (v# 3) (v# 2) (v# 0)).toFml› } :=
  useLemma canUseLess { args := .vars _ }
    (.pre (.pre (.all (.all (.all (.all .nil (.user "o") .uint) (.user "s") .uint)
      (.user "v") .uint) (.user "w") .uint) _) _) _
    (by intro σ o s v w _ _; exact (Binding.holds_returnsF _ _).2 (Binding.returnsB_binds rfl _))
    (by intro _ _ _ _ _ h hw; exact ⟨h, hw⟩) (by intro _ _ _ _ _ _ _ h; exact h)

/-! ## `permit` establishes the predicate -/

theorem granted_core : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v;
    v <= find(save(storage, allowed[o][s], v), allowed[o][s]) } := by by_core

/-- `[ permit(o, s, v); ] canUse(o, s, v)` -/
theorem permit_grants : Fml.Valid dl![.box]{ ∀ uint o; ∀ uint s; ∀ uint v;
    [ permit(o, s, v); ] ‹(can (v# 2) (v# 1) (v# 0)).toFml› } :=
  fun σ o s v => permitWalk (can (v# 2) (v# 1) (v# 0)) σ o s v (granted_core σ o s v)

/-- `⟨ permit(o, s, v); ⟩ true`: it returns, exhaustion aside. -/
theorem permit_returns : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v;
    ⟨ permit(o, s, v); ⟩ true } := by by_core

/-- `[ permit(o, s, v); ] ∀ w. w <= v → canUse(o, s, w)`: the lemma after the call. -/
theorem permit_grants_less : Fml.Valid dl![.box]{ ∀ uint o; ∀ uint s; ∀ uint v;
    [ permit(o, s, v); ] (∀ uint w; (w <= v → ‹(can (v# 3) (v# 2) (v# 0)).toFml›)) } :=
  fun σ o s v => (holds_modal_iff ..).2 <|
    Modality.afterRunTR_imp ((holds_modal_iff ..).1 (permit_grants σ o s v)) fun τ h w =>
      less (τ.withEnv ()) τ.env.2.2.1 τ.env.2.1 τ.env.1 w h

/-! ## `use` returns exactly where the predicate holds -/

/-- `canUse(o, s, v) → ⟨ use(o, s, v); ⟩ true` -/
theorem use_returns : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v;
    ‹(can (v# 2) (v# 1) (v# 0)).toFml› → ⟨ use(o, s, v); ⟩ true } := by
  have h : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v;
      v <= allowed[o][s] → ⟨ use(o, s, v); ⟩ true } := by
    by_core
  exact h

/-- `¬ canUse(o, s, v) → [ use(o, s, v); ] false` -/
theorem use_rejects : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v;
    ¬ ‹(can (v# 2) (v# 1) (v# 0)).toFml› → [ use(o, s, v); ] false } := by
  have h : Fml.Valid dl!{ ∀ uint o; ∀ uint s; ∀ uint v;
      ¬ (v <= allowed[o][s]) → [ use(o, s, v); ] false } := by
    by_core
  exact h

def useCall : Fml Permits [] := dl!{ ∀ uint o; ∀ uint s; ∀ uint v; [ use(o, s, v); ] true }

/-- `requires canUse(o, s, v)`, a revert otherwise; nothing said of the result. -/
theorem use_total : TotalSpec (call_part% 1 useCall) (call_part% 2 useCall)
    (can (v# 2) (v# 1) (v# 0)).toFml .tt .tt := by
  refine TotalSpec.ofValid' (args := call_part% 0 useCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- **The run of `use`'s body from the arguments `o`, `s`, `v` ends in a state exactly where
`canUse(o, s, v)` holds.**  `⟨ … ⟩ true` alone also accepts a run out of gas; there is none here. -/
theorem use_returns_iff (σ : State Permits Three) :
    (∃ o, Prog.run σ (call_part% 2 useCall) = .ok o) ↔
      holds σ (can (v# 2) (v# 1) (v# 0)).toFml := by
  refine ⟨fun ⟨o, ho⟩ => Classical.byContradiction fun hn => ?_, fun h => ?_⟩
  · obtain ⟨e, he, _⟩ := use_total.revert σ hn
    cases ho.symm.trans he
  · have hd := use_total.normal σ h
    have hr := Prog.run_revertOnly (call_part% 2 useCall) rfl σ
    revert hd hr
    show Modality.afterRunTR _ _ ((Prog.run σ (call_part% 2 useCall)).map _) → _
    cases Prog.run σ (call_part% 2 useCall) with
    | ok o => exact fun _ _ => ⟨o, rfl⟩
    | error e => exact fun hd hr => by cases hr e rfl; cases hd.1

/-! ## Every other pair is kept -/

/-- `canUse(p, q, w)` in the scope of `p, q, w, o, s, v` -/
abbrev kept : Form Permits Six := can (v# 5) (v# 4) (v# 3)

theorem permit_row : Fml.Valid dl!{ ∀ uint p; ∀ uint q; ∀ uint w; ∀ uint o; ∀ uint s; ∀ uint v;
    p != o → w <= allowed[p][q] →
      w <= find(save(storage, allowed[o][s], v), allowed[p][q]) } := by by_core

theorem permit_column : Fml.Valid dl!{ ∀ uint p; ∀ uint q; ∀ uint w; ∀ uint o; ∀ uint s; ∀ uint v;
    q != s → w <= allowed[p][q] →
      w <= find(save(storage, allowed[o][s], v), allowed[p][q]) } := by by_core

theorem use_row : Fml.Valid dl!{ ∀ uint p; ∀ uint q; ∀ uint w; ∀ uint o; ∀ uint s; ∀ uint v;
    p != o → w <= allowed[p][q] → v <= allowed[o][s] →
      w <= find(save(storage, allowed[o][s], allowed[o][s] - v), allowed[p][q]) } := by by_core

theorem use_column : Fml.Valid dl!{ ∀ uint p; ∀ uint q; ∀ uint w; ∀ uint o; ∀ uint s; ∀ uint v;
    q != s → w <= allowed[p][q] → v <= allowed[o][s] →
      w <= find(save(storage, allowed[o][s], allowed[o][s] - v), allowed[p][q]) } := by by_core

/-- `(p != o ∨ q != s) → canUse(p, q, w) → [ permit(o, s, v); ] canUse(p, q, w)` -/
theorem permit_keeps : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    (p != o ∨ q != s) → ‹kept.toFml› → [ permit(o, s, v); ] ‹kept.toFml› } :=
  fun σ p q w o s v hd hc => permitWalk₆ kept σ p q w o s v <|
    Classical.byContradiction fun hn => hd
      ⟨fun h => hn (permit_row σ p q w o s v h hc), fun h => hn (permit_column σ p q w o s v h hc)⟩

/-- Only `o` differs. -/
theorem permit_keeps_other_owner : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    (p != o ∧ q == s) → ‹kept.toFml› → [ permit(o, s, v); ] ‹kept.toFml› } :=
  fun σ p q w o s v hd => permit_keeps σ p q w o s v fun h => h.1 hd.1

/-- Only `s` differs. -/
theorem permit_keeps_other_spender : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    (p == o ∧ q != s) → ‹kept.toFml› → [ permit(o, s, v); ] ‹kept.toFml› } :=
  fun σ p q w o s v hd => permit_keeps σ p q w o s v fun h => h.2 hd.2

/-- `(p != o ∨ q != s) → canUse(p, q, w) → [ use(o, s, v); ] canUse(p, q, w)` -/
theorem use_keeps : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    (p != o ∨ q != s) → ‹kept.toFml› → [ use(o, s, v); ] ‹kept.toFml› } :=
  fun σ p q w o s v hd hc => useWalk₆ kept σ p q w o s v fun hu =>
    Classical.byContradiction fun hn => hd
      ⟨fun h => hn (use_row σ p q w o s v h hc hu), fun h => hn (use_column σ p q w o s v h hc hu)⟩

/-- Only `o` differs. -/
theorem use_keeps_other_owner : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    (p != o ∧ q == s) → ‹kept.toFml› → [ use(o, s, v); ] ‹kept.toFml› } :=
  fun σ p q w o s v hd => use_keeps σ p q w o s v fun h => h.1 hd.1

/-- Only `s` differs. -/
theorem use_keeps_other_spender : Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    (p == o ∧ q != s) → ‹kept.toFml› → [ use(o, s, v); ] ‹kept.toFml› } :=
  fun σ p q w o s v hd => use_keeps σ p q w o s v fun h => h.2 hd.2

/-! ## Control: the same pair is not kept -/

/-- A valid box equation at `σ` is the Boolean check of the run from `σ`. -/
theorem check_of_box {P : Prog Permits Γ Δ} {κ : Frames Permits Δ Θ} {p : PrimTy}
    {a b : Tm Permits Θ (.val p)} {σ : State Permits Γ} (h : holds σ (.modal .box P κ (.eq a b))) :
    (match Prog.runFrames σ P κ with
      | .ok τ => decide (a.denote τ = b.denote τ)
      | .error _ => true) = true := by
  have h := h.1
  revert h
  cases Prog.runFrames σ P κ with
  | ok τ => exact fun h => decide_eq_true h
  | error => exact fun _ => rfl

abbrev num (k : Nat) (h : PrimTy.uint.inRange k = true := by decide) : PrimTy.uint.Denote := ⟨k, h⟩
abbrev lit (k : Nat) (h : PrimTy.uint.inRange k = true := by decide) : Tm Permits [] (.val .uint) :=
  .app0 (.lit ⟨k, h⟩)

/-- The initial state with `allowed[1][2] = 5`. -/
def five : State Permits [] := { State.init Permits with
  storage := ((saved (entry (lit 1) (lit 2)) (lit 5)).eval (State.init Permits)).get
    (by decide +kernel) }

/-- **Control**: for the same pair the claim of `use_keeps` is false.  At `five`,
`canUse(1, 2, 5)` holds, `use(1, 2, 5)` returns, and `canUse(1, 2, 5)` fails after it. -/
theorem use_same_pair_fails : ¬ Fml.Valid dl![.box]{ ∀ uint p; ∀ uint q; ∀ uint w;
    ∀ uint o; ∀ uint s; ∀ uint v;
    (p == o ∧ q == s) → ‹kept.toFml› → [ use(o, s, v); ] ‹kept.toFml› } := by
  intro h
  refine absurd (check_of_box (h five (num 1) (num 2) (num 5) (num 1) (num 2) (num 5) ⟨rfl, rfl⟩ ?_))
    (by decide +kernel)
  show (atMost (lit 5) (valueAt (entry (lit 1) (lit 2)))).denote five =
    (yes (Γ := [])).denote five
  decide +kernel

/-- info: 'Solidity.Examples.SpecPredicates.Permits.less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms less
/-- info: 'Solidity.Examples.SpecPredicates.Permits.permit_grants_less' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms permit_grants_less
/-- info: 'Solidity.Examples.SpecPredicates.Permits.permit_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms permit_returns
/-- info: 'Solidity.Examples.SpecPredicates.Permits.use_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms use_returns
/-- info: 'Solidity.Examples.SpecPredicates.Permits.use_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms use_rejects
/-- info: 'Solidity.Examples.SpecPredicates.Permits.use_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms use_returns_iff
/-- info: 'Solidity.Examples.SpecPredicates.Permits.permit_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms permit_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Permits.use_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms use_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Permits.use_same_pair_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms use_same_pair_fails

end Solidity.Examples.SpecPredicates.Permits
