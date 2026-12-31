import Solidity.Calculus.Closers
import Solidity.Calculus.SpecPredicates.Print
import Solidity.Calculus.SpecPredicates.TotalUpdates
import Solidity.Tools.Counterexample

/-!
# A predicate that quantifies over a mapping

```
predicate limited() { forall uint i; used[i] <= limit }
predicate room(uint k, uint v) { used[k] + v <= limit }
```

The syntax takes the quantified body as it is (the `example`s after the
definitions).

* `resetRuns`, `raiseRuns`, `useRuns`: a function's box for an arbitrary
  predicate `G`, so the program runs with the postcondition closed.
* `limitedRaise`, `limitedUse`, `limitedReset`: `limited` where `limit` is at
  least as large, and after the writes of `use` and `reset`.
* `use_keeps`, `reset_keeps`, `raise_keeps`: each function keeps `limited`
  whenever it returns.  `use_checks`: `use(k, v)` does not return without
  `room(k, v)`.
* `entry_bounded`: `limited` alone bounds any one entry.
* `lower_breaks`, `lower_not_kept`: a function that does not keep `limited`,
  at an explicit state.

What is unfolded, and where:

* `limited`: in `entryBound`, `limitedRaise`, `limitedUse`, `limitedReset` and
  `full_limited`;
* `room`: in `limitedUse`, and in `useRuns`, which folds the `require` into it;
* both: in the two `example`s after the definitions, by `rfl`.

The three `_keeps` theorems, `raiseStep` and `entry_bounded` unfold nothing
themselves.  `not_every_predicate`: none of `use`, `reset` and `raise` keeps
every predicate, so each needs a fact about the body.  The refutations and runs at explicit states
evaluate the core formula.
-/

namespace Solidity.Examples.SpecPredicates.Limited

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred Solidity.Scoped

/-- `lower` is the control: it checks nothing. -/
def Quota : Contract := contract!{
  mapping(uint => uint) used;
  uint limit;
  function use(uint k, uint v) { require(used[k] + v <= limit); used[k] += v; }
  function reset(uint k) { used[k] = 0; }
  function raise(uint v) { limit += v; }
  function lower(uint v) { limit = v; }
}

local instance : InContract := ⟨Quota⟩

variable {Γ Δ Θ : Ctx}

/-! ## The predicates -/

abbrev Uint (Γ : Ctx) := Tm Quota Γ (.val .uint)
abbrev limitAt : Tm Quota Γ (.path .uint) := .app0 (.root "limit" rfl)
/-- The place `used[k]`. -/
abbrev usedAt (k : Uint Γ) : Tm Quota Γ (.path .uint) :=
  .app2 (.at .map) (.app0 (.root "used" (T := .ref (.mapping .uint .uint)) rfl)) k
abbrev limit : Uint Γ := .app2 .find (.app0 .storage) limitAt
abbrev used (k : Uint Γ) : Uint Γ := .app2 .find (.app0 .storage) (usedAt k)

/-- `a <= b`. -/
abbrev le (a b : Uint Γ) : Form Quota Γ := .eq (.app2 (.binop .le rfl) a b) (.app0 (.lit true))

/-- `a + b`, checked. -/
abbrev sum (a b : Uint Γ) : Uint Γ := .app2 (.binop .add rfl) a b

/-- `save(storage, p, a)`. -/
abbrev put (p : Tm Quota Γ (.path .uint)) (a : Uint Γ) : Tm Quota Γ .st :=
  .app3 .save (.app0 .storage) p (.app1 .sval a)

/-- The innermost local and the one outside it. -/
abbrev v₀ : Uint (.val .uint :: Γ) := .pvV .here
abbrev v₁ {t : LTy} : Uint (t :: .val .uint :: Γ) := .pvV (.there .here)

/-- `predicate limited() { forall uint i; used[i] <= limit }` -/
def limited : Pred Quota [] := ⟨"limited", .all (.user "i") .uint (le (used v₀) limit)⟩

/-- `predicate room(uint k, uint v) { used[k] + v <= limit }`, false where
the sum overflows. -/
def room : Pred Quota [.val .uint, .val .uint] := ⟨"room", le (sum (used v₀) v₁) limit⟩

/-- `P()` now, closed. -/
abbrev now (P : Pred Quota []) : Form Quota Γ := dl{ pred P(args![]) }

/-- `P()` in the storage `s`, closed. -/
abbrev after (P : Pred Quota []) (s : Tm Quota Γ .st) : Form Quota Γ :=
  dl{ pred P(args![]) @ s, .net }

/-- `room(k, v)`, closed. -/
abbrev hasRoom (k v : Uint Γ) : Form Quota Γ := dl{ pred room(args![.val k, .val v]) }

/-- The syntax takes the quantified body: the call is the formula written out. -/
example : (now limited : Form Quota []).toFml = cdlIn![]{ ∀ uint i; used[i] <= limit } := rfl

example : (hasRoom v₁ v₀).toFml = cdlIn![uint k, uint v]{ used[k] + v <= limit } := rfl

/-! ## Lemmas -/

/-- `lemma entryBound(uint k) requires limited() ensures used[k] <= limit` -/
def entryBound : Lemma Quota [.val .uint] where
  name := "entryBound"
  requires := now limited
  ensures := le (used v₀) limit
  proved σ h := h σ.env.1

/-- `lemma limitedRaise(uint x) requires limited() && limit <= x` `ensures
limited()` where `limit` is `x`. -/
def limitedRaise : Lemma Quota [.val .uint] where
  name := "limitedRaise"
  requires := .and (now limited) (le limit v₀)
  ensures := after limited (put limitAt v₀)
  proved σ h i :=
    (show ⊨ᶠ dl!{ ∀ uint x; ∀ uint i; used[i] <= limit ∧ limit <= x →
      find(save(storage, limit, x), used[i]) <= find(save(storage, limit, x), limit) } by sol_close)
      { σ with env := () } σ.env.1 i ⟨h.1 i, h.2⟩

/-- `lemma sumLarger(uint x, uint v) requires x == limit + v ensures limit <= x` -/
def sumLarger : Lemma Quota [.val .uint, .val .uint] where
  name := "sumLarger"
  requires := .eq v₀ (sum limit v₁)
  ensures := le limit v₀
  proved σ := (show ⊨ᶠ dl!{ ∀ uint v; ∀ uint x; x == limit + v → limit <= x } by sol_close)
    { σ with env := () } σ.env.2.1 σ.env.1

/-- `lemma limitedUse(uint v, uint k) requires limited() && room(k, v)`
`ensures limited()` where `used[k]` is `used[k] + v`. -/
def limitedUse : Lemma Quota [.val .uint, .val .uint] where
  name := "limitedUse"
  requires := .and (now limited) (hasRoom v₁ v₀)
  ensures := after limited (put (usedAt v₁) (sum (used v₁) v₀))
  proved σ h i := by
    have same : ⊨ᶠ dl!{ ∀ uint k; ∀ uint v; used[k] + v <= limit →
        find(save(storage, used[k], used[k] + v), used[k]) <=
          find(save(storage, used[k], used[k] + v), limit) } := by sol_close
    have other : ⊨ᶠ dl!{ ∀ uint k; ∀ uint v; ∀ uint i;
        used[i] <= limit ∧ used[k] + v <= limit ∧ ¬ i == k →
        find(save(storage, used[k], used[k] + v), used[i]) <=
          find(save(storage, used[k], used[k] + v), limit) } := by sol_close
    by_cases e : i = σ.env.2.1
    · subst e; exact same { σ with env := () } σ.env.2.1 σ.env.1 h.2
    · exact other { σ with env := () } σ.env.2.1 σ.env.1 i
        ⟨h.1 i, h.2, fun hk => e ((holds_eq_of_eval rfl rfl).1 hk)⟩

/-- `lemma limitedReset(uint k) requires limited() ensures limited()` where
`used[k]` is `0`. -/
def limitedReset : Lemma Quota [.val .uint] where
  name := "limitedReset"
  requires := now limited
  ensures := after limited (put (usedAt v₀) (.app0 (.lit ⟨0, rfl⟩)))
  proved σ h i := by
    have same : ⊨ᶠ dl!{ ∀ uint k;
        find(save(storage, used[k], 0), used[k]) <= find(save(storage, used[k], 0), limit) } := by
      sol_close
    have other : ⊨ᶠ dl!{ ∀ uint k; ∀ uint i; used[i] <= limit ∧ ¬ i == k →
        find(save(storage, used[k], 0), used[i]) <= find(save(storage, used[k], 0), limit) } := by
      sol_close
    by_cases e : i = σ.env.1
    · subst e; exact same { σ with env := () } σ.env.1
    · exact other { σ with env := () } σ.env.1 i
        ⟨h i, fun hk => e ((holds_eq_of_eval rfl rfl).1 hk)⟩

/-! ## A walk with the postcondition closed -/

/-- `σ` with `η` says of every specification what `τ` says. -/
def Reads (σ : State Quota Γ) (η : Binding Quota Γ Δ) (τ : State Quota Δ) : Prop :=
  ∀ φ : Form Quota Δ, holds σ (φ.inst η).toFml ↔ holds τ φ.toFml

/-- A state reads as itself. -/
theorem Reads.refl (σ : State Quota Γ) : Reads σ (.id Γ) σ := fun φ => by
  rw [Form.holds_toFml, Form.sem_inst, rd_id, ← Form.holds_toFml]

/-- Readings compose. -/
theorem Reads.comp {σ : State Quota Γ} {η : Binding Quota Γ Δ} {τ : State Quota Δ}
    {κ : Binding Quota Δ Θ} {τ' : State Quota Θ} (r : Reads σ η τ) (s : Reads τ κ τ') :
    Reads σ (κ.comp η) τ' := fun φ => by
  rw [← s φ, ← r (φ.inst κ), Form.holds_toFml, Form.holds_toFml, Form.sem_inst, Form.sem_inst,
    Form.sem_inst, rd_comp]

/-- Past an update of the storage and the locals. -/
theorem Reads.upd {σ : State Quota Γ} {η : Binding Quota Γ Δ} {τ : State Quota Δ}
    (r : Reads σ η τ) {U : Upd Quota Δ Θ} {κ : Binding Quota Δ Θ} {ψ : Fml Quota Θ}
    (hκ : updBinding? U = some κ) (h : ∀ τ', Reads σ (κ.comp η) τ' → holds τ' ψ) :
    holds τ (.upd .box U ψ) :=
  Upd.afterT_intro (fun _ => trivial) fun _ _ hL => h _ (r.comp (holds_updBinding hκ hL))

/-- Past a hidden local, whatever its value. -/
theorem Reads.bind {σ : State Quota Γ} {η : Binding Quota Γ Δ} {τ : State Quota Δ}
    (r : Reads σ η τ) {y : Var} {p : PrimTy} {ψ : Fml Quota (.val p :: Δ)}
    (h : ∀ (v : p.Denote) τ', Reads σ (Binding.comp (Θ := .val p :: Δ)
      { args := .cons (.val (.app0 (.lit v))) (.vars Δ) } η) τ' → holds τ' ψ) :
    holds τ (.bind .box y (.val p) ψ) := fun (v : p.Denote) => by
  refine h v _ (r.comp fun φ => ?_)
  rw [Form.holds_toFml, Form.sem_inst, Form.holds_toFml]
  have : Binding.rd (base τ) (.of τ) (Δ := .val p :: Δ)
      { args := .cons (.val (.app0 (.lit v))) (.vars Δ) } = .of (τ.push (t := .val p) v) := by
    unfold Binding.rd
    rw [rdArgs, rdArgs_vars]
    rfl
  rw [this]
  exact Iff.rfl

/-- For the sum `x` of `limit` and the innermost local, if there is one:
`G()` where `limit` is `x`. -/
abbrev atSum (G : Pred Quota []) : Form Quota (.val .uint :: Γ) :=
  .all (.user "x") .uint (.imp (.eq v₀ (sum limit v₁)) (after G (put limitAt v₀)))

/-- `limit += v;`: where it returns, the sum exists. -/
theorem sum_upd (G : Pred Quota []) {ψ : Fml Quota (.val .uint :: Γ)}
    (hψ : ∀ τ', holds τ' (now G).toFml → holds τ' ψ) (τ : State Quota (.val .uint :: Γ))
    (h : holds τ (atSum G).toFml) :
    holds τ (.upd .box (.snoc .nil (.storage (put limitAt (sum limit v₀)))) ψ) := by
  refine Upd.afterT_intro (fun _ => trivial) fun g τ' hL => ?_
  obtain ⟨st, e, hs, rfl⟩ := lands_frame rfl hL
  obtain ⟨w, hw⟩ : ∃ w, (sum limit v₀).eval τ = some w := by
    refine Option.ne_none_iff_exists'.1 fun hn => ?_
    simp only [put, Tm.eval_app3, Tm.eval_app1, hn, Op1.eval_eq_evalM, Op3.eval_eq_evalM] at hs
    cases hx : (limitAt : Tm Quota (.val .uint :: Γ) _).eval τ <;> rw [hx] at hs <;> cases hs
  let ρ := τ.push (t := .val .uint) w
  have hw' : (sum limit v₁).eval ρ = some w := hw
  have hs' : (put limitAt v₀).eval ρ = some st := by
    rw [← hs]
    simp only [put, Tm.eval_app3, Tm.eval_app1, hw]
    rfl
  have hG : holds ρ (after G (put limitAt v₀)).toFml :=
    h w ((holds_eq_of_eval (a := v₀) (x := w) rfl hw').2 rfl)
  have hB := (G.holds_call (σ := ρ) (θ := ⟨put limitAt v₀, .net, args![]⟩) (n := ρ.net) (e := ())
    ⟨hs', rfl, trivial⟩).1 hG
  exact hψ _ ((G.holds_call (σ := frame τ st τ.net e) (θ := { args := args![] }) (n := τ.net)
    (e := ()) ⟨rfl, rfl, trivial⟩).2 hB)

/-- The updates and hidden locals in front of a closed postcondition. -/
local macro "past" r:ident : tactic => `(tactic| repeat first
  | refine Reads.upd $r (by rfl) fun _ $r => ?_
  | refine Reads.bind $r fun _ _ $r => ?_)

/-- `reset(k)`, for every predicate `G`. -/
theorem resetRuns (G : Pred Quota []) : ⊨ᶠ dl!{ ∀ uint k;
    ‹(after G (put (usedAt v₀) (.app0 (.lit ⟨0, rfl⟩)))).toFml› →
    [ reset(k); ] ‹(now G).toFml› } := by
  apply Proves.fmlValid
  apply allRight
  apply intro
  apply unfold .internalCallExpand
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply unfold .blockEmpty
  apply update .storageIndexWriteMappingSave
  refine .closeHolds (fun σ k h => ?_) ?_
  · have r := Reads.refl (σ.push (t := .val .uint) k)
    past r
    exact (r (now G)).1 h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `raise(v)`, for every predicate `G`: a call that returns did not overflow. -/
theorem raiseRuns (G : Pred Quota []) : ⊨ᶠ dl!{ ∀ uint v;
    ‹(atSum G).toFml› → [ raise(v); ] ‹(now G).toFml› } := by
  apply Proves.fmlValid
  apply allRight
  apply intro
  apply unfold .internalCallExpand
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply unfold .blockEmpty
  apply update .storageRootOpAssign
  refine .closeHolds (fun σ v h => ?_) ?_
  · have r := Reads.refl (σ.push (t := .val .uint) v)
    refine Reads.bind r fun _ _ r => ?_
    refine Reads.upd r (by rfl) fun τ r => ?_
    refine sum_upd G (fun τ' h' => ?_) τ ((r (atSum G)).1 h)
    have r := Reads.refl τ'
    past r
    exact (r (now G)).1 h'
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `use(k, v)`, for every predicate `G`: its `require` is `room(k, v)`,
folded here. -/
theorem useRuns (G : Pred Quota []) : ⊨ᶠ dl!{ ∀ uint k; ∀ uint v;
    ‹(Form.imp (hasRoom v₁ v₀) (after G (put (usedAt v₁) (sum (used v₁) v₀)))).toFml› →
    [ use(k, v); ] ‹(now G).toFml› } := by
  apply Proves.fmlValid
  apply allRight
  apply allRight
  apply intro
  apply unfold .internalCallExpand
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply unfold .blockEmpty
  apply unfold .requireConditionCapture
  apply unfold .localValueDeclInitDrop
  apply unfold .binopUnfoldLeft
  apply unfold .localValueDeclInitDrop
  apply unfold .binopUnfoldLeft
  apply unfold .localValueDeclInitDrop
  apply update .storageIndexReadMappingFind
  apply update .binopAssignment
  apply unfold .binopUnfoldRight
  apply unfold .localValueDeclInitDrop
  apply update .storageRootReadSelect
  apply update .binopAssignment
  apply splitBox .requireSimple
  case els => apply done .revertBox; exact .closeTrue rfl
  apply update .storageIndexMappingOpAssign
  refine .closeHolds (fun σ k v h => ?_) ?_
  · have r := Reads.refl ((σ.push (t := .val .uint) k).push (t := .val .uint) v)
    past r
    intro hg
    have hg := h ((room.holds_unfold _ _).2
      ((r (.eq (p := .bool) (.pvV .here) (.app0 (.lit true)))).2 hg))
    past r
    exact (r (now G)).1 hg
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-! ## Each function keeps `limited` -/

/-- `limited → [ use(k, v); ] limited` -/
theorem use_keeps : ⊨ᶠ dl!{ ∀ uint k; ∀ uint v;
    ‹(now limited).toFml› → [ use(k, v); ] ‹(now limited).toFml› } := fun σ k v h =>
  useRuns limited σ k v fun hr =>
    limitedUse.proved ((σ.push (t := .val .uint) k).push (t := .val .uint) v) ⟨h, hr⟩

/-- `limited → [ reset(k); ] limited` -/
theorem reset_keeps : ⊨ᶠ dl!{ ∀ uint k;
    ‹(now limited).toFml› → [ reset(k); ] ‹(now limited).toFml› } := fun σ k h =>
  resetRuns limited σ k (limitedReset.proved (σ.push (t := .val .uint) k) h)

/-- `limited → ∀ x; x == limit + v → limited` where `limit` is `x`: by
`sumLarger` and `limitedRaise`, each used at a call. -/
theorem raiseStep : ⊨ᶠ dl!{ ∀ uint v; ‹(now limited).toFml› → ∀ uint x; x == limit + v →
    ‹(after limited (put limitAt v₀)).toFml› } := by
  let H : Hyps Quota [] [.val .uint, .val .uint] := .pre (.all (.pre (.all .nil (.user "v") .uint)
    (now limited).toFml) (.user "x") .uint) (Form.eq v₀ (sum limit v₁)).toFml
  refine useLemma sumLarger { args := args![.val v₀, .val v₁] } H _
    (fun _ _ _ _ _ => (Binding.holds_returnsF _ _).2 (Binding.returnsB_binds rfl _))
    (fun _ _ _ _ h => h) ?_
  refine useLemma limitedRaise { args := args![.val v₀] } (.pre H (sumLarger.ensures.inst
    { args := args![.val v₀, .val v₁] }).toFml) _
    (fun _ _ _ _ _ _ => (Binding.holds_returnsF _ _).2 (Binding.returnsB_binds rfl _))
    (fun _ _ h _ _ hx => ⟨h, hx⟩) (fun _ _ _ _ _ _ h => h)

/-- `limited → [ raise(v); ] limited` -/
theorem raise_keeps : ⊨ᶠ dl!{ ∀ uint v;
    ‹(now limited).toFml› → [ raise(v); ] ‹(now limited).toFml› } := fun σ v h =>
  raiseRuns limited σ v (raiseStep σ v h)

/-- `use(k, v)` never returns without room: `useRuns` at `false`. -/
theorem use_checks : ⊨ᶠ dl!{ ∀ uint k; ∀ uint v;
    ¬ ‹(hasRoom v₁ v₀).toFml› → [ use(k, v); ] false } := fun σ k v h =>
  useRuns ⟨"never", .not .tt⟩ σ k v fun hr => absurd hr h

/-- `limited → used[k] <= limit` by `entryBound`, `limited` closed. -/
theorem entry_bounded : ⊨ᶠ dl!{ ∀ uint k; ‹(now limited).toFml› → used[k] <= limit } :=
  useLemma (Γ := [.val .uint]) entryBound { args := args![.val v₀] }
    (.pre (.all .nil (.user "k") .uint) (now limited).toFml) _
    (fun _ _ _ => (Binding.holds_returnsF _ _).2 (Binding.returnsB_binds rfl _))
    (fun _ _ h => h) (fun _ _ _ h => h)

/-! ## Explicit states -/

/-- `used[1] = 5`, every other entry `0`, and `limit = 5`. -/
def full : State Quota [] :=
  State.ofStorage (.cons (.map (.cons (K := .uint) ⟨1, rfl⟩ (.prim (p := .uint) ⟨5, rfl⟩) .nil)
    (.prim (p := .uint) ⟨0, rfl⟩)) (.cons (.prim (p := .uint) ⟨5, rfl⟩) .nil))

local macro "at_state" : tactic =>
  `(tactic| first
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | exact Fml.eval3_ff (dom := Tools.poolDom []) (by decide +kernel))

/-- An entry of `full` other than `used[1]` is `0`. -/
theorem full_other (i : PrimTy.uint.Denote) (h : ¬ i = ⟨1, rfl⟩) :
    (used v₀).eval (full.push (t := .val .uint) i) = some ⟨0, rfl⟩ := by
  have hf : full.storage.find ((SRef.ofRoot (C := Quota) "used"
      (T := .ref (.mapping .uint .uint)) rfl).index .map i) =
      some (.prim (p := .uint) ⟨0, rfl⟩) := by
    simp only [Storage.find, SVal.find_eq_findM, SRef.index, SRef.append, SRef.ofRoot,
      Path.append_nil, Path.append, Path.index_map]
    rw [show SFields.get full.storage _ = SVal.map (.cons (K := .uint) ⟨1, rfl⟩
      (.prim (p := .uint) ⟨5, rfl⟩) .nil) (.prim (p := .uint) ⟨0, rfl⟩) from rfl]
    simp only [SVal.findM, SMap.toList, Semantics.lookupBy, if_neg h]
  simp only [Tm.eval_app2, Op2.eval_eq_evalM, Op2.evalM]
  show (do let v ← full.storage.find ((SRef.ofRoot (C := Quota) "used"
    (T := .ref (.mapping .uint .uint)) rfl).index .map i); some v.view) = _
  rw [hf]; rfl

/-- `limited` holds in `full`, at every key. -/
theorem full_limited : holds full (now limited).toFml := by
  intro i
  by_cases h : i = ⟨1, rfl⟩
  · subst h; show _ = _; decide +kernel
  · refine (holds_eq_of_eval (p := .bool) (x := true) (y := true) ?_ rfl).2 rfl
    show Tm.eval (full.push (t := .val .uint) i) (.app2 (.binop .le rfl) (used v₀) limit) = _
    rw [Tm.eval_app2, full_other i h]
    rfl

/-- **Control**: `lower` does not keep `limited`.  At `full`, where it holds,
`lower(3)` returns with `used[1]` above `limit`. -/
theorem lower_breaks : holds full (now limited).toFml ∧
    holds full dl!{ ⟨ lower(3); ⟩ (used[1] == 5 ∧ limit == 3) } ∧
    ¬ holds full dl!{ [ lower(3); ] ‹(now limited).toFml› } :=
  ⟨full_limited, by at_state, by at_state⟩

/-- So `limited → [ lower(v); ] limited` is not valid. -/
theorem lower_not_kept : ¬ (⊨ᶠ dl!{ ∀ uint v;
    ‹(now limited).toFml› → [ lower(v); ] ‹(now limited).toFml› }) := fun h =>
  absurd (h full ⟨3, rfl⟩ full_limited) (by at_state)

/-- The boxes above are not empty: from `full` each function returns, and
`use(1, 1)`, one above the limit, does not. -/
example : holds full dl!{ ⟨ use(2, 4); ⟩ used[2] == 4 } ∧
    holds full dl!{ ⟨ reset(1); ⟩ used[1] == 0 } ∧ holds full dl!{ ⟨ raise(3); ⟩ limit == 8 } ∧
    ¬ holds full dl!{ ⟨ use(1, 1); ⟩ true } :=
  ⟨by at_state, by at_state, by at_state, by at_state⟩

/-- `predicate asFull() { used[1] == 5 && used[2] == 0 && limit == 5 }` -/
def asFull : Pred Quota [] :=
  let lit (n : PrimTy.uint.Denote) : Uint [] := .app0 (.lit n)
  ⟨"asFull", .and (.eq (used (lit ⟨1, rfl⟩)) (lit ⟨5, rfl⟩))
    (.and (.eq (used (lit ⟨2, rfl⟩)) (lit ⟨0, rfl⟩)) (.eq limit (lit ⟨5, rfl⟩)))⟩

/-- None of `reset`, `raise` and `use` keeps every predicate: `asFull` holds in `full` and not after
`reset(1)`, `raise(1)` or `use(2, 1)`. -/
theorem not_every_predicate : holds full (now asFull).toFml ∧
    ¬ holds full dl!{ [ reset(1); ] ‹(now asFull).toFml› } ∧
    ¬ holds full dl!{ [ raise(1); ] ‹(now asFull).toFml› } ∧
    ¬ holds full dl!{ [ use(2, 1); ] ‹(now asFull).toFml› } :=
  ⟨by at_state, by at_state, by at_state, by at_state⟩

/-- info: 'Solidity.Examples.SpecPredicates.Limited.use_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms use_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Limited.reset_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reset_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Limited.raise_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raise_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Limited.use_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms use_checks
/-- info: 'Solidity.Examples.SpecPredicates.Limited.entry_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry_bounded
/-- info: 'Solidity.Examples.SpecPredicates.Limited.lower_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lower_breaks
/-- info: 'Solidity.Examples.SpecPredicates.Limited.lower_not_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lower_not_kept
/-- info: 'Solidity.Examples.SpecPredicates.Limited.not_every_predicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms not_every_predicate

end Solidity.Examples.SpecPredicates.Limited
