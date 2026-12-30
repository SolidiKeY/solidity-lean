import Solidity.Calculus.Closers
import Solidity.Calculus.SpecPredicates.Print
import Solidity.Calculus.SpecPredicates.TotalUpdates
import Solidity.Tools.Counterexample

/-!
# A predicate built from two others, and a chain of lemmas

```
predicate between(uint x) { low <= x && x <= high }
predicate ordered()       { low <= high }
predicate good()          { between(cur) && ordered() }
```

* `centreRuns`, `setCurRuns`, `widenRuns`: a function's box for an arbitrary
  predicate `G`, so the program runs with `G` closed.
* `betweenOrdered`, `goodOrdered`: `between(x)` gives `ordered`, and `good`
  gives it by that lemma.
* `setCur_keeps`, `widen_keeps`, `centre_keeps`: each function keeps `good`
  whenever it returns; `centre_needs_ordered`: `centre` from `ordered` alone.
* `setHigh_breaks`: a function that does not keep `good`, at an explicit state.

What is unfolded, and where:

* `between`: in `betweenOrdered`, `betweenLow`, `betweenSet`, `betweenRaise`,
  and in `setCurRuns`, which folds its two `require`s into it;
* `ordered`: in `betweenOrdered`, `betweenLow`, `orderedSet`, `orderedRaise`;
* `good`: one step in `goodOrdered`, `goodSet`, `goodRaise` and the `example`
  after its definition, the calls in its body closed;
* all three: in `good_iff`.

`setCur_keeps`, `widen_keeps`, `centre_keeps` and `centre_needs_ordered`
unfold nothing themselves, nor do `centreRuns` and `widenRuns`.  The refutations and
runs at explicit states evaluate the core formula.
-/

namespace Solidity.Examples.SpecPredicates.Layered

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred Solidity.Scoped

/-- `setHigh` is the control: it checks nothing. -/
def Dial : Contract := contract!{
  uint low;
  uint high;
  uint cur;
  function setCur(uint v) { require(low <= v); require(v <= high); cur = v; }
  function widen(uint v) { high += v; }
  function centre() { cur = low; }
  function setHigh(uint v) { high = v; }
}

local instance : InContract := ⟨Dial⟩

variable {Γ Δ : Ctx}

/-! ## The predicates -/

abbrev Uint (Γ : Ctx) := Tm Dial Γ (.val .uint)
abbrev lowAt : Tm Dial Γ (.path .uint) := .app0 (.root "low" rfl)
abbrev highAt : Tm Dial Γ (.path .uint) := .app0 (.root "high" rfl)
abbrev curAt : Tm Dial Γ (.path .uint) := .app0 (.root "cur" rfl)
def low : Uint Γ := .app2 .find (.app0 .storage) lowAt
def high : Uint Γ := .app2 .find (.app0 .storage) highAt
def cur : Uint Γ := .app2 .find (.app0 .storage) curAt

/-- The parameter `x`. -/
abbrev x : Uint [.val .uint] := .pvV .here

/-- `a <= b`. -/
def le (a b : Uint Γ) : Form Dial Γ := .eq (.app2 (.binop .le rfl) a b) (.app0 (.lit true))

/-- `a + b`, checked. -/
def sum (a b : Uint Γ) : Uint Γ := .app2 (.binop .add rfl) a b

/-- `predicate between(uint x) { low <= x && x <= high }` -/
def between : Pred Dial [.val .uint] := ⟨"between", .and (le low x) (le x high)⟩

/-- `predicate ordered() { low <= high }` -/
def ordered : Pred Dial [] := ⟨"ordered", le low high⟩

/-- `between(a)`, closed. -/
abbrev isBetween (a : Uint Γ) : Form Dial Γ := dl{ pred between(args![.val a]) }

/-- `P()` now, closed. -/
abbrev now (P : Pred Dial []) : Form Dial Γ := dl{ pred P(args![]) }

/-- `predicate good() { between(cur) && ordered() }` -/
def good : Pred Dial [] := ⟨"good", .and (isBetween cur) (now ordered)⟩

/-- `P()` in the storage `s`, closed. -/
abbrev after (P : Pred Dial []) (s : Tm Dial Γ .st) : Form Dial Γ := dl{ pred P(args![]) @ s, .net }

/-- `save(storage, p, a)`. -/
def put (p : Tm Dial Γ (.path .uint)) (a : Uint Γ) : Tm Dial Γ .st :=
  .app3 .save (.app0 .storage) p (.app1 .sval a)

/-- A predicate may call others: `good` unfolds one step to its two calls,
closed. -/
example : good.unfold (Γ := Γ) { args := args![] } = .and (isBetween cur) (now ordered) := rfl

/-- `good` is the conjunction written out. -/
theorem good_iff (σ : State Dial []) : holds σ (now good).toFml ↔
    holds σ dl!{ (low <= cur ∧ cur <= high) ∧ low <= high } := good.holds_unfold _ σ

/-! ## Lemmas -/

/-- A lemma over `uint x` from its closed formula. -/
theorem ofValid {R E : Form Dial [.val .uint]}
    (h : Fml.Valid (.all (.user "x") .uint (.imp R.toFml E.toFml))) (σ : State Dial [.val .uint]) :
    holds σ R.toFml → holds σ E.toFml :=
  h { σ with env := () } σ.env.1

/-- A state variable as the argument `x` returns. -/
theorem returns (a : Uint []) (h : tmReturnsB a = true) (σ : State Dial []) :
    holds σ (Binding.returnsF { args := args![.val a] }) :=
  (Binding.holds_returnsF _ σ).2 <| by
    obtain ⟨v, hv, -⟩ := tmReturnsB_eval σ a h
    exact ⟨_, _, (v, ()), rfl, rfl, hv, trivial⟩

/-- `lemma betweenOrdered(uint x) requires between(x) ensures ordered()` -/
def betweenOrdered : Lemma Dial [.val .uint] where
  name := "betweenOrdered"
  requires := isBetween x
  ensures := now ordered
  proved := ofValid (show Fml.Valid dl!{ ∀ uint x; low <= x ∧ x <= high → low <= high } by sol_close)

/-- `lemma goodOrdered() requires good() ensures ordered()`: by
`betweenOrdered` at `cur`, after one unfolding of `good`. -/
def goodOrdered : Lemma Dial [] where
  name := "goodOrdered"
  requires := now good
  ensures := now ordered
  proved := useLemma (Γ := []) betweenOrdered { args := args![.val cur] }
    (.pre .nil (now good).toFml) (now ordered).toFml (fun σ _ => returns cur rfl σ)
    (fun σ h => ((good.holds_unfold _ σ).1 h).1) (fun _ _ h => h)

/-- `lemma betweenLow() requires ordered() ensures between(low)` -/
def betweenLow : Lemma Dial [] where
  name := "betweenLow"
  requires := now ordered
  ensures := isBetween low
  proved := show Fml.Valid dl!{ low <= high → low <= low ∧ low <= high } by sol_close

/-- `ordered()` does not read `cur`. -/
def orderedSet : Lemma Dial [.val .uint] where
  name := "orderedSet"
  requires := now ordered
  ensures := after ordered (put curAt x)
  proved := ofValid (show Fml.Valid dl!{ ∀ uint x; low <= high →
    find(save(storage, cur, x), low) <= find(save(storage, cur, x), high) } by sol_close)

/-- `between(x)` gives `between(cur)` where `cur` is `x`. -/
def betweenSet : Lemma Dial [.val .uint] where
  name := "betweenSet"
  requires := isBetween x
  ensures := (isBetween cur).inst ⟨put curAt x, .net, args![.val x]⟩
  proved := ofValid (show Fml.Valid dl!{ ∀ uint x; low <= x ∧ x <= high →
    find(save(storage, cur, x), low) <= find(save(storage, cur, x), cur) ∧
    find(save(storage, cur, x), cur) <= find(save(storage, cur, x), high) } by sol_close)

/-- `between(x)` gives `good()` where `cur` is `x`, by
`betweenSet`, `orderedSet` and `betweenOrdered`, with `between` and `ordered`
closed. -/
def goodSet : Lemma Dial [.val .uint] where
  name := "goodSet"
  requires := isBetween x
  ensures := after good (put curAt x)
  proved σ h := (good.holds_unfold _ σ).2
    ⟨betweenSet.proved σ h, orderedSet.proved σ (betweenOrdered.proved σ h)⟩

/-- `save(storage, high, high + x)`. -/
abbrev raised : Tm Dial [.val .uint] .st := put highAt (sum high x)

/-- `between(cur)` stays where `high` is raised. -/
def betweenRaise : Lemma Dial [.val .uint] where
  name := "betweenRaise"
  requires := .and (isBetween cur) (le high (sum high x))
  ensures := (isBetween cur).inst ⟨raised, .net, args![.val x]⟩
  proved := ofValid (show Fml.Valid dl!{ ∀ uint x; (low <= cur ∧ cur <= high) ∧ high <= high + x →
    find(save(storage, high, high + x), low) <= find(save(storage, high, high + x), cur) ∧
    find(save(storage, high, high + x), cur) <= find(save(storage, high, high + x), high) }
    by sol_close)

/-- `ordered()` stays where `high` is raised. -/
def orderedRaise : Lemma Dial [.val .uint] where
  name := "orderedRaise"
  requires := .and (now ordered) (le high (sum high x))
  ensures := after ordered raised
  proved := ofValid (show Fml.Valid dl!{ ∀ uint x; low <= high ∧ high <= high + x →
    find(save(storage, high, high + x), low) <= find(save(storage, high, high + x), high) }
    by sol_close)

/-- `good()` stays where `high` is raised, `between` and `ordered` closed. -/
def goodRaise : Lemma Dial [.val .uint] where
  name := "goodRaise"
  requires := .and (now good) (le high (sum high x))
  ensures := after good raised
  proved σ h :=
    have hg := (good.holds_unfold _ σ).1 h.1
    (good.holds_unfold _ σ).2
      ⟨betweenRaise.proved σ ⟨hg.1, h.2⟩, orderedRaise.proved σ ⟨hg.2, h.2⟩⟩

/-! ## Leaves with a closed predicate

What a walk leaves is a stack of updates, guards and hidden binders in front of
the closed postcondition.  Each lemma takes one of them into the
specification `φ` in front of which it stands. -/

/-- An update of the storage and the locals (`applyOnPred`). -/
theorem under {U : Upd Dial Γ Δ} {η : Binding Dial Γ Δ} (hη : updBinding? U = some η)
    {φ : Form Dial Δ} {ψ : Fml Dial Δ} (hψ : ∀ τ, holds τ φ.toFml → holds τ ψ)
    (σ : State Dial Γ) (h : holds σ (φ.inst η).toFml) : holds σ (.upd .box U ψ) :=
  holds_upd_mono hψ σ (applyOnPred hη φ σ h)

theorem holds_eqForm {p : PrimTy} (a b : Tm Dial Γ (.val p)) (σ : State Dial Γ) :
    holds σ (Form.eq a b).toFml ↔ holds σ (.eq a b) := by
  rw [Form.holds_toFml, holds_eq]
  show (rd _ _ a).2 = (rd _ _ b).2 ↔ _
  rw [rd_of σ a, rd_of σ b]

/-- A guard a `require` assumed. -/
theorem guarded {b : Tm Dial Γ (.val .bool)} {φ : Form Dial Γ} {ψ : Fml Dial Γ}
    (hψ : ∀ τ, holds τ φ.toFml → holds τ ψ) (σ : State Dial Γ)
    (h : holds σ (Form.imp (.eq b (.app0 (.lit true))) φ).toFml) :
    holds σ (.imp (.eq b (.app0 (.lit true))) ψ) :=
  fun hb => hψ σ (h ((holds_eqForm _ _ σ).2 hb))

/-- The locals of `Γ` read past one more. -/
def past (Γ : Ctx) (t : LTy) : Binding Dial (t :: Γ) Γ :=
  { args := (ArgList.vars Γ).map (Arg.wk (.drop .refl)) }

/-- A hidden binder, which `φ` does not name. -/
theorem binder {t : LTy} {m : Modality} {y : Var} (φ : Form Dial Γ) {φ' : Form Dial (t :: Γ)}
    {ψ : Fml Dial (t :: Γ)} (hψ : ∀ τ, holds τ φ'.toFml → holds τ ψ) (e : φ.inst (past Γ t) = φ')
    (σ : State Dial Γ) (h : holds σ φ.toFml) : holds σ (.bind m y t ψ) := by
  intro v
  refine hψ _ (e ▸ ?_)
  rw [Form.holds_toFml, Form.sem_inst]
  have : (past Γ t).rd (base (σ.push v)) (.of (σ.push v)) = Reading.of σ := by
    have w := rdArgs_wk (b := base σ) (Reading.of σ) (rdLocal t v) (.vars Γ)
    rw [rdArgs_vars] at w
    exact congrArg (SpecPred.Reading.mk _ _) w
  rw [this]
  exact (φ.holds_toFml σ).1 h

/-- `under` at `high += a;`: where it returns, the sum did not overflow. -/
theorem under_sum {a : Uint Γ} {η : Binding Dial Γ Γ}
    (hη : updBinding? (.snoc .nil (.storage (put highAt (sum high a)))) = some η)
    {φ : Form Dial Γ} {ψ : Fml Dial Γ} (hψ : ∀ τ, holds τ φ.toFml → holds τ ψ) (σ : State Dial Γ)
    (h : holds σ (Form.imp (le high (sum high a)) (φ.inst η)).toFml) :
    holds σ (.upd .box (.snoc .nil (.storage (put highAt (sum high a)))) ψ) := by
  refine Upd.afterT_intro (fun _ => trivial) fun g τ hL => ?_
  refine hψ τ ((holds_updBinding hη hL φ).1 (h ?_))
  obtain ⟨st, hs, -⟩ := glob_of_stOf σ _ rfl hL.1
  obtain ⟨w, hw⟩ : ∃ w, (sum high a).eval σ = some w := by
    refine Option.ne_none_iff_exists'.1 fun hn => ?_
    simp only [put, Tm.eval_app3, Tm.eval_app1, hn, Op1.eval_eq_evalM, Op3.eval_eq_evalM] at hs
    cases hx : (highAt : Tm Dial Γ _).eval σ <;> rw [hx] at hs <;> cases hs
  have hw' := hw
  simp only [sum, Tm.eval_app2, Op2.eval_eq_evalM, Op2.evalM] at hw'
  obtain ⟨u, hu, hw'⟩ := Option.bind_eq_some_iff.1 hw'
  obtain ⟨d, hd, hw'⟩ := Option.bind_eq_some_iff.1 (show (a.eval σ).bind _ = some w from hw')
  have hle : u.val ≤ w.val := by
    have hz : w.val = u.val + d.val := Decide.evalT_add hw'
    have hd : 0 ≤ d.val := (PrimTy.ival_mem d).1
    omega
  refine (holds_eqForm _ _ σ).2 ((holds_eq_of_eval (p := .bool) (y := true) ?_ rfl).2 rfl)
  simp only [Tm.eval_app2, Op2.eval_eq_evalM, Op2.evalM, hu, hw]
  exact congrArg some (decide_eq_true hle)

/-! ## The functions, for any predicate -/

/-- `centre()`: `G` in the storage written gives `G` after the call. -/
theorem centreRuns (G : Pred Dial []) : ⊨ᶠ dl!{
    ‹(after G (put curAt low)).toFml› → [ centre(); ] ‹(now G).toFml› } := by
  apply Proves.fmlValid
  apply intro
  apply unfold .internalCallExpand
  apply unfold .blockEmpty
  apply unfold .storageRootWriteValueRhsCapture
  apply unfold .localValueDeclInitDrop
  apply update .storageRootReadSelect
  apply update .storageRootWriteStore
  refine .closeHolds (fun σ h => ?_) ?_
  · apply binder (after G (put curAt low))
    · repeat apply under rfl
      exact fun _ (h : holds _ (now G).toFml) => h
    · rfl
    · exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `setCur(v)`: the two `require`s are `between(v)`, folded here. -/
theorem setCurRuns (G : Pred Dial []) : ⊨ᶠ dl!{ ∀ uint v;
    ‹(Form.imp (isBetween x) (after G (put curAt x))).toFml› →
    [ setCur(v); ] ‹(now G).toFml› } := by
  apply Proves.fmlValid
  apply allRight
  apply intro
  apply unfold .internalCallExpand
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply unfold .blockEmpty
  apply unfold .requireConditionCapture
  apply unfold .localValueDeclInitDrop
  apply unfold .binopUnfoldLeft
  apply unfold .localValueDeclInitDrop
  apply update .storageRootReadSelect
  apply update .binopAssignment
  apply splitBox .requireSimple
  case els => apply done .revertBox; exact .closeTrue rfl
  apply unfold .requireConditionCapture
  apply unfold .localValueDeclInitDrop
  apply unfold .binopUnfoldRight
  apply unfold .localValueDeclInitDrop
  apply update .storageRootReadSelect
  apply update .binopAssignment
  apply splitBox .requireSimple
  case els => apply done .revertBox; exact .closeTrue rfl
  apply update .storageRootWriteStore
  let upper {Γ : Ctx} (a : Uint Γ) : Form Dial Γ := .imp (le a high) (after G (put curAt a))
  let both {Γ : Ctx} (a : Uint Γ) : Form Dial Γ := .imp (le low a) (upper a)
  refine .closeHolds (fun σ v h => ?_) ?_
  · apply binder (both x)
    · apply under rfl
      apply binder (both (.pvV .here))
      · apply binder (both (.pvV (.there .here)))
        · repeat first | apply under rfl | apply guarded
          apply binder (upper (.pvV .here))
          · apply binder (upper (.pvV (.there .here)))
            · repeat first | apply under rfl | apply guarded
              exact fun _ (h : holds _ (now G).toFml) => h
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
    · exact fun g₁ g₂ => h ((between.holds_unfold _ _).2 ⟨g₁, g₂⟩)
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-- `widen(v)`: a call that returns did not overflow. -/
theorem widenRuns (G : Pred Dial []) : ⊨ᶠ dl!{ ∀ uint v;
    ‹(Form.imp (le high (sum high x)) (after G raised)).toFml› →
    [ widen(v); ] ‹(now G).toFml› } := by
  apply Proves.fmlValid
  apply allRight
  apply intro
  apply unfold .internalCallExpand
  apply unfold .localValueDeclInitDrop
  apply update .localValueAssign
  apply unfold .blockEmpty
  apply update .storageRootOpAssign
  refine .closeHolds (fun σ v h => ?_) ?_
  · apply binder (.imp (le high (sum high x)) (after G raised))
    · apply under rfl
      apply under_sum rfl
      repeat apply under rfl
      exact fun _ (h : holds _ (now G).toFml) => h
    · rfl
    · exact h
  · exact Bool.and_eq_true_iff.2 ⟨Form.toFml_modalFree _, Form.toFml_modalFree _⟩

/-! ## Each function keeps `good` -/

/-- `good → [ setCur(v); ] good`.  The premise is not used: the bounds
`setCur` checks give `good` from any state. -/
theorem setCur_keeps : ⊨ᶠ dl!{ ∀ uint v;
    ‹(now good).toFml› → [ setCur(v); ] ‹(now good).toFml› } :=
  fun σ v _ => setCurRuns good σ v (goodSet.proved (σ.push (t := .val .uint) v))

/-- `good → [ widen(v); ] good`. -/
theorem widen_keeps : ⊨ᶠ dl!{ ∀ uint v;
    ‹(now good).toFml› → [ widen(v); ] ‹(now good).toFml› } :=
  fun σ v h => widenRuns good σ v fun hv => goodRaise.proved (σ.push (t := .val .uint) v) ⟨h, hv⟩

/-- **`centre` needs only `ordered`**: `ordered → [ centre(); ] good`, by
`goodSet` at `low`. -/
theorem centre_needs_ordered : ⊨ᶠ dl!{
    ‹(now ordered).toFml› → [ centre(); ] ‹(now good).toFml› } :=
  useLemma (Γ := []) goodSet { args := args![.val low] } (.pre .nil (now ordered).toFml) _
    (fun σ _ => returns low rfl σ) betweenLow.proved (fun σ _ => centreRuns good σ)

/-- `good → [ centre(); ] good`, by the lemma `goodOrdered` used at the call,
`good` and `ordered` closed. -/
theorem centre_keeps : ⊨ᶠ dl!{ ‹(now good).toFml› → [ centre(); ] ‹(now good).toFml› } :=
  useLemma (Γ := []) goodOrdered { args := args![] } (.pre .nil (now good).toFml) _
    (fun σ _ => (Binding.holds_returnsF _ σ).2 (Binding.returnsB_binds rfl σ))
    (fun _ h => h) (fun σ _ => centre_needs_ordered σ)

/-! ## Explicit states -/

/-- `low`, `high` and `cur`. -/
def dial (l h c : PrimTy.uint.Denote) : State Dial [] :=
  State.ofStorage (.cons (.prim l) (.cons (.prim h) (.cons (.prim c) .nil)))

local macro "at_state" : tactic =>
  `(tactic| first
    | exact Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel)
    | exact Fml.eval3_ff (dom := Tools.poolDom []) (by decide +kernel))

/-- `ordered` is less than `good`: at `low = 2`, `high = 5`, `cur = 9` it holds,
`good` does not, and `centre` returns with `good`. -/
theorem ordered_not_good : let σ := dial ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨9, rfl⟩
    holds σ (now ordered).toFml ∧ ¬ holds σ (now good).toFml ∧
      holds σ dl!{ ⟨ centre(); ⟩ ‹(now good).toFml› } :=
  ⟨by at_state, by at_state, by at_state⟩

/-- `centre` does need `ordered`: `[ centre(); ] good` fails at `low = 5`,
`high = 2`, `cur = 3`. -/
theorem centre_unordered :
    ¬ holds (dial ⟨5, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩) dl!{ [ centre(); ] ‹(now good).toFml› } := by at_state

/-- **Control**: `setHigh` does not keep `good`.  At `low = 2`, `high = 5`,
`cur = 4`, where `good` holds, `setHigh(3)` returns with `cur` above `high`. -/
theorem setHigh_breaks : let σ := dial ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨4, rfl⟩
    holds σ (now good).toFml ∧ holds σ dl!{ ⟨ setHigh(3); ⟩ high == 3 ∧ cur == 4 } ∧
      ¬ holds σ dl!{ [ setHigh(3); ] ‹(now good).toFml› } :=
  ⟨by at_state, by at_state, by at_state⟩

/-- So `good → [ setHigh(v); ] good` is not valid. -/
theorem setHigh_not_kept : ¬ (⊨ᶠ dl!{ ∀ uint v;
    ‹(now good).toFml› → [ setHigh(v); ] ‹(now good).toFml› }) := fun h =>
  absurd (h (dial ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨4, rfl⟩) ⟨3, rfl⟩ setHigh_breaks.1) (by at_state)

/-- `setCur(v)` never returns outside the bounds: `setCurRuns` at `false`. -/
theorem setCur_checks : ⊨ᶠ dl!{ ∀ uint v;
    ¬ ‹(isBetween x).toFml› → [ setCur(v); ] false } :=
  fun σ v h => setCurRuns ⟨"never", .not .tt⟩ σ v fun hb => absurd hb h

/-- The boxes above are not empty: from a good state each function returns,
and `setCur(6)` above `high = 5` does not. -/
example : let σ := dial ⟨2, rfl⟩ ⟨5, rfl⟩ ⟨4, rfl⟩
    holds σ dl!{ ⟨ setCur(3); ⟩ cur == 3 } ∧ holds σ dl!{ ⟨ widen(3); ⟩ high == 8 } ∧
      holds σ dl!{ ⟨ centre(); ⟩ cur == 2 } ∧ ¬ holds σ dl!{ ⟨ setCur(6); ⟩ true } :=
  ⟨by at_state, by at_state, by at_state, by at_state⟩

/-- info: 'Solidity.Examples.SpecPredicates.Layered.good_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms good_iff
/-- info: 'Solidity.Examples.SpecPredicates.Layered.betweenOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms betweenOrdered
/-- info: 'Solidity.Examples.SpecPredicates.Layered.goodOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goodOrdered
/-- info: 'Solidity.Examples.SpecPredicates.Layered.setCur_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setCur_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Layered.widen_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms widen_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Layered.centre_needs_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms centre_needs_ordered
/-- info: 'Solidity.Examples.SpecPredicates.Layered.centre_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms centre_keeps
/-- info: 'Solidity.Examples.SpecPredicates.Layered.ordered_not_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered_not_good
/-- info: 'Solidity.Examples.SpecPredicates.Layered.centre_unordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms centre_unordered
/-- info: 'Solidity.Examples.SpecPredicates.Layered.setHigh_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setHigh_breaks
/-- info: 'Solidity.Examples.SpecPredicates.Layered.setHigh_not_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setHigh_not_kept
/-- info: 'Solidity.Examples.SpecPredicates.Layered.setCur_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setCur_checks

end Solidity.Examples.SpecPredicates.Layered
