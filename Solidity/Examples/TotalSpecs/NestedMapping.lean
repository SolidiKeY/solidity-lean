import Solidity.Examples.Benchmark.SolkeyData.NestedMapping
import Solidity.Examples.TotalSpecs.Support

/-! Total specifications of `NestedMapping.sol`'s `get`, `set` and `remove`, each with
`requires true` and the two-key frame: every `nested[b][j]` with `b != a || j != i` is kept.
The frame is proved once (`two_key_frame`), since `sol_close` does not split the
disjunction of the two keys.  The specifications give two call sequences at the diamond
and the port's `setTarget` and `removeTarget`. -/

namespace Solidity.Examples.TotalSpecs.NestedMapping

open scoped Scoped
open Support
open Solidity.Examples.Benchmark.SolkeyData.NestedMapping

local instance : InContract := ⟨NestedMapping⟩

/-! ## The two-key frame -/

/-- `nested[a][i]`. -/
def entry (a i : PrimTy.uint.Denote) : SRef NestedMapping (.prim .bool) :=
  (SRef.ofRoot "nested" rfl).append (.key a (.key i .nil))

/-- **The two-key frame**: after `nested[a][i] = v;` or `delete nested[a][i];`, every
`nested[b][j]` with `b != a || j != i` reads as before. -/
theorem two_key_frame {st st' : Storage NestedMapping} {a i b j : PrimTy.uint.Denote}
    (hw : (∃ v, st.write (entry a i) (.prim v) = some st') ∨ st.delete (entry a i) = some st')
    (hk : b ≠ a ∨ j ≠ i) : st'.find (entry b j) = st.find (entry b j) := by
  have hd : Theory.diverges (entry a i).labels (entry b j).labels = true := by
    simp only [entry, CloseS.labels_append, CloseS.labels_ofRoot, Path.labels_key,
      Path.labels_nil, List.cons_append, List.nil_append, Theory.diverges]
    grind
  rcases hw with ⟨v, h⟩ | h
  · exact Storage.find_save_frame hd h
  · obtain ⟨_, _, h⟩ := Storage.delete_save h
    exact Storage.find_save_frame hd h

/-- `two_key_frame` as a leaf of `sol_close_eval` reads the two entries. -/
theorem two_key_read {st st' : Storage NestedMapping} {a i b j : PrimTy.uint.Denote}
    (hw : (∃ v, st.write (entry a i) (.prim v) = some st') ∨ st.delete (entry a i) = some st')
    (hk : b.val = a.val → ¬ j.val = i.val) :
    ((st'.find (entry b j)).getD (.prim false)).view =
      ((st.find (entry b j)).getD (.prim false)).view := by
  rw [two_key_frame hw]
  by_cases e : b = a
  · exact .inr fun e' => hk (congrArg Subtype.val e) (congrArg Subtype.val e')
  · exact .inl e

/-! ## The total specifications -/

def getCall : Fml NestedMapping [] := dl!{ [ bool v = get(a, i); ] true }
def setCall : Fml NestedMapping [] := dl!{ ∀ bool v; [ set(a, i, v); ] true }
def removeCall : Fml NestedMapping [] := dl!{ [ remove(a, i); ] true }

/-- Arguments that name the two keys in an obligation, in any context. -/
def keys (Γ : Ctx) : Args NestedMapping Γ [.val .uint, .val .uint] :=
  (Args.nil.snoc .uint (.user "a") (.simple (.lit 0 rfl))).snoc .uint (.user "i")
    (.simple (.lit 0 rfl))

/-- `requires true; ensures v == \old(nested[a][i]);` of `function get(a, i) returns (bool v)`,
every entry kept; for a call in any context that binds its result to a local. -/
theorem get_total {Γ : Ctx} {x : Var} {d : Idx Γ (.val .bool)} :
    TotalSpec (CallRet.val .bool x (some d)) (call_part% 2 getCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet, bool v]{ v = find(old, nested[se1][se2]) }
      cdlIn![uint se1, uint se2, old, oldNet, bool v]{
        ∀ uint b; ∀ uint j; find(storage, nested[b][j]) = find(old, nested[b][j]) } := by
  refine ⟨FunContract.ofValid' (args := keys Γ) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-- `requires true; ensures nested[a][i] == v;` of `function set(a, i, v)`, with the two-key
frame, for a call in any context. -/
theorem set_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 setCall)
      cdlIn![uint se1, uint se2, bool se3]{ true }
      cdlIn![uint se1, uint se2, bool se3, old, oldNet]{ find(storage, nested[se1][se2]) = se3 }
      cdlIn![uint se1, uint se2, bool se3, old, oldNet]{
        ∀ uint b; ∀ uint j; ((b != se1 ∨ j != se2) →
          find(storage, nested[b][j]) = find(old, nested[b][j])) } := by
  refine ⟨FunContract.ofValid' (args := (keys Γ).snoc .bool (.user "v") (.simple (.bool true)))
    ?_, fun _ h => absurd trivial h⟩
  sol_symex
  sol_close_eval
  simp only [CloseS.landedAll_def]
  intros
  exact ⟨by simp only [*]; rfl, fun _ _ _ _ _ _ h => two_key_read (.inl ⟨_, by assumption⟩) h⟩

/-- `requires true; ensures !nested[a][i];` of `function remove(a, i)`, with the two-key
frame, for a call in any context. -/
theorem remove_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 removeCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet]{ find(storage, nested[se1][se2]) = false }
      cdlIn![uint se1, uint se2, old, oldNet]{
        ∀ uint b; ∀ uint j; ((b != se1 ∨ j != se2) →
          find(storage, nested[b][j]) = find(old, nested[b][j])) } := by
  refine ⟨FunContract.ofValid' (args := keys Γ) ?_, fun _ h => absurd trivial h⟩
  sol_symex
  sol_close_eval
  simp only [CloseS.landedAll_def]
  intros
  exact ⟨by simp only [*]; rfl, fun _ _ _ _ _ _ h => two_key_read (.inr (by assumption)) h⟩

/-! ## Two calls in sequence, by the specifications alone -/

/-- `⟨ set(a, i, v); bool r = get(a, i); ⟩ r == v`. -/
theorem set_get : ⊨ᶠ dl!{ ∀ bool v; ⟨ set(a, i, v); bool r = get(a, i); ⟩ r = v } := by
  total_contract .nonpayable set_total
  · sol_symex; sol_close
  iterate 8 sol_step -- to the second call
  total_contract .view get_total
  all_goals (sol_symex; sol_close)

/-- `⟨ set(a, i, v); remove(a, i); ⟩ nested[a][i] == false`. -/
theorem set_remove :
    ⊨ᶠ dl!{ ∀ bool v; ⟨ set(a, i, v); remove(a, i); ⟩ nested[a][i] == false } := by
  total_contract .nonpayable set_total
  · sol_symex; sol_close
  iterate 7 sol_step -- to the second call
  total_contract .nonpayable remove_total
  all_goals (sol_symex; sol_close)

/-! ## The port's `setTarget` and `removeTarget` -/

/-- A specification of a call that returns nothing, for the form `spec!{ f }` gives it. -/
theorem toRets {Γ ps Γf : Ctx} {body : Prog NestedMapping ps Γf} {req : Fml NestedMapping ps}
    {ens frame : Fml NestedMapping (Olds ++ ps)}
    (h : TotalSpec (rs := []) (CallRet.none (Γ := Γ)) body req ens frame) :
    TotalSpec (rs := []) (CallRet.rets (Γ := Γ) .nil) body req ens frame :=
  ⟨h.normal, h.revert⟩

/-- `set`'s obligation in the port, by `set_total`. -/
theorem setTarget_valid : ⊨ᶠ setTarget := by
  unfold setTarget
  total_contract .nonpayable (toRets set_total)
  all_goals (sol_symex; sol_close)

/-- `remove`'s obligation in the port, by `remove_total`. -/
theorem removeTarget_valid : ⊨ᶠ removeTarget := by
  unfold removeTarget
  total_contract .nonpayable (toRets remove_total)
  all_goals (sol_symex; sol_close)

/-- `setTarget` in the calculus, the form of the port's `spec_get`: the body run, the leaf
by the two-key frame. -/
theorem spec_set : ⊢ setTarget := by
  unfold setTarget
  sol_derive
  sol_leaf
  sol_close_eval
  simp only [CloseS.landedAll_def]
  intros
  exact ⟨by simp only [*]; exact id, by simp only [*]; exact id, fun _ _ _ _ _ _ h =>
    have e := two_key_read (.inl ⟨_, by assumption⟩) h; ⟨e.symm.trans, e.trans⟩⟩

/-- `removeTarget` in the calculus, likewise. -/
theorem spec_remove : ⊢ removeTarget := by
  unfold removeTarget
  sol_derive
  sol_leaf
  sol_close_eval
  simp only [CloseS.landedAll_def]
  intros
  exact ⟨by simp only [*]; exact Bool.false_ne_true, fun _ _ _ _ _ _ h =>
    have e := two_key_read (.inr (by assumption)) h; ⟨e.symm.trans, e.trans⟩⟩

/-! ## Control: the row is not kept -/

def zero : PrimTy.uint.Denote := ⟨0, by decide⟩

/-- `set`'s parameters `0, 0, true` over the contract's initial storage. -/
def start : State NestedMapping [.val .bool, .val .uint, .val .uint] :=
  (((State.init NestedMapping).push (t := .val .uint) zero).push (t := .val .uint) zero).push
    (t := .val .bool) true

/-- `set`'s body returns from `start`, its parameters kept. -/
theorem start_run : ((Prog.run start (call_part% 2 setCall)).toOption.map fun o =>
    (o.st.env : Bool × PrimTy.uint.Denote × PrimTy.uint.Denote × Unit)) =
      some (true, zero, zero, ()) := by decide +kernel

/-- `nested[0][0]`, as a term's denotation spells it. -/
def zeros : SLoc NestedMapping (.prim .bool) :=
  ObsLoc.app (ObsLoc.app (.ref (SRef.ofRoot "nested" rfl)) (Path.index .map zero))
    (Path.index .map zero)

/-- `nested[0][0]` is `false` in the initial storage. -/
theorem start_entry : (Storage.init NestedMapping).obs.word zeros = false := by decide +kernel

/-- `set_total` with the row `nested[a]` claimed unchanged as well is no total
specification: `set(0, 0, true)` over the initial storage changes `nested[0][0]`. -/
theorem set_row_not_total {Γ : Ctx} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 setCall)
      cdlIn![uint se1, uint se2, bool se3]{ true }
      cdlIn![uint se1, uint se2, bool se3, old, oldNet]{ find(storage, nested[se1][se2]) = se3 }
      cdlIn![uint se1, uint se2, bool se3, old, oldNet]{
        (∀ uint b; ∀ uint j; ((b != se1 ∨ j != se2) →
          find(storage, nested[b][j]) = find(old, nested[b][j]))) ∧
        (∀ uint j; find(storage, nested[se1][j]) = find(old, nested[se1][j])) } := by
  intro h
  have hn := h.normal start trivial
  have run := start_run
  unfold FunContract at hn
  change Modality.diamond.afterRunTR _ ((Prog.run start _).map _) at hn
  revert hn run
  cases Prog.run start (call_part% 2 setCall) with
  | error => exact fun run _ => nomatch run
  | ok o =>
    intro run hn
    obtain ⟨⟨st, H, hp, env⟩, ext⟩ := o
    have henv := Option.some.inj run
    change env = _ at henv
    subst henv
    have he : some (st.obs.word zeros) = some true := hn.1.1
    have hr : some (st.obs.word zeros) = some ((Storage.init NestedMapping).obs.word zeros) :=
      hn.1.2.2 zero
    have e := he.symm.trans hr
    rw [start_entry] at e
    cases e

-- Everything above rests on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``two_key_frame, ``get_total, ``set_total, ``remove_total, ``set_get,
      ``set_remove, ``setTarget_valid, ``removeTarget_valid, ``spec_set, ``spec_remove,
      ``set_row_not_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.NestedMapping
