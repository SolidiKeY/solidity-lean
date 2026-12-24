import Solidity.Examples.Benchmark.SimpleStorage
import Solidity.Examples.Benchmark.Mapping
import Solidity.Examples.TotalSpecs.Support

/-! Total specifications (`requires true`) of the functions of the storage ports `SimpleStorage`
and `Mapping`, and the laws of `Mapping`'s setters on runs.  A mapping keeps its written entries in
the order of their first writes, so `set`s at different keys commute at every value location
(`sets_commute`), not as equal storages (`sets_commute_not_eq`). -/

namespace Solidity.Examples.TotalSpecs.StorageMapping

open scoped Scoped

/-- A total specification with `requires true` is its diamond contract: no
frame fails `true`, so nothing is owed of a revert. -/
theorem ofValidTrue {C : Contract} {Γ rs Γ' ps Γf : Ctx} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : Fml.Valid (Fml.allArgs args
      (FunContract.obligation ret body .tt (.and ens frame) .diamond))) :
    TotalSpec ret body .tt ens frame :=
  ⟨FunContract.ofValid' h, fun _ hn => absurd trivial hn⟩

/-- A total specification of a function with one value return holds of its
call from any context, whatever local takes the value. -/
theorem ofValCall {C : Contract} {Γ₀ Γ ps Γf : Ctx} {p : PrimTy} {r₀ r : Var}
    {res₀ : Option (Idx Γ₀ (.val p))} {res : Option (Idx Γ (.val p))}
    {body : Prog C ([.val p] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([.val p] ++ (Olds ++ ps))}
    (h : TotalSpec (.val p r₀ res₀) body req ens frame) :
    TotalSpec (.val p r res) body req ens frame :=
  ⟨h.normal, h.revert⟩

/-- How the program of `[ P ] φ` ends from `σ`: the state it leaves, its
locals dropped, or the halt. -/
def leaves {C : Contract} {Γ : Ctx} (φ : Fml C Γ) (σ : State C Γ) : TRes (State C []) :=
  match φ with
  | .modal _ P _ _ => (Prog.run σ P).map fun o => o.st.glob
  | _ => .error .revert

namespace SimpleStorage

open Solidity.Examples.Benchmark.SimpleStorage
local instance : InContract := ⟨SimpleStorage⟩

def setCall : Fml SimpleStorage [] := dl!{ [ set(x); ] true }
def getCall : Fml SimpleStorage [] := dl!{ [ uint y = get(); ] true }

/-- `requires true; ensures storedData == x;` of
`function set(uint x) { storedData = x; }`: it always returns. The contract
has no other state variable, so the frame is `true`. -/
theorem set_total :
    TotalSpec (call_part% 1 setCall) (call_part% 2 setCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet]{ find(storage, storedData) = se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  refine ofValidTrue (args := call_part% 0 setCall) ?_
  sol_symex; sol_close

/-- `requires true; ensures \result == storedData; assignable \nothing;` of
`function get() returns (uint) { return storedData; }`. -/
theorem get_total :
    TotalSpec (call_part% 1 getCall) (call_part% 2 getCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint r]{ r = find(storage, storedData) }
      cdlIn![old, oldNet, uint r]{ find(storage, storedData) = find(old, storedData) } := by
  refine ofValidTrue (args := call_part% 0 getCall) ?_
  sol_symex; sol_close

end SimpleStorage

namespace Mapping

open Solidity.Examples.Benchmark.Mapping
open Semantics (lookupBy setBy)
local instance : InContract := ⟨Mapping⟩

def getCall : Fml Mapping [] := dl!{ [ uint y = get(a); ] true }
def setCall : Fml Mapping [] := dl!{ [ set(a, i); ] true }
def removeCall : Fml Mapping [] := dl!{ [ remove(a); ] true }

/-- `requires true; ensures \result == myMap[_addr]; assignable \nothing;` of
`function get(address _addr) returns (uint256) { return myMap[_addr]; }`:
the frame keeps every key. -/
theorem get_total :
    TotalSpec (call_part% 1 getCall) (call_part% 2 getCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet, uint r]{ r = find(storage, myMap[se1]) }
      cdlIn![uint se1, old, oldNet, uint r]{
        ∀ uint k; find(storage, myMap[k]) = find(old, myMap[k]) } := by
  refine ofValidTrue (args := call_part% 0 getCall) ?_
  sol_symex; sol_close

/-- `requires true; ensures myMap[_addr] == _i; assignable myMap[_addr];` of
`function set(address _addr, uint256 _i) { myMap[_addr] = _i; }`. -/
theorem set_total :
    TotalSpec (call_part% 1 setCall) (call_part% 2 setCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet]{ find(storage, myMap[se1]) = se2 }
      cdlIn![uint se1, uint se2, old, oldNet]{
        ∀ uint k; (k != se1 → find(storage, myMap[k]) = find(old, myMap[k])) } := by
  refine ofValidTrue (args := call_part% 0 setCall) ?_
  sol_symex; sol_close

/-- `requires true; ensures myMap[_addr] == 0; assignable myMap[_addr];` of
`function remove(address _addr) { delete myMap[_addr]; }`: nothing is asked
of the old entry. -/
theorem remove_total :
    TotalSpec (call_part% 1 removeCall) (call_part% 2 removeCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet]{ find(storage, myMap[se1]) = 0 }
      cdlIn![uint se1, old, oldNet]{
        ∀ uint k; (k != se1 → find(storage, myMap[k]) = find(old, myMap[k])) } := by
  refine ofValidTrue (args := call_part% 0 removeCall) ?_
  sol_symex; sol_close

/-- `⟨ set(a, i); uint y = get(a); ⟩ y == i`, whatever the old entry: both
calls return, each by its total specification. -/
theorem setGet : ⊨ᶠ dl!{ ⟨ set(a, i); uint y = get(a); ⟩ y == i } := by
  total_contract .nonpayable set_total
  case pre => sol_symex; sol_close
  iterate 6 sol_step
  total_contract .view (ofValCall get_total)
  all_goals (sol_symex; sol_close)

/-- The port's `remove_spec` without its premise `myMap[a] + 0 == myMap[a]`. -/
theorem remove_noPremise : ⊢ dl!{ [ remove(a); ] myMap[a] == 0 } := by
  sol_prove

/-- …and at the diamond, by `remove_total`. -/
theorem removeReturns : ⊨ᶠ dl!{ ⟨ remove(a); ⟩ myMap[a] == 0 } := by
  total_contract .nonpayable remove_total
  all_goals (sol_symex; sol_close)

/-! ### Runs of the setters -/

/-- The location `myMap[a]`. -/
def entry (a : PrimTy.uint.Denote) : SRef Mapping (.prim .uint) :=
  (SRef.ofRoot (T := .ref (.mapping .uint (.prim .uint))) "myMap" rfl).index .map a

theorem entry_eq (a : PrimTy.uint.Denote) : entry a = ⟨"myMap", rfl, .key a .nil⟩ := by
  unfold entry SRef.index SRef.append
  rw [Path.index_map]; exact congrArg (SRef.mk "myMap" _) (Path.append_nil _)

/-- The storage with `i` written at `myMap[a]`. -/
def put : Storage Mapping → (a i : PrimTy.uint.Denote) → Storage Mapping
  | .cons (.map m d) .nil, a, i => .cons (.map (.ofList (setBy a (.prim i) m.toList)) d) .nil

theorem save_entry (st : Storage Mapping) (a i : PrimTy.uint.Denote) :
    st.save (entry a) (.prim i) = some (put st a i) := by
  rw [entry_eq]
  match st with
  | .cons (.map m d) .nil =>
    show ((SVal.map m d).save (.key a .nil) (.prim i)).bind
      (fun v => some (SFields.cons v .nil : Storage Mapping)) = _
    rw [SVal.save_eq_saveM, SVal.saveM]
    cases lookupBy a m.toList <;> simp only [SVal.saveM_nil] <;> rfl

theorem delete_entry (st : Storage Mapping) (a : PrimTy.uint.Denote) :
    st.delete (entry a) = some (put st a (PrimTy.dflt .uint)) := by
  rw [← save_entry, entry_eq]
  match st with
  | .cons (.map m (.prim d)) .nil =>
    have h : ∃ x, SVal.find (.map m (.prim d)) (.key a .nil) = some (.prim x) := by
      rw [SVal.find_eq_findM, SVal.findM]
      rcases lookupBy a m.toList with _ | x
      · exact ⟨d, SVal.findM_nil' _⟩
      · cases x with | prim x => exact ⟨x, SVal.findM_nil' _⟩
    obtain ⟨x, h⟩ := h
    show Option.bind (SVal.find (.map m (.prim d)) (.key a .nil)) _ = _
    rw [h, Option.bind_some, SVal.defaultOf_prim]

theorem put_put (st : Storage Mapping) (a i j : PrimTy.uint.Denote) :
    put (put st a i) a j = put st a j := by
  match st with
  | .cons (.map m d) .nil => simp only [put, SMap.toList_ofList, Semantics.setBy_setBy_self]

theorem find_put (st : Storage Mapping) (a i k : PrimTy.uint.Denote) :
    (put st a i).find (entry k) = if k = a then some (.prim i) else st.find (entry k) := by
  split
  · next h => subst h; exact Storage.find_save_same (save_entry st k i)
  · next h =>
    rw [entry_eq]
    match st with
    | .cons (.map m d) .nil =>
      show SVal.find (.map _ d) (.key k .nil) = SVal.find (.map m d) (.key k .nil)
      simp only [SVal.find_eq_findM, SVal.findM, SMap.toList_ofList, Semantics.lookupBy_setBy_ne h]

/-- Every location of a value type is `myMap[k]` for a key `k`. -/
theorem value_location {p : PrimTy} (q : SRef Mapping (.prim p)) :
    p = .uint ∧ ∃ k, HEq q (entry k) := by
  obtain ⟨r, hr, path⟩ := q
  have hr' : (if r = "myMap" then some (Ty.mapping .uint .uint) else none) = some _ := hr
  split at hr'
  · next e =>
    subst e
    cases hr'
    cases path with
    | key k path => cases path; exact ⟨rfl, k, heq_of_eq (entry_eq k).symm⟩
  · cases hr'

/-- A one-statement function without returns that only writes the storage:
its call only writes the storage. -/
theorem call_run {C : Contract} {Γ ps : Ctx} (f : Name) {args : Args C Γ ps} {s : Stmt C ps ps}
    {σ : State C Γ} {e : TEnv C σ.H ps} {st : Storage C} (ha : args.evalT σ = .ok e)
    (hs : Stmt.run (σ.withEnv e) s = .ok ⟨(σ.withEnv e).withStorage st, List.prefix_refl _⟩) :
    Stmt.run σ (.call f args .none (.cons s .nil)) =
      .ok ⟨σ.withStorage st, List.prefix_refl _⟩ := by
  have hb : Prog.runR (.cons s .nil) (σ.withEnv (Δ := ps) e) = _ := Prog.run_cons_ok hs
  show TRun.call .. = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom (rs := []) _ _ _ σ ⟨σ.withEnv (Δ := ps) e, List.prefix_refl _⟩ = _
  show (Prog.runR (.cons s .nil) (σ.withEnv (Δ := ps) e) >>= _) = _
  rw [hb]
  exact congrArg (fun x => Except.ok (Out.mk ((σ.withStorage st).withEnv x) _))
    (TEnv.wk_self _ _ _)

/-- `set(a, i);` on any state and in any context. -/
theorem set_run {Γ : Ctx} {args : Args Mapping Γ [.val .uint, .val .uint]} {σ : State Mapping Γ}
    {a i : PrimTy.uint.Denote} (ha : args.evalT σ = .ok (i, a, ())) :
    Stmt.run σ (.call "set" args .none (call_part% 2 setCall)) =
      .ok ⟨σ.withStorage (put σ.storage a i), List.prefix_refl _⟩ := by
  refine call_run _ ha ?_
  have hw : σ.storage.write (entry a) (.prim i) = some (put σ.storage a i) := save_entry ..
  show TRun.assign _ _ _ = _
  unfold TRun.assign
  show (TRes.ofOpt (σ.storage.write (entry a) (.prim i)) >>= _) = _
  rw [hw]; rfl

/-- `remove(a);` on any state and in any context. -/
theorem remove_run {Γ : Ctx} {args : Args Mapping Γ [.val .uint]} {σ : State Mapping Γ}
    {a : PrimTy.uint.Denote} (ha : args.evalT σ = .ok (a, ())) :
    Stmt.run σ (.call "remove" args .none (call_part% 2 removeCall)) =
      .ok ⟨σ.withStorage (put σ.storage a (PrimTy.dflt .uint)), List.prefix_refl _⟩ := by
  refine call_run _ ha ?_
  show (TRes.ofOpt (σ.storage.delete (entry a)) >>= _) = _
  rw [delete_entry]; rfl

/-! ### Laws of runs -/

/-- `set(a, i); set(a, j);` ends as `set(a, j);` does: the second wins. -/
theorem set_set (σ : State Mapping []) (a i j : PrimTy.uint.Denote) :
    leaves cdlIn![uint a, uint i, uint j]{ [ set(a, i); set(a, j); ] true }
        (σ.withEnv (j, i, a, ())) =
      leaves cdlIn![uint a, uint i, uint j]{ [ set(a, j); ] true } (σ.withEnv (j, i, a, ())) := by
  show Except.map _ (Prog.run _ _) = Except.map _ (Prog.run _ _)
  rw [Prog.run_cons_ok (set_run rfl), Prog.run_cons_ok (set_run rfl),
    Prog.run_cons_ok (set_run rfl)]
  exact congrArg (fun s => Except.ok (σ.withStorage s)) (put_put σ.storage a i j)

/-- `remove(a);` ends as `set(a, 0);` does, in the same storage. -/
theorem remove_eq_set (σ : State Mapping []) (a : PrimTy.uint.Denote) :
    leaves cdlIn![uint a]{ [ remove(a); ] true } (σ.withEnv (a, ())) =
      leaves cdlIn![uint a]{ [ set(a, 0); ] true } (σ.withEnv (a, ())) := by
  show Except.map _ (Prog.run _ _) = Except.map _ (Prog.run _ _)
  rw [Prog.run_cons_ok (set_run rfl), Prog.run_cons_ok (remove_run rfl)]
  rfl

/-- **`set`s at different keys commute**: `set(a, i); set(b, j);` and
`set(b, j); set(a, i);` both return, in states that differ in their storages
only, which hold the same value at every location of a value type. -/
theorem sets_commute (σ : State Mapping []) {a b : PrimTy.uint.Denote} (h : a ≠ b)
    (i j : PrimTy.uint.Denote) :
    ∃ s t : Storage Mapping,
      leaves cdlIn![uint a, uint i, uint b, uint j]{ [ set(a, i); set(b, j); ] true }
        (σ.withEnv (j, b, i, a, ())) = .ok (σ.withStorage s) ∧
      leaves cdlIn![uint a, uint i, uint b, uint j]{ [ set(b, j); set(a, i); ] true }
        (σ.withEnv (j, b, i, a, ())) = .ok (σ.withStorage t) ∧
      ∀ (p : PrimTy) (q : SRef Mapping (.prim p)), s.find q = t.find q := by
  refine ⟨put (put σ.storage a i) b j, put (put σ.storage b j) a i, ?_, ?_, fun p q => ?_⟩
  · show Except.map _ (Prog.run _ _) = _
    rw [Prog.run_cons_ok (set_run rfl), Prog.run_cons_ok (set_run rfl)]; rfl
  · show Except.map _ (Prog.run _ _) = _
    rw [Prog.run_cons_ok (set_run rfl), Prog.run_cons_ok (set_run rfl)]; rfl
  · obtain ⟨rfl, k, hk⟩ := value_location q
    cases eq_of_heq hk
    simp only [find_put]
    by_cases ha : k = a
    · simp only [ha, h, ↓reduceIte]
    · simp only [ha, ↓reduceIte]

/-- The keys of `myMap`'s entries after a run, in their order. -/
def keysAfter (r : TRes (State Mapping [])) : List Int :=
  match r with
  | .ok ⟨.cons (.map m _) .nil, _, _, _, _, _, _⟩ => m.toList.map (·.1.1)
  | .error _ => []

/-- **Counterexample**: the two orders do not leave equal storages. From the
initial state `myMap`'s entries are listed as `1, 2` and as `2, 1`. -/
theorem sets_commute_not_eq :
    leaves dl!{ [ set(1, 7); set(2, 8); ] true } (State.init Mapping) ≠
      leaves dl!{ [ set(2, 8); set(1, 7); ] true } (State.init Mapping) := fun h =>
  absurd (congrArg keysAfter h) (by decide +kernel)

/-- What `myMap[1]` holds after a run. -/
def oneAfter (r : TRes (State Mapping [])) : Option Int :=
  (r.toOption.bind fun σ => σ.storage.find (entry ⟨1, by decide⟩)).map fun v =>
    (v.view : PrimTy.uint.Denote).1

/-- **Control**: at one key with different values the order matters. From the
initial state `myMap[1]` ends as `8` one way and as `7` the other. -/
theorem same_key_runs :
    oneAfter (leaves dl!{ [ set(1, 7); set(1, 8); ] true } (State.init Mapping)) = some 8 ∧
      oneAfter (leaves dl!{ [ set(1, 8); set(1, 7); ] true } (State.init Mapping)) = some 7 := by
  decide +kernel

/-- …so the two runs do not end in the same state. -/
theorem same_key_not_commute :
    leaves dl!{ [ set(1, 7); set(1, 8); ] true } (State.init Mapping) ≠
      leaves dl!{ [ set(1, 8); set(1, 7); ] true } (State.init Mapping) := fun h =>
  absurd (same_key_runs.1.symm.trans ((congrArg oneAfter h).trans same_key_runs.2)) (by decide)

end Mapping

/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.SimpleStorage.set_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SimpleStorage.set_total
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.SimpleStorage.get_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms SimpleStorage.get_total
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.get_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.get_total
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.set_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.set_total
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.remove_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.remove_total
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.setGet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mapping.setGet
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.remove_noPremise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.remove_noPremise
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.removeReturns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.removeReturns
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.set_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mapping.set_set
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.remove_eq_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.remove_eq_set
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.sets_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.sets_commute
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.sets_commute_not_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.sets_commute_not_eq
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.same_key_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.same_key_runs
/-- info: 'Solidity.Examples.TotalSpecs.StorageMapping.Mapping.same_key_not_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Mapping.same_key_not_commute

end Solidity.Examples.TotalSpecs.StorageMapping
