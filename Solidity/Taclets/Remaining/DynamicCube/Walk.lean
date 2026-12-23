import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Taclets.Remaining.DynamicCube.MemoryOps
import Solidity.Taclets.Remaining.DynamicCube.Step
import Solidity.Taclets.Remaining.DynamicCube.StorageOps

/-! The walk of a leaf by the step rules of `DynamicCube/Step.lean`, and its rules for
an array made or a cube copied into memory. -/

namespace Solidity.DynamicCube

open Semantics

variable {C : Contract} {Γ : Ctx} {st : Storage C} {M : Mem} {ℓ : LocsV C Γ}

/-! ### Fresh arrays -/

/-- `m = new uint[][2][](n)`: `n` rows of two cells, the rows different objects. -/
theorem run_new_cube {h h' : (RefTy.array Row).newArrOk = true}
    {hR hR' : (Ty.ref (.array Row)).mapFree = true} {w : (LTy.mem (.array Row)).VDen C}
    {a a' : Tm C (.mem (.array Row) :: Γ) (.val .uint)} {n : PrimTy.uint.Denote} {m : Modality}
    {φ : Fml C (.mem (.array Row) :: Γ)}
    (ha : Ev st M (ℓ.push w) a fun _ => n) (ha' : Ev st M (ℓ.push w) a' fun _ => n)
    (hn : ∀ M' m,
      M'.ln Row m = some n →
      (∀ i, i.1.toNat < n.1.toNat → ∃ r, M'.rdRow m i = some r ∧
        ∀ j, j.1.toNat < 2 → ∃ c, M'.rdCell r j = some c ∧ ∃ l, M'.lnCell c = some l) →
      (∀ i i' r r', i.1.toNat < i'.1.toNat → M'.rdRow m i = some r → M'.rdRow m i' = some r' →
        r ≠ r') →
      Run st M' (ℓ.push (some m)) φ) :
    Run st M (ℓ.push w) (.upd m (.snoc (.snoc .nil (.local .here (.mref (.app2 (.copy hR)
      (.app0 .memory) (.app1 (.newArr h) a))))) (.memory (.app2 (.copySt hR') (.app0 .memory)
        (.app1 (.newArr h') a')))) φ) :=
  have f := M.new_cube n h hR
  run_copy hR hR' (ev_newArr h ha) (ev_newArr h' ha') (CloseS.set_push_here _ _ _)
    (hn _ _ f.1 f.2.1 f.2.2)

/-- `c = new uint[](n)`: `n` zero words in a new object, what was there kept. -/
theorem run_new_cell {h h' : (RefTy.array (.prim .uint)).newArrOk = true}
    {hR hR' : (Ty.ref (.array (.prim .uint))).mapFree = true}
    {w : (LTy.mem (.array (.prim .uint))).VDen C}
    {a a' : Tm C (.mem (.array (.prim .uint)) :: Γ) (.val .uint)} {n : PrimTy.uint.Denote}
    {m : Modality} {φ : Fml C (.mem (.array (.prim .uint)) :: Γ)}
    (ha : Ev st M (ℓ.push w) a fun _ => n) (ha' : Ev st M (ℓ.push w) a' fun _ => n)
    (hn : ∀ M' c, M'.Is c (.array (.prim .uint)) → M'.lnCell c = some n →
      (∀ k, k.1.toNat < n.1.toNat → M'.rdWord c k = some (PrimTy.dflt .uint)) →
      (∀ {id : Nat} {R : RefTy}, M.Is id R → M'.Is id R ∧ id ≠ c) →
      (∀ {R : RefTy} {E : Ty} {id : Nat} {a : ArrTy R E} {i : PrimTy.uint.Denote} {x : MvT E},
        M.rd (.index id a i) = some x → M'.rd (.index id a i) = some x) →
      (∀ {E : Ty} {id : Nat} {l : PrimTy.uint.Denote}, M.ln E id = some l → M'.ln E id = some l) →
      Run st M' (ℓ.push (some c)) φ) :
    Run st M (ℓ.push w) (.upd m (.snoc (.snoc .nil (.local .here (.mref (.app2 (.copy hR)
      (.app0 .memory) (.app1 (.newArr h) a))))) (.memory (.app2 (.copySt hR') (.app0 .memory)
        (.app1 (.newArr h') a')))) φ) :=
  have f := M.new_cell n h hR
  run_copy hR hR' (ev_newArr h ha) (ev_newArr h' ha') (CloseS.set_push_here _ _ _)
    (hn _ _ f.1 f.2.1 f.2.2 (fun hi => ⟨M.cp_is _ hR hi, M.cpId_ne _ hR hi⟩) (M.cp_keep _ hR)
      (M.cp_keep_ln _ hR))

/-- `m = r`, a cube out of storage: `m` shows it. -/
theorem run_copy_cube {hR hR' : (Ty.ref (.array Row)).mapFree = true}
    {w : (LTy.mem (.array Row)).VDen C} {x x' : Tm C (.mem (.array Row) :: Γ) (.sv Cube)}
    {v : SVal Cube} {m : Modality} {φ : Fml C (.mem (.array Row) :: Γ)}
    (hx : Ev st M (ℓ.push w) x fun _ => v) (hx' : Ev st M (ℓ.push w) x' fun _ => v)
    (hn : ∀ M' m, M'.Shows m v → Run st M' (ℓ.push (some m)) φ) :
    Run st M (ℓ.push w) (.upd m (.snoc (.snoc .nil (.local .here (.mref (.app2 (.copy hR)
      (.app0 .memory) x)))) (.memory (.app2 (.copySt hR') (.app0 .memory) x'))) φ) :=
  run_copy hR hR' hx hx' (CloseS.set_push_here _ _ _) (hn _ _ (M.cp_shows v hR))

/-! ## The walk

`dc_walk` steps over the updates whose right-hand sides it can evaluate from the hypotheses
(`rdRow m i = some r`, `st.atT … = some …`, …), over an assertion taken as a premise, and
closes the assertion that is the goal.  Each step's rule is chosen by the update's shape. -/

theorem set_there {Δ : Ctx} {t u : LTy} {ℓ ℓ' : LocsV C Δ} (w : u.VDen C) (i : Idx Δ t) (v : t.VDen C)
    (h : ℓ.set i v = ℓ') : (ℓ.push w).set (.there i) v = ℓ'.push w :=
  (CloseS.set_push_there ℓ w i v).trans (congrArg (·.push w) h)

/-- The locals after one is set: the push it was. -/
macro "dc_set" : tactic =>
  `(tactic| (repeat (apply set_there)) <;> exact CloseS.set_push_here _ _ _)

/-- What a term returns. -/
macro "dc_ev" : tactic =>
  `(tactic| repeat first
    | assumption
    | exact ev_lit _ | exact ev_v _ | exact ev_p _ rfl | exact ev_i _ rfl | exact ev_root _ _
    | apply ev_iread | apply ev_read | apply ev_find | apply ev_sfind | apply ev_len
    | apply ev_at | apply ev_mat | apply ev_eqB | apply ev_sval | apply ev_ref | apply ev_mval
    | apply ev_newArr | apply ev_copyMem | rfl)

/-- What a local is set to. -/
macro "dc_rhs" : tactic =>
  `(tactic| first
    | (apply rev_val; dc_ev; done)
    | (apply rev_path; dc_ev; done)
    | (apply rev_mref; dc_ev; done))

/-- One step. -/
macro "dc_step" : tactic =>
  `(tactic| first
    | exact run_tt
    | exact run_eq _ _ rfl
    | refine run_bind fun _ => ?_
    | refine run_pop rfl ?_
    | refine run_imp ?_
    | (apply run_local; (· dc_rhs); (· dc_set)))

/-- A write to memory, by the equation that says it returns. -/
macro "dc_write " h:term : tactic =>
  `(tactic| refine run_write (by dc_ev) (by dc_ev) $h ?_)
/-- A storage saved into, by the write's equation. -/
macro "dc_save " h:term : tactic =>
  `(tactic| refine run_storage (ev_save (by dc_ev) (by dc_ev) $h) ?_)
/-- `delete`, by its equation. -/
macro "dc_delete " h:term : tactic =>
  `(tactic| refine run_storage (ev_delAt (by dc_ev) $h) ?_)

/-- As many steps as the hypotheses allow. -/
macro "dc_walk" : tactic => `(tactic| repeat dc_step)

/-- The indices the four functions write. -/
def n0 : PrimTy.uint.Denote := ⟨0, by decide⟩
def n1 : PrimTy.uint.Denote := ⟨1, by decide⟩

/-- The storage cubes of the four functions. -/
theorem hD : Solkey.Taclets.NestedArrays.rootType "dfd" = some Cube := rfl
theorem hT : Solkey.Taclets.NestedArrays.rootType "dfdTarget" = some Cube := rfl

/-- A leaf as a run from any storage, memory and locals. -/
theorem valid_of_run {φ : Fml C []} (h : ∀ st M ℓ, Run st M ℓ φ) : φ.Valid := fun σ =>
  h _ _ _ σ ⟨rfl, rfl, rfl⟩

end Solidity.DynamicCube
