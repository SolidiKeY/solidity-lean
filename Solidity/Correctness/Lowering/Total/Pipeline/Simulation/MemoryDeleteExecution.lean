import Solidity.Semantics.Ends
import Solidity.Semantics.RunFuel

/-! Exact target memory deletion equations. These equations do not assert Source
correspondence. Address premises name evaluator results, never a complete run. -/
namespace Solidity.Correctness.Lowering.Total.Pipeline.Simulation.MemoryDeleteExecution

variable {C : Contract} {Γ : Ctx}

/-- A memory variable is rebound to a freshly allocated default, even if unset. -/
theorem deleteMem_var {R : RefTy} (i : Idx Γ (.mem R))
    (hm : (Ty.ref R).mapFree = true) (σ : State C Γ) :
    TRun.deleteMem (.var i hm) σ =
      let g := σ.allocDefaultG R hm
      .ok ⟨g.st.setLocal i (some g.val), g.ext⟩ := rfl

/-- Address evaluation precedes clearing and any allocation. -/
theorem deleteMem_loc {T : Ty} (l : MLoc C Γ T) (σ : State C Γ) :
    TRun.deleteMem (.loc l) σ = (l.addrT σ >>= fun a => TRun.clearT σ a l.mapFree) := rfl

/-- The primitive default write keeps the original heap typing and extension. -/
theorem clearT_prim {p : PrimTy} (σ : State C Γ) (a : MAddr σ.H (.prim p)) :
    TRun.clearT σ a rfl = match σ.heap.writeAddr a (PrimTy.dflt p) with
      | none => .error .revert
      | some hp => .ok ⟨σ.withHeap hp, List.prefix_refl _⟩ := by
  cases h : σ.heap.writeAddr a (PrimTy.dflt p) <;> simp only [TRun.clearT, h, TRes.ofOpt] <;> rfl

/-- Reference clearing allocates first and writes through the weakened address.
The returned extension is exactly the allocation's extension. -/
theorem clearT_ref {R : RefTy} (σ : State C Γ) (a : MAddr σ.H (.ref R))
    (hm : (Ty.ref R).mapFree = true) :
    TRun.clearT σ a hm =
      let g := σ.allocDefaultG R hm
      match g.st.heap.writeAddr (a.wk g.ext) g.val with
      | some hp => .ok ⟨g.st.withHeap hp, g.ext⟩
      | none => .error .revert := by
  simp only [TRun.clearT]
  split <;> rename_i hw <;> rw [hw]

/-- Indexed addresses evaluate the receiver before the index. Bounds are checked
by the later heap operation, not by this address constructor. -/
theorem addr_index {R : RefTy} {T : Ty} (arr : ArrTy R T) (b : MPath C Γ (.ref R))
    (i : Val C Γ .uint) (σ : State C Γ) :
    (MLoc.index arr b i).addrT σ = (do
      let r ← b.mvalT σ
      let k ← i.evalT σ
      pure (.index r arr k)) := rfl

/-- Field address evaluation reads only the receiver. -/
theorem addr_field {s f : Name} {T : Ty} (b : MPath C Γ (.ref (.struct s)))
    (h : Semantics.lookupBy f (Semantics.structDef s) = some T) (σ : State C Γ) :
    (MLoc.field b f h).addrT σ = (b.mvalT σ >>= fun r => pure (.field r h)) := rfl

/-- A named successful address evaluation leaves precisely the clearing step. -/
theorem deleteMem_addr_ok {T : Ty} {l : MLoc C Γ T} {σ : State C Γ}
    {a : MAddr σ.H T} (ha : l.addrT σ = .ok a) :
    TRun.deleteMem (.loc l) σ = TRun.clearT σ a l.mapFree := by
  rw [deleteMem_loc, ha]; rfl

/-- Address failure is propagated before any default allocation or heap write. -/
theorem deleteMem_addr_error {T : Ty} {l : MLoc C Γ T} {σ : State C Γ} {e : THalt}
    (ha : l.addrT σ = .error e) : TRun.deleteMem (.loc l) σ = .error e := by
  rw [deleteMem_loc, ha]; rfl

/-- Exact primitive addressed success, including the complete state and witness. -/
theorem deleteMem_prim_ok {p : PrimTy} {l : MLoc C Γ (.prim p)} {σ : State C Γ}
    {a : MAddr σ.H (.prim p)} {hp : Heap σ.H}
    (ha : l.addrT σ = .ok a) (hw : σ.heap.writeAddr a (PrimTy.dflt p) = some hp) :
    TRun.deleteMem (.loc l) σ = .ok ⟨σ.withHeap hp, List.prefix_refl _⟩ := by
  rw [deleteMem_addr_ok ha, clearT_prim, hw]

/-- A primitive addressed write can fail after successful address evaluation. -/
theorem deleteMem_prim_write_error {p : PrimTy} {l : MLoc C Γ (.prim p)} {σ : State C Γ}
    {a : MAddr σ.H (.prim p)} (ha : l.addrT σ = .ok a)
    (hw : σ.heap.writeAddr a (PrimTy.dflt p) = none) :
    TRun.deleteMem (.loc l) σ = .error .revert := by
  rw [deleteMem_addr_ok ha, clearT_prim, hw]

/-- Reference addressed success retains allocation, weakened write and full state. -/
theorem deleteMem_ref_ok {R : RefTy} {l : MLoc C Γ (.ref R)} {σ : State C Γ}
    {a : MAddr σ.H (.ref R)} (ha : l.addrT σ = .ok a)
    (hp : Heap (σ.allocDefaultG R l.mapFree).st.H)
    (hw : (σ.allocDefaultG R l.mapFree).st.heap.writeAddr
      (a.wk (σ.allocDefaultG R l.mapFree).ext) (σ.allocDefaultG R l.mapFree).val = some hp) :
    TRun.deleteMem (.loc l) σ =
      .ok ⟨(σ.allocDefaultG R l.mapFree).st.withHeap hp, (σ.allocDefaultG R l.mapFree).ext⟩ := by
  rw [deleteMem_addr_ok ha, clearT_ref]; dsimp only; rw [hw]

/-- Reference write failure occurs after allocation, but returns only the halt. -/
theorem deleteMem_ref_write_error {R : RefTy} {l : MLoc C Γ (.ref R)} {σ : State C Γ}
    {a : MAddr σ.H (.ref R)} (ha : l.addrT σ = .ok a)
    (hw : (σ.allocDefaultG R l.mapFree).st.heap.writeAddr
      (a.wk (σ.allocDefaultG R l.mapFree).ext) (σ.allocDefaultG R l.mapFree).val = none) :
    TRun.deleteMem (.loc l) σ = .error .revert := by
  rw [deleteMem_addr_ok ha, clearT_ref]; dsimp only; rw [hw]

/-- Field writes cannot fail, unlike indexed writes. -/
theorem field_write_ne_none {H : HTy} {s f : Name} {T : Ty} (hp : Heap H)
    (r : HRef H (.struct s)) (h : Semantics.lookupBy f (Semantics.structDef s) = some T)
    (v : MVal H T) : hp.writeAddr (.field r h) v ≠ none := by
  simp only [Heap.writeAddr, reduceCtorEq, ne_eq, not_false_eq_true]

/-- Allocation weakening preserves field addresses, so the reference field write
also cannot fail after allocating its default object. -/
theorem ref_field_write_ne_none {s f : Name} {R : RefTy} (σ : State C Γ)
    (r : HRef σ.H (.struct s))
    (h : Semantics.lookupBy f (Semantics.structDef s) = some (.ref R))
    (hm : (Ty.ref R).mapFree = true) :
    let g := σ.allocDefaultG R hm
    g.st.heap.writeAddr ((MAddr.field r h).wk g.ext) g.val ≠ none := by
  dsimp only [MAddr.wk]
  exact field_write_ne_none _ _ _ _

/-- Clearing has only successful results and reverts. -/
theorem clearT_revertOnly {T : Ty} (σ : State C Γ) (a : MAddr σ.H T)
    (hm : T.mapFree = true) : (TRun.clearT σ a hm).RevertOnly := by
  cases T with
  | prim p =>
    rw [clearT_prim]
    cases σ.heap.writeAddr a (PrimTy.dflt p) <;> intro e he <;> cases he <;> rfl
  | ref R =>
    rw [clearT_ref]
    dsimp only
    split <;> intro e he <;> cases he <;> rfl

/-- The memory deletion atom cannot exhaust or diverge. -/
theorem deleteMem_ends {T : Ty} (p : MPath C Γ T) (σ : State C Γ) :
    (TRun.deleteMem p σ).Ends := by
  cases p with
  | var i hm => exact (TRes.RevertOnly.ok _).ends
  | loc l => exact ((MLoc.addrT_revertOnly σ l).bind fun a => clearT_revertOnly σ a l.mapFree).ends

/-- Variable deletion under a larger local context reuses the allocation lift law;
background locals are weakened along the allocation extension. -/
theorem deleteMem_var_lift {Δ : Ctx} {R : RefTy} (h : Thin Γ Δ) (σ : State C Γ)
    (d : TEnv C σ.H Δ) (i : Idx Γ (.mem R)) (hm : (Ty.ref R).mapFree = true) :
    TRun.deleteMem (.var (i.wk h) hm) (σ.lift h d) =
      let g := Grew.lift h d (σ.allocDefaultG R hm)
      .ok ⟨g.st.setLocal (i.wk h) (some g.val), g.ext⟩ := by
  rw [deleteMem_var, State.allocDefaultG_lift]

/-- Addressed deletion under context extension uses the existing address and
clearing weakening laws; no new allocation or weakening semantics are defined. -/
theorem deleteMem_loc_lift {Δ : Ctx} {T : Ty} (h : Thin Γ Δ) (σ : State C Γ)
    (d : TEnv C σ.H Δ) (l : MLoc C Γ T) :
    TRun.deleteMem (.loc (l.wk h)) (σ.lift h d) =
      (l.addrT σ >>= fun a => liftedT h d (TRun.clearT σ a l.mapFree)) := by
  rw [deleteMem_loc, MLoc.addrT_wk]
  simp only [clearT_lift]
  rfl

/-- The statement executor uses the same atom, retaining its default-validity proof. -/
theorem stmt_run {T : Ty} (p : MPath C Γ T) (hd : T.defaultOkS = true) (σ : State C Γ) :
    Stmt.run σ (.deleteMem p hd) = TRun.deleteMem p σ := rfl

/-- Loop fuel does not charge or alter the deletion atom, even at zero fuel. -/
theorem stmt_runF {T : Ty} (p : MPath C Γ T) (hd : T.defaultOkS = true)
    (n : Nat) (σ : State C Γ) :
    Stmt.runF n (.deleteMem p hd) σ = TRun.deleteMem p σ := rfl

end Solidity.Correctness.Lowering.Total.Pipeline.Simulation.MemoryDeleteExecution
