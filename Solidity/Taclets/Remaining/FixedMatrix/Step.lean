import Solidity.Taclets.Remaining.FixedMatrix.Attr
import Solidity.Taclets.Remaining.FixedMatrix.Memory
import Solidity.Taclets.Remaining.FixedMatrix.Dynamic

/-! # Stepping a leaf through its updates

`matrix_go [facts]` evaluates the first update of a leaf by the closer's evaluation equations
and the given facts, and goes to a state known by its storage (`hst`), its locals (`hloc`) and
what its memory reads (`hmem`) only, so a step's cost does not grow with the steps before it.
The other tactics are a step each: an element written or read, by `StorageMatrix` and
`MemMatrix`. -/

namespace Solidity.FixedMatrix

/-- The indices `0` and `1`. -/
abbrev u0 : PrimTy.uint.Denote := ⟨0, by decide⟩
abbrev u1 : PrimTy.uint.Denote := ⟨1, by decide⟩
/-- A `uint` literal. -/
abbrev word (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

theorem MemMatrix.of_eq {H H' : HTy} {μ : Grown H (fun _ => Unit)} {μ' : Grown H' (fun _ => Unit)}
    {p : PrimTy} {n k m : Nat} {row : PrimTy.uint.Denote → Nat}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : MemMatrix (n := n) (k := k) μ m row cell)
    (e : ∀ {T : Ty} (a : MAddrT T), μ'.readId a = μ.readId a) :
    MemMatrix (n := n) (k := k) μ' m row cell :=
  ⟨fun i hi => (e _).trans (h.rows i hi), fun i j hi hj => (e _).trans (h.cells i j hi hj), h.root⟩

theorem MemMatrix.cell_eq {H : HTy} {μ : Grown H (fun _ => Unit)} {p : PrimTy} {n k m : Nat}
    {row : PrimTy.uint.Denote → Nat}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : MemMatrix (n := n) (k := k) μ m row cell) {i j : PrimTy.uint.Denote} {v : p.Denote}
    (hi : i.1.toNat < n) (hj : j.1.toNat < k) (e : cell i j = v) :
    μ.readId (slot (.prim p) k (row i) j) = some v :=
  (h.cells i j hi hj).trans (congrArg some e)

theorem StorageMatrix.cell_eq {C : Contract} {p : PrimTy} {R : RefTy} {n k : Nat} {st : Storage C}
    {r : SRef C (.ref R)} {a : ArrTy R (.ref (Row p k))}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : StorageMatrix st r a n cell) {i j : PrimTy.uint.Denote} {v : p.Denote}
    (hi : i.1.toNat < n) (hj : j.1.toNat < k) (e : cell i j = v) :
    st.find (cellRef r a i j) = some (.prim v) := by
  rw [h.cells i j hi hj, e]

/-- The memory matrix, read in the state of the goal. -/
theorem carry {C : Contract} {Γ : Ctx} {σ : State C Γ} {φ : Fml C Γ} {H : HTy}
    {μ : Grown H (fun _ => Unit)}
    {p : PrimTy} {n k m : Nat} {row : PrimTy.uint.Denote → Nat}
    {cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote}
    (h : MemMatrix (n := n) (k := k) μ m row cell)
    (e : ∀ {T : Ty} (a : MAddrT T), σ.glob.memT.readId a = μ.readId a)
    (φh : MemMatrix (n := n) (k := k) σ.glob.memT m row cell → holds σ φ) : holds σ φ :=
  φh (h.of_eq e)

/-- An assertion `x == v` of a word that is `v`. -/
theorem eqB_self (h : BinOp.eqB.accepts .uint = true) (x : PrimTy.uint.Denote) :
    binopT .eqB h x (some x) = some true := by
  rw [CloseS.binopT_uint]
  simp only [BinOp.evalNum, decide_true, Option.bind_some]

theorem eval_fixedCopy {C : Contract} {Γ : Ctx} (σ : State C Γ) {E : Ty} {n : Nat} {R : RefTy}
    (c : FixedCopy E n R) (v : Tm C Γ (.sv (.ref (.fixed E n)))) :
    (Tm.app1 (.fixedCopy c) v).eval σ = (v.eval σ).map c.apply := rfl

attribute [matrix_eval]
  applyV_nil CloseS.applyV_snoc CloseS.applyV_decl CloseS.applyV_pop CloseS.applyV_drop
  CloseS.elem_local CloseS.elem_storage CloseS.elem_memory CloseS.glob_storageE
  CloseS.glob_memoryE Rhs.eval_val CloseS.rhs_path CloseS.rhs_mref CloseS.rhs_store
  CloseS.push_here CloseS.push_there CloseS.set_push_here CloseS.set_push_there
  CloseS.drop_refl' CloseS.drop_push' CloseS.thin_refl' CloseS.thin_keep' CloseS.thin_drop'
  CloseS.wk_refl CloseS.wk_keep_here CloseS.wk_keep_there CloseS.wk_drop Idx.ext_refl_eq
  CloseS.ext_push State.locV_push State.locV_setLocal State.locV_drop State.locV_thin
  CloseS.Landed.locV_eq CloseS.glob_storage CloseS.push_storage CloseS.Landed.storage_eq
  CloseS.withStorage_storage CloseS.withMem_storage CloseS.globG_val CloseS.eval_pvV
  CloseS.eval_pvP CloseS.eval_pvI CloseS.eval_root CloseS.eval_mtSt CloseS.eval_at
  CloseS.eval_len CloseS.eval_extend CloseS.eval_mat CloseS.eval_addM CloseS.eval_alloc
  CloseS.eval_iread CloseS.eval_copy CloseS.eval_copySt CloseS.eval_sval Tm.eval_storage
  Tm.eval_memory Tm.eval_lit Tm.eval_save Tm.eval_write Tm.eval_find Tm.eval_sfind
  SVal.view_prim eqB_self Tm.eval_delAt Tm.eval_pushSlot Tm.eval_read Tm.eval_copyMem
  Tm.eval_sval Tm.eval_mval Tm.eval_ref Tm.eval_binop CloseS.readT_prim CloseS.readT_ident
  CloseS.vden_val CloseS.vden_alias CloseS.vden_mem CloseS.ofLit_uint Option.bind_some
  Option.map_some Option.bind_eq_bind Option.map_eq_map eval_fixedCopy

/-- `new p[k][n]` in memory: a matrix of distinct rows. -/
theorem alloc_matrix {H : HTy} {p : PrimTy} {n k : Nat} (m : Grown H (fun _ => Unit))
    (hT : (Ty.ref (MatTy p n k)).mapFree = true) :
    ∃ row, ∃ cell : PrimTy.uint.Denote → PrimTy.uint.Denote → p.Denote,
      MemMatrix (p := p) (n := n) (k := k) (m.then (m.heap.allocDefault (MatTy p n k) hT))
        (m.heap.allocDefault (MatTy p n k) hT).val.id row cell ∧
      ∀ i i', i.1.toNat < n → i'.1.toNat < n → row i = row i' → i = i' := by
  obtain ⟨cell, hc⟩ := holds_of_value (SVal.dflt (.ref (MatTy p n k)))
  obtain ⟨row, h⟩ := copySt_matrix m _ hT hc
  exact ⟨row, cell, h⟩

/-- An update evaluated, and the state it lands on, by what a leaf reads of it. -/
theorem land {C : Contract} {Γ Δ : Ctx} {σ₀ : State C Γ} {md : Modality} {U : Upd C Γ Δ}
    {g : GlobT C σ₀.H} {ℓ : LocsV C Δ} {φ : Fml C Δ} (e : U.applyV σ₀ = some (g, ℓ))
    (h : ∀ σ : State C Δ, σ.storage = g.1.storage → σ.locV = ℓ →
      (∀ {T : Ty} (a : MAddrT T), σ.glob.memT.readId a = g.1.memT.readId a) → holds σ φ) :
    holds σ₀ (.upd md U φ) := by
  have k : CloseS.LandedRest φ (g, ℓ) := fun x =>
    h x.val x.storage_eq x.locV_eq fun a => x.memT_readId a
  refine (CloseS.holds_upd _ _ _ _).2 (.inl ?_)
  rw [e]
  cases md <;> exact k

theorem u0_ne : (u0 = u1) = False := eq_false (by decide)
theorem u1_ne : (u1 = u0) = False := eq_false (by decide)

set_option hygiene false in
/-- A leaf's first state. -/
scoped macro "matrix_start" : tactic => `(tactic| (
    intro σ _ _
    obtain ⟨st₀, hst⟩ : ∃ st, σ.storage = st := ⟨_, rfl⟩
    obtain ⟨_, hloc⟩ : ∃ ℓ, σ.locV = ℓ := ⟨_, rfl⟩))

/-- The locals an update declares. -/
scoped macro "matrix_intro" : tactic => `(tactic| repeat with_reducible (first
  | refine (CloseS.holds_bind_val _ _ _ _ _).2 fun _ => ?_
  | refine (CloseS.holds_bind_alias _ _ _ _ _).2 fun _ => ?_
  | refine (CloseS.holds_bind_mem _ _ _ _ _).2 fun _ => ?_))

set_option hygiene false in
/-- One update evaluated, by the facts given. -/
scoped macro "matrix_go" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
    matrix_intro
    refine land (by simp only [matrix_eval, hst, hloc, $ts,*]; exact rfl) fun _ hst' hloc' hmem => ?_
    simp only [CloseS.withStorage_storage, CloseS.withMem_storage, CloseS.globG_val,
      CloseS.glob_storage, CloseS.push_storage, hst] at hst'
    clear hst hloc
    have hst := hst'
    have hloc := hloc'
    clear hst' hloc'))

set_option hygiene false in
/-- The memory matrix `M` in the state an update lands on. -/
scoped macro "matrix_keep " M:ident : tactic =>
  `(tactic| (refine carry $M (fun _ => hmem _) fun $M => ?_; clear hmem))

/-- The memory matrix `M` past the locals an update declares. -/
scoped macro "matrix_push " M:ident : tactic =>
  `(tactic| (matrix_intro; refine carry $M (fun _ => rfl) fun $M => ?_))

/-- `r[i][j] = v`, the storage matrix `S` before and after. -/
scoped macro "matrix_save " S:ident i:term:max j:term:max v:term:max : tactic => `(tactic| (
    have h1 := ($S).at1 (i := $i) (by decide)
    have h2 := ($S).at2 (i := $i) (j := $j) (by decide) (by decide)
    obtain ⟨_, hs, $S⟩ := ($S).write (i := $i) (j := $j) (by decide) (by decide) $v
    matrix_go [h1, h2, hs]))

/-- `m[i][j] = v`, the memory matrix `M` before and after. -/
scoped macro "matrix_write " M:ident i:term:max j:term:max v:term:max : tactic => `(tactic| (
    matrix_push $M
    have h1 := ($M).rows $i (by decide)
    obtain ⟨_, hs, $M⟩ := ($M).write (i := $i) (j := $j) (by decide) (by decide) $v
    try simp only [u0_ne, u1_ne, eq_self, if_true, if_false] at h1 hs
    matrix_go [h1, hs]
    matrix_keep $M))

/-- The value of an element, by the writes it is after. -/
scoped macro "matrix_cell" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [u0_ne, u1_ne, eq_self, and_true, and_false, and_self, true_and, false_and, if_true,
    if_false, $ts,*])

/-- `assert(m[i][j] == v)`. -/
scoped macro "matrix_read " M:ident i:term:max j:term:max v:term:max "[" ts:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => `(tactic| (
    matrix_push $M
    have h1 := ($M).rows $i (by decide)
    have h2 := ($M).cell_eq (i := $i) (j := $j) (v := $v) (by decide) (by decide)
      (by matrix_cell [$ts,*])
    try simp only [u0_ne, u1_ne, eq_self, if_true, if_false] at h1 h2
    matrix_go [h1, h2]
    matrix_keep $M))

/-- `assert(r[i][j] == v)`. -/
scoped macro "matrix_find " S:ident i:term:max j:term:max v:term:max : tactic => `(tactic| (
    have h1 := ($S).at1 (i := $i) (by decide)
    have h2 := ($S).at2 (i := $i) (j := $j) (by decide) (by decide)
    have h3 := ($S).cell_eq (i := $i) (j := $j) (v := $v) (by decide) (by decide)
      (by matrix_cell [])
    matrix_go [h1, h2, h3]))

/-- `matrix_save` and `matrix_find` where the memory matrix `M` is kept. -/
scoped macro "matrix_save " S:ident i:term:max j:term:max v:term:max " keeping " M:ident : tactic =>
  `(tactic| (matrix_push $M; matrix_save $S $i $j $v; matrix_keep $M))
scoped macro "matrix_find " S:ident i:term:max j:term:max v:term:max " keeping " M:ident : tactic =>
  `(tactic| (matrix_push $M; matrix_find $S $i $j $v; matrix_keep $M))

set_option hygiene false in
/-- What an assertion leaves: its condition, or the rest after it. -/
scoped macro "matrix_check" : tactic => `(tactic|
  first
    | exact fun _ => trivial
    | intro _
    | (simp only [close_rw_s, hloc]; done))

set_option hygiene false in
/-- `new uint[2][2]` in memory, the matrix `M`, its rows distinct (`r01`, `r10`). -/
scoped macro "matrix_new " M:ident : tactic => `(tactic| (
    matrix_go []
    obtain ⟨row, _, $M, hr⟩ := alloc_matrix (p := .uint) (n := 2) (k := 2) σ.glob.memT rfl
    have r01 : (row u0 = row u1) = False :=
      eq_false fun e => absurd (hr _ _ (by decide) (by decide) e) (by decide)
    have r10 : (row u1 = row u0) = False :=
      eq_false fun e => absurd (hr _ _ (by decide) (by decide) e) (by decide)
    matrix_keep $M))

/-- `r = m` of a fixed matrix, `S` after it. -/
scoped macro "matrix_copy " S:ident M:ident : tactic => `(tactic| (
    obtain ⟨_, hw, -⟩ := ($S).whole (by decide) (by decide)
    obtain ⟨_, hc, h⟩ := ($M).copyMem (by decide)
    obtain ⟨_, hs, $S⟩ := write_matrix hw h
    matrix_go [hc, hs]
    matrix_keep $M))

end Solidity.FixedMatrix
