import Solidity.WordLevel.Extension.LocalArithmetic
import Solidity.WordLevel.Extension.IntrinsicRun
import Solidity.Evm.Correct

/-!
Moves between typed locals and storage scalars. A load is `WStmt.set` of a compiled read; a
store has the shape of `TStmt.compile` at a write, whose temporary is cell `tmp = 0`, so the
store theorems take a positive frame base.
-/

namespace Solidity.WordLevel

open Solidity.Goals.Shrink

variable {C : Contract} {H : HTy} {Γ : Ctx} {base : Nat} {env : TEnv C H Γ}
  {ws : WState} {m : Evm.Machine} {σ : Storage C} {p : PrimTy}

/-- `x = q;` -/
def loadLocal (G : Geometry) (P : Params) (base : Nat) (x : Idx Γ (.val p)) (q : TPath C p) :
    WStmt := .set (Evm.lvl base x) ((TExpr.read q).compile G P)

/-- `q = x;`, through the temporary cell. -/
def storeLocal (G : Geometry) (P : Params) (base : Nat) (q : TPath C p) (x : Idx Γ (.val p)) :
    WStmt := .seq (.set tmp (.var (Evm.lvl base x))) (.store 32 (q.loc G P) (.var tmp))

theorem LocalRel.set_tmp (hb : 0 < base) (h : LocalRel base env ws) (v : Nat) :
    LocalRel base env
      { ws with locals := fun x => if x = tmp then v else ws.locals x } := fun q i => by
  have : Evm.lvl base i ≠ tmp := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb (Evm.le_lvl base i))
  simp only [if_neg this]; exact h q i

variable {V : LayoutView} (hg : V.Geometric) (P : Params)

include hg in
/-- **Load.** -/
theorem load_local (hf : Frag C) (hr : Rel V.geometry P C σ ws.phys)
    (hl : LocalRel base env ws) (hm : SimB ws m) (x : Idx Γ (.val p)) (q : TPath C p) :
    ∃ ws' m', (loadLocal V.geometry P base x q).run V.geometry P ws = some ws' ∧
      Evm.run (loadLocal V.geometry P base x q).toEvm m = .ok m' 0 ∧
      Assigned base (TEnv.set x (q.get σ) env) (Evm.lvl base x) ws ws' m m' :=
  local_set_evm hl hm hg P x (q.get σ) (TStmt.compile_words hg P hf (.write q (.read q))).1
    (TExpr.compile_eval V.geometry P hf hr ws.locals (.read q))

include hg in
/-- **Store.** Only the temporary cell changes among the word locals and memory cells. -/
theorem store_local (hf : Frag C) (hb : 0 < base) (hr : Rel V.geometry P C σ ws.phys)
    (hl : LocalRel base env ws) (hm : SimB ws m) (q : TPath C p) (x : Idx Γ (.val p)) :
    ∃ ws' m', (storeLocal V.geometry P base q x).run V.geometry P ws = some ws' ∧
      Evm.run (storeLocal V.geometry P base q x).toEvm m = .ok m' 0 ∧
      LocalRel base env ws' ∧ SimB ws' m' ∧
      Rel V.geometry P C (q.set (TEnv.get x env) σ) ws'.phys ∧ m'.stack = m.stack ∧
      ∀ y, y ≠ tmp → ws'.locals y = ws.locals y ∧ m'.mem y = m.mem y := by
  obtain ⟨n, hw, hr'⟩ : ∃ n, V.geometry.write P (.scalar 32) (q.loc V.geometry P)
      (.leaf (PrimTy.word p (TEnv.get x env))) ws.phys = some n ∧
        Rel V.geometry P C (q.set (TEnv.get x env) σ) n :=
    ⟨_, TPath.write_rel hg P hf hr q (TEnv.get x env)⟩
  have hrun : (storeLocal V.geometry P base q x).run V.geometry P ws = some
      ⟨fun y => if y = tmp then PrimTy.word p (TEnv.get x env) else ws.locals y, n⟩ := by
    simp only [storeLocal, WStmt.run, hl p x, Option.map_some, Option.bind_some, WExpr.eval,
      if_true, Option.bind_eq_bind, hw]
    rfl
  have hwords : (storeLocal V.geometry P base q x).Words :=
    ⟨trivial, (TStmt.compile_words hg P hf (.write q (.read q))).2⟩
  obtain ⟨ws', m', hrun', hc, hs, hk⟩ := WStmt.toEvm_run hg P _ hwords ws m hm
  obtain rfl := Option.some.inj (hrun.symm.trans hrun')
  refine ⟨_, m', hrun, ?_, (hl.set_tmp hb _).of_locals rfl, hs, hr', hk, fun y hy => ?_⟩
  · simpa only [List.append_nil, Evm.exec_nil] using hc []
  · exact ⟨if_neg hy, by rw [hs.locals, hm.locals]; simp only [if_neg hy]⟩

/-- `x = q; dst = lhs op rhs; q' = dst;` at the word level. -/
def runLoadBinStore (G : Geometry) (P : Params) (base : Nat) (op : BinOp)
    (hacc : op.accepts p = true) (x : Idx Γ (.val p)) (q : TPath C p)
    (dst : Idx Γ (.val (op.ret p))) (lhs rhs : Idx Γ (.val p)) (q' : TPath C (op.ret p))
    (ws : WState) : Option WState :=
  ((loadLocal G P base x q).run G P ws).bind fun ws₁ =>
    (runLocalBin p op hacc (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs) ws₁).bind
      ((storeLocal G P base q' dst).run G P)

def loadBinStoreCode (G : Geometry) (P : Params) (base : Nat) (op : BinOp)
    (x : Idx Γ (.val p)) (q : TPath C p) (dst : Idx Γ (.val (op.ret p)))
    (lhs rhs : Idx Γ (.val p)) (q' : TPath C (op.ret p)) : List Evm.Instr :=
  (loadLocal G P base x q).toEvm ++
    (localBinCode p op (Evm.lvl base dst) (Evm.lvl base lhs) (Evm.lvl base rhs) ++
      (storeLocal G P base q' dst).toEvm)

include hg in
/-- **Load, operate, store.** The operator reads the environment after the load. When it fails
the word run has no result and the code reverts; otherwise its value `v` is in `dst` and at
`q'`. Any of `x`, `dst`, `lhs`, `rhs` may be the same local. -/
theorem load_bin_store (hf : Frag C) (hb : 0 < base) (hr : Rel V.geometry P C σ ws.phys)
    (hl : LocalRel base env ws) (hm : SimB ws m) {op : BinOp}
    (hop : Evm.binInFrag op p = true) (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (x : Idx Γ (.val p)) (q : TPath C p)
    (dst : Idx Γ (.val (op.ret p))) (lhs rhs : Idx Γ (.val p)) (q' : TPath C (op.ret p)) :
    match op.evalT hacc (TEnv.get lhs (TEnv.set x (q.get σ) env))
        (TEnv.get rhs (TEnv.set x (q.get σ) env)) with
    | none => runLoadBinStore V.geometry P base op hacc x q dst lhs rhs q' ws = none ∧
        Evm.run (loadBinStoreCode V.geometry P base op x q dst lhs rhs q') m = .revert
    | some v => ∃ ws' m',
        runLoadBinStore V.geometry P base op hacc x q dst lhs rhs q' ws = some ws' ∧
        Evm.run (loadBinStoreCode V.geometry P base op x q dst lhs rhs q') m = .ok m' 0 ∧
        LocalRel base (TEnv.set dst v (TEnv.set x (q.get σ) env)) ws' ∧ SimB ws' m' ∧
        Rel V.geometry P C (q'.set v σ) ws'.phys ∧ m'.stack = m.stack := by
  obtain ⟨w₁, m₁, r₁, c₁, l₁, s₁, p₁, _, k₁, _⟩ := load_local hg P hf hr hl hm x q
  have hbin := local_bin_assign l₁ s₁ hop hand hor hacc dst lhs rhs
  simp only [runLoadBinStore, loadBinStoreCode, r₁, Option.bind_some, Evm.run_append_ok c₁]
  split at hbin <;> rename_i heq <;> simp only [heq]
  · exact ⟨by rw [hbin.1]; rfl, Evm.run_append_revert hbin.2⟩
  · obtain ⟨w₂, m₂, r₂, c₂, l₂, s₂, p₂, _, k₂, _⟩ := hbin
    obtain ⟨w₃, m₃, r₃, c₃, l₃, s₃, h₃, k₃, _⟩ :=
      store_local hg P hf hb (p₂ ▸ p₁ ▸ hr) l₂ s₂ q' dst
    rw [TEnv.get_set] at h₃
    exact ⟨w₃, m₃, by rw [r₂]; exact r₃, by rw [Evm.run_append_ok c₂]; exact c₃,
      l₃, s₃, h₃, k₃.trans (k₂.trans k₁)⟩

/-- The same three statements as an intrinsic program. -/
def loadBinStoreProg (op : BinOp) (hacc : op.accepts p = true) (x : Idx Γ (.val p))
    (q : TPath C p) (dst : Idx Γ (.val (op.ret p))) (lhs rhs : Idx Γ (.val p))
    (q' : TPath C (op.ret p)) : Prog C Γ Γ :=
  .cons (.assignLocal x (.read q.toLoc))
    (.cons (.assignLocal dst (.binop op hacc rfl (.simple (.local lhs)) (.simple (.local rhs))))
      (.cons (.assign q'.toLoc (.val (.simple (.local dst)))) .nil))

/-- The intrinsic run in the functions of `load_bin_store`: `TPath.get`, `TEnv.set`,
`BinOp.evalT` and `TPath.set`. -/
theorem loadBinStoreProg_run (τ : State C Γ) {op : BinOp} (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (x : Idx Γ (.val p)) (q : TPath C p)
    (dst : Idx Γ (.val (op.ret p))) (lhs rhs : Idx Γ (.val p)) (q' : TPath C (op.ret p)) :
    Prog.run τ (loadBinStoreProg op hacc x q dst lhs rhs q') =
      match op.evalT hacc (TEnv.get lhs (TEnv.set x (q.get τ.storage) τ.env))
        (TEnv.get rhs (TEnv.set x (q.get τ.storage) τ.env)) with
      | none => .error .revert
      | some v => .ok ⟨((τ.setLocal x (q.get τ.storage)).setLocal dst v).withStorage
          (q'.set v τ.storage), List.prefix_refl _⟩ := by
  have h₁ : Stmt.run τ (.assignLocal x (.read q.toLoc)) =
      .ok ⟨τ.setLocal x (q.get τ.storage), List.prefix_refl _⟩ := by
    show (do let v ← (TExpr.read q).toVal.evalT τ
             pure (⟨τ.setLocal x v, List.prefix_refl _⟩ : Out C τ.H Γ)) = _
    rw [TExpr.toVal_eval]; rfl
  have h₂ (ρ : State C Γ) : Stmt.run ρ (.assignLocal dst
        (.binop op hacc rfl (.simple (.local lhs)) (.simple (.local rhs)))) =
      (TRes.ofOpt (op.evalT hacc (TEnv.get lhs ρ.env) (TEnv.get rhs ρ.env))).map
        fun v => ⟨ρ.setLocal dst v, List.prefix_refl _⟩ := by
    have hs : op.shortT (TEnv.get lhs ρ.env : p.Denote) = none := by
      cases op <;> first | rfl | exact absurd rfl hand | exact absurd rfl hor
    show TRun.assignLocal dst _ ρ = _
    simp only [TRun.assignLocal, Val.evalT, Simple.evalT, ok_bind, hs]
    cases op.evalT hacc (TEnv.get lhs ρ.env) (TEnv.get rhs ρ.env) <;> rfl
  have h₃ (ρ : State C Γ) : Stmt.run ρ (.assign q'.toLoc (.val (.simple (.local dst)))) =
      .ok ⟨ρ.withStorage (q'.set (TEnv.get dst ρ.env) ρ.storage), List.prefix_refl _⟩ := by
    show (do let ref ← (q'.toLoc : Loc C Γ _).resolveT ρ
             let st ← TRes.ofOpt (ρ.storage.write ref (.prim (TEnv.get dst ρ.env)))
             pure (⟨ρ.withStorage st, List.prefix_refl _⟩ : Out C ρ.H Γ)) = _
    rw [TPath.resolve, ok_bind, TPath.write]; rfl
  have h₂' := h₂ (τ.setLocal x (q.get τ.storage))
  rw [loadBinStoreProg, Prog.run_cons_ok h₁]
  simp only [State.setLocal] at h₂' ⊢
  split <;> rename_i heq <;> rw [heq] at h₂'
  · rw [Evm.Prog.run_cons_error h₂']; rfl
  · rw [Prog.run_cons_ok h₂', Prog.run_cons_ok (h₃ _), Prog.run_nil]
    simp only [Except.map, TEnv.get_set]

include hg in
/-- **The intrinsic run, the word run and the EVM code agree**: either the intrinsic run and the
code revert and the word run has no result, or the final word state represents
the final typed environment and storage. -/
theorem loadBinStoreProg_evm (hf : Frag C) (hb : 0 < base) (τ : State C Γ)
    (hr : Rel V.geometry P C τ.storage ws.phys) (hl : LocalRel base τ.env ws) (hm : SimB ws m)
    {op : BinOp} (hop : Evm.binInFrag op p = true) (hand : op ≠ .and) (hor : op ≠ .or)
    (hacc : op.accepts p = true) (x : Idx Γ (.val p)) (q : TPath C p)
    (dst : Idx Γ (.val (op.ret p))) (lhs rhs : Idx Γ (.val p)) (q' : TPath C (op.ret p)) :
    match Prog.run τ (loadBinStoreProg op hacc x q dst lhs rhs q') with
    | .error e => e = .revert ∧
        runLoadBinStore V.geometry P base op hacc x q dst lhs rhs q' ws = none ∧
        Evm.run (loadBinStoreCode V.geometry P base op x q dst lhs rhs q') m = .revert
    | .ok o => ∃ ws' m',
        runLoadBinStore V.geometry P base op hacc x q dst lhs rhs q' ws = some ws' ∧
        Evm.run (loadBinStoreCode V.geometry P base op x q dst lhs rhs q') m = .ok m' 0 ∧
        LocalRel base o.st.env ws' ∧ SimB ws' m' ∧
        Rel V.geometry P C o.st.storage ws'.phys ∧ m'.stack = m.stack := by
  have h := load_bin_store hg P hf hb hr hl hm hop hand hor hacc x q dst lhs rhs q'
  rw [loadBinStoreProg_run τ hand hor]
  split at h <;> rename_i heq
  · simp only; exact ⟨trivial, h⟩
  · simp only; exact h

end Solidity.WordLevel
