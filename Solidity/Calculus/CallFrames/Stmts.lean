import Solidity.Calculus.CallFrames.Locals

/-!
# Statements of a checked callee, framed

Lemmas for some of the statements the check follows: `y = x++`, declarations of
value and storage locals, a storage local rebound, `y = xs.push()`,
`xs.push() ⊕= e`, `xs.push()++`, a call and a loop, and for the write that
`x ⊕= e`, `x++` and `xs.push(e)` end in.  Where the check accepts it, a run
writes the locations `A` only, and what the check knows of the locals after it
is true.  A call and a loop take this of their body.

The other statements (`l = e`, `delete`, `pop`, `if`, `require`, `assert`,
`revert`, a block, an assignment of a value local) have no lemma here.  They are
cases of the induction over `Stmt.flow`, which this module does not prove.
-/

namespace Solidity.CallFrames

open Semantics (Selector lookupBy structDef)

variable {C : Contract} {ps : Ctx}

variable {σ₀ : State C ps} {H : HTy}

/-! ## Statements -/

section Stmts

variable {A : List (Sym C ps)} {R : Option (List (Sym C ps))} {Γ : Ctx} {σ : State C Γ}
  {α : AbsEnv C ps Γ}

theorem check_some {β : Type} {b : Bool} {k : Option β} {x : β} (h : check b k = some x) :
    b = true ∧ k = some x := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem opStoreT_sound (op : BinOp) {p : PrimTy} {r : SRef C (.prim p)}
    {v : p.Denote} {o : Out C σ.H Γ} (ha : Agree σ₀ Γ α σ.env)
    (hr : ∃ s ∈ shapesOf σ₀ A, s.Covers r) (h : opStoreT σ op r v = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
  unfold opStoreT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨.withStorage (.save hr (TRes.ofOpt_ok hs)), ha⟩

theorem bumpStoreT_sound (op : IncDec) {p : PrimTy} {r : SRef C (.prim p)}
    {o : Out C σ.H Γ} {w : p.Denote} (ha : Agree σ₀ Γ α σ.env)
    (hr : ∃ s ∈ shapesOf σ₀ A, s.Covers r) (h : bumpStoreT σ op r = .ok (o, w)) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
  unfold bumpStoreT at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨.withStorage (.save hr (TRes.ofOpt_ok hs)), ha⟩

/-- A compound target's location is the location it writes. -/
theorem symO_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) :
    (∀ {p : PrimTy} (n : Name) (h : C.rootType n = some (.prim p)),
      ∀ z, symO α (.root n h) = some z →
        ∃ s, z.shape σ₀ = some s ∧ s.Fits (SRef.ofRoot (C := C) n h)) ∧
    (∀ {p : PrimTy} {s : Name} (b : SPath C Γ (.struct s)) (f : Name)
      (h : C.fieldType s f = some (.prim p)) {r}, (Loc.field b f h).resolveT σ = .ok r →
      ∀ z, symO α (.field b f h) = some z → ∃ s, z.shape σ₀ = some s ∧ s.Fits r) ∧
    (∀ {p k : PrimTy} {T : RefTy} (it : IndexTy T k (.prim p)) (b : SPath C Γ (.ref T))
      (i : Simple C Γ k) {r}, (Loc.index it b (.simple i)).resolveT σ = .ok r →
      ∀ z, symO α (.index it b i) = some z → ∃ s, z.shape σ₀ = some s ∧ s.Fits r) :=
  ⟨fun n h z hz => symL_sound hs ha (.root n h) rfl z hz,
    fun b f h _ hr z hz => symL_sound hs ha (.field b f h) hr z hz,
    fun it b i _ hr z hz => symL_sound hs ha (.index it b (.simple i)) hr z hz⟩

theorem flowO_store (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (op : BinOp) {p : PrimTy}
    (l : OpLoc C Γ p) {β : AbsEnv C ps Γ} (hf : flowO A α l = some β) {v : p.Denote}
    {o : Out C σ.H Γ} (h : l.storeT σ op v = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ β o.st.env := by
  cases l with
  | «local» i =>
    cases hf
    simp only [OpLoc.storeT] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, ha.set i (Abs.holds_unk (.val _) _)⟩
  | root r h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    exact opStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).1 r h')) h
  | field b f h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact opStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.1 b f h' hr)) h
  | index it b i =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.storeT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact opStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.2 it b i hr)) h
  | mfield => cases hf
  | mindex => cases hf

theorem flowO_bump (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (op : IncDec) {p : PrimTy}
    (l : OpLoc C Γ p) {β : AbsEnv C ps Γ} (hf : flowO A α l = some β) {w : p.Denote}
    {o : Out C σ.H Γ} (h : l.bumpT σ op = .ok (o, w)) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ β o.st.env := by
  cases l with
  | «local» i =>
    cases hf
    simp only [OpLoc.bumpT] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, ha.set i (Abs.holds_unk (.val _) _)⟩
  | root r h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    exact bumpStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).1 r h')) h
  | field b f h' =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact bumpStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.1 b f h' hr)) h
  | index it b i =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [OpLoc.bumpT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    exact bumpStoreT_sound op ha (inSet_sound hc ((symO_sound hs ha).2.2 it b i hr)) h
  | mfield => cases hf
  | mindex => cases hf

/-- What a storage local's right-hand side leaves, and the location it
names. -/
theorem flowRhs_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {T : RefTy} (r : ARhs C Γ T)
    {y : Option (Sym C ps)} (hf : flowRhs A R α r = some y) {st : Storage C}
    {ref : SRef C (.ref T)} (h : r.evalT σ = .ok (st, ref)) :
    FramedBy (shapesOf σ₀ A) σ.storage st ∧
      Abs.Holds σ₀ (H := σ.H) (.alias T) y (some ref) := by
  cases r with
  | path p =>
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.refl _ _, fun y r hy hr' => by cases hr'; exact symP_sound hs ha p hr y hy⟩
  | push b hd =>
    obtain ⟨hc, hf⟩ := check_some hf
    cases hf
    simp only [ARhs.evalT] at h
    obtain ⟨r, hr, h⟩ := tbind_ok_inv h
    split at h
    · cases h
    · obtain ⟨⟨st', n⟩, hp, h⟩ := tbind_ok_inv h
      cases h
      refine ⟨.pushPlace (inSet_sound hc (symP_sound hs ha b hr)) (TRes.ofOpt_ok hp),
        fun y r' hy hr' => ?_⟩
      cases hr'
      simp only [Option.map_eq_some_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact fits_snoc (Path.labels_index _ n) (fun _ h => by cases h)
        (symP_sound hs ha b hr z hz)

/-- `b.push(…)` into a covered array. -/
theorem push_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {E : Ty}
    (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) (hc : inSet A (symP α b) = true)
    {o : Out C σ.H Γ} (h : TRun.push b v σ = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
  simp only [TRun.push] at h
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h
  have key : ∀ x : Option (SVal E), (if σ.storage.full r then .error .exhausted else do
      let st ← TRes.ofOpt (σ.storage.push r fun slot => some (x.getD slot))
      pure ⟨σ.withStorage st, List.prefix_refl _⟩ : TRes (Out C σ.H Γ)) = .ok o →
      Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
    intro x h
    split at h
    · cases h
    obtain ⟨st, hst, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.withStorage (.push (inSet_sound hc (symP_sound hs ha b hr)) (TRes.ofOpt_ok hst)), ha⟩
  cases v with
  | none => exact key none h
  | some s =>
    obtain ⟨x, _, h⟩ := tbind_ok_inv h
    exact key (some x.strip) h

/-- The location of the slot a push appends is in the array. -/
theorem covers_slot {S : List Shape} {E : Ty} {r : SRef C (.ref (.array E))}
    (h : ∃ s ∈ S, s.Covers r) (n : PrimTy.uint.Denote) :
    ∃ s ∈ S, s.Covers (r.index (.arr .dyn) n) := by
  obtain ⟨s, hs, hr, hc⟩ := h
  refine ⟨s, hs, hr, ?_⟩
  show CoversL _ (r.path.append _).labels
  rw [Path.labels_append]
  exact go _ _ _ hc
where
  go : (s : List (Option Selector)) → (l m : List Selector) → CoversL s l → CoversL s (l ++ m)
    | [], _, _, _ => trivial
    | _ :: s, _ :: l, m, h => ⟨h.1, go s l m h.2⟩

theorem enterT_sound {qs : Ctx} {rs Γ' : Ctx} (ret : CallRet Γ rs Γ') (hm : ret.noMem = true)
    (τ : State C qs) (S : List Shape) : Kept S τ (ret.enterT τ).st ∧
      ∀ {β : AbsEnv C ps qs}, Agree σ₀ qs β τ.env →
        Agree σ₀ (rs ++ qs) (AbsEnv.append rs (AbsEnv.unk rs) β) (ret.enterT τ).st.env := by
  have hf := ret.enterT_frame (μ := .view) hm τ
  have hk := hf.keeps (by decide)
  refine ⟨.same hk.1 hk.2 (hf.selfBalance (by decide)) hf.tx, ?_⟩
  cases ret with
  | none => exact id
  | val p r res => exact fun h => ⟨Abs.holds_unk (.val p) _, h⟩
  | mem => cases hm
  | storage R r => exact fun h => ⟨Abs.holds_unk (.alias R) _, h⟩
  | rets bs => exact fun h => go bs hm h
where
  go : {ρ : Ctx} → (bs : RetBinders ρ) → bs.noMem = true → {β : AbsEnv C ps qs} →
      Agree σ₀ qs β τ.env → Agree σ₀ (ρ ++ qs) (AbsEnv.append ρ (AbsEnv.unk ρ) β)
        (bs.enterT τ).st.env
    | _, .nil, _, _, h => h
    | _, .snoc bs p _, hb, _, h => ⟨Abs.holds_unk (.val p) _, go bs hb h⟩
    | _, .snocMem .., hb, _, _ => by cases hb

theorem leaveT_sound {rs Γ' : Ctx} (ret : CallRet Γ rs Γ') {H : HTy} {e : TEnv C H Γ}
    (h : Agree σ₀ Γ α e) {ρ : AbsEnv C ps rs} {r : TEnv C H rs} (hr : Agree σ₀ rs ρ r) :
    Agree σ₀ Γ' (absLeave α ret ρ) (ret.leaveT e r) := by
  cases ret with
  | none => exact h
  | val p x res => cases res with
    | none => exact h
    | some i => exact h.set i hr.1
  | rets bs => exact Agree.append _ hr h
  | mem => exact ⟨trivial, h⟩
  | storage => exact ⟨hr.1, h⟩

/-- A call followed: its body entered with what the arguments hold. -/
theorem call_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {Γ' qs rs Γf : Ctx}
    (args : Args C Γ qs) (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ qs) Γf)
    (hm : ret.noMem = true) {β : AbsEnv C ps Γf}
    (ih : ∀ {τ : State C (rs ++ qs)} {o : Out C τ.H Γf}, Sync σ₀ τ →
      Agree σ₀ _ (AbsEnv.append rs (AbsEnv.unk rs) (absArgs α args)) τ.env →
      Prog.run τ body = .ok o → Kept (shapesOf σ₀ A) τ o.st ∧ Agree σ₀ Γf β o.st.env)
    {o : Out C σ.H Γ'} (h : TRun.call args ret body.ext body.runR σ = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧
      Agree σ₀ Γ' (absLeave α ret (AbsEnv.take rs (β.drop body.ext))) o.st.env := by
  rw [TRun.call_eq] at h
  obtain ⟨a, haa, h⟩ := tbind_ok_inv h
  unfold TRun.callFrom at h
  obtain ⟨o', hb, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hag⟩ := enterT_sound (σ₀ := σ₀) ret hm (σ.withEnv a) (shapesOf σ₀ A)
  obtain ⟨hk', hag'⟩ := ih (hk.sync hs) (hag (absArgs_sound hs ha args haa)) hb
  exact ⟨((hk.trans hk').envL a).envR _,
    leaveT_sound ret (ha.wk _ _) (Agree.take rs (hag'.drop body.ext))⟩

/-- `uint x = e;` followed. -/
theorem declLocal_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (p : PrimTy) (x : Var)
    (init : Option (Val C Γ p))
    {β : AbsEnv C ps (.val p :: Γ)} (hf : Stmt.flow A R (.declLocal p x init) α = some β)
    {o : Out C σ.H (.val p :: Γ)} (h : Stmt.run σ (.declLocal p x init) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (.val p :: Γ) β o.st.env := by
  change TRun.declLocal p init σ = .ok o at h
  cases init with
  | none =>
    cases hf
    cases h
    exact ⟨.same rfl rfl rfl rfl, Abs.holds_unk (.val p) _, ha⟩
  | some e =>
    obtain ⟨_, hf⟩ := check_some hf
    cases hf
    simp only [TRun.declLocal] at h
    obtain ⟨_, hv, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨.same rfl rfl rfl rfl, valOf_sound hs ha e hv, ha⟩

/-- `p = q;` followed. -/
theorem rebind_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {T : RefTy} (i : Idx Γ (.alias T))
    (r : ARhs C Γ T)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.rebind i r) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.rebind i r) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  change TRun.rebind i r σ = .ok o at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (show (flowRhs A R α r).map _ = some β from hf)
  simp only [TRun.rebind] at h
  obtain ⟨⟨st, ref⟩, hr, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hv⟩ := flowRhs_sound hs ha r hy hr
  exact ⟨⟨hk, rfl, rfl, rfl⟩, ha.set i hv⟩

/-- `Person storage p = q;` followed. -/
theorem declStorage_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (T : RefTy) (x : Var)
    (init : Option (ARhs C Γ T))
    {β : AbsEnv C ps (.alias T :: Γ)} (hf : Stmt.flow A R (.declStorage T x init) α = some β)
    {o : Out C σ.H (.alias T :: Γ)} (h : Stmt.run σ (.declStorage T x init) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (.alias T :: Γ) β o.st.env := by
  change TRun.declStorage T init σ = .ok o at h
  cases init with
  | none =>
    cases hf
    cases h
    exact ⟨.same rfl rfl rfl rfl, Abs.holds_unset _, ha⟩
  | some r =>
    obtain ⟨y, hy, rfl⟩ :=
      Option.map_eq_some_iff.1 (show (flowRhs A R α r).map _ = some β from hf)
    simp only [TRun.declStorage] at h
    obtain ⟨⟨st, ref⟩, hr, h⟩ := tbind_ok_inv h
    cases h
    obtain ⟨hk, hv⟩ := flowRhs_sound hs ha r hy hr
    exact ⟨⟨hk, rfl, rfl, rfl⟩, hv, ha⟩

/-- `y = x++;` followed. -/
theorem assignIncDec_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (i : Idx Γ (.val p))
    (op : IncDec) {hp : p.isNumeric = true} (l : OpLoc C Γ p) {hl : l.recvSimple = true}
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.assignIncDec i op hp l hl) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.assignIncDec i op hp l hl) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  change TRun.assignIncDec i op l σ = .ok o at h
  obtain ⟨γ, hg, rfl⟩ := Option.map_eq_some_iff.1 (show (flowO A α l).map _ = some β from hf)
  simp only [TRun.assignIncDec] at h
  obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hag⟩ := flowO_bump hs ha op l hg hb
  exact ⟨⟨hk.1, hk.2, hk.3, hk.4⟩, hag.set i (Abs.holds_unk (.val _) _)⟩

/-- `y = xs.push();` followed. -/
theorem assignLocalPush_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (i : Idx Γ (.val p))
    (b : SPath C Γ (.array (.prim p)))
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.assignLocalPush i b) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.assignLocalPush i b) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  cases hf
  change TRun.assignLocalPush i b σ = .ok o at h
  simp only [TRun.assignLocalPush] at h
  obtain ⟨o', hp, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨hk, hag⟩ := push_sound hs ha b none hc hp
  exact ⟨⟨hk.1, hk.2, hk.3, hk.4⟩, hag.set i (Abs.holds_unk (.val _) _)⟩

/-- `xs.push() += e;` followed. -/
theorem pushOpAssign_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (op : BinOp)
    {hop : op.hasCompoundAssign = true} {hp : p.isNumeric = true}
    (b : SPath C Γ (.array (.prim p))) (r : Val C Γ p)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.pushOpAssign op hop hp b r) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.pushOpAssign op hop hp b r) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  cases hf
  change TRun.pushOpAssign op b r σ = .ok o at h
  simp only [TRun.pushOpAssign] at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨ref, hr, h⟩ := tbind_ok_inv h
  split at h
  · cases h
  · obtain ⟨⟨st, n⟩, hp, h⟩ := tbind_ok_inv h
    have hcov := inSet_sound hc (symP_sound hs ha b hr)
    obtain ⟨hk, hag⟩ := opStoreT_sound (σ := σ.withStorage st) op ha (covers_slot hcov n) h
    exact ⟨(Kept.withStorage (.pushPlace hcov (TRes.ofOpt_ok hp))).trans hk, hag⟩

/-- `xs.push()++;` followed. -/
theorem pushIncDec_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {p : PrimTy} (op : IncDec)
    {hp : p.isNumeric = true} (b : SPath C Γ (.array (.prim p)))
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.pushIncDec op hp b) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.pushIncDec op hp b) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  cases hf
  change TRun.pushIncDec op b σ = .ok o at h
  simp only [TRun.pushIncDec] at h
  obtain ⟨ref, hr, h⟩ := tbind_ok_inv h
  split at h
  · cases h
  · obtain ⟨⟨st, n⟩, hp, h⟩ := tbind_ok_inv h
    obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
    cases h
    have hcov := inSet_sound hc (symP_sound hs ha b hr)
    obtain ⟨hk, hag⟩ := bumpStoreT_sound (σ := σ.withStorage st) op ha (covers_slot hcov n) hb
    exact ⟨(Kept.withStorage (.pushPlace hcov (TRes.ofOpt_ok hp))).trans hk, hag⟩

/-- A loop followed, given its body. -/
theorem loop_sound (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) {Γ₁ : Ctx} (a : LoopAnn C Γ)
    (c : Val C Γ .bool) (body : Prog C Γ Γ₁)
    (ih : ∀ {α : AbsEnv C ps Γ} {β : AbsEnv C ps Γ₁}, Prog.flow A R body α = some β →
      ∀ {τ : State C Γ} {o : Out C τ.H Γ₁}, Sync σ₀ τ → Agree σ₀ Γ α τ.env →
      Prog.run τ body = .ok o → Kept (shapesOf σ₀ A) τ o.st ∧ Agree σ₀ Γ₁ β o.st.env)
    {β : AbsEnv C ps (Γ)} (hf : Stmt.flow A R (.loop a c body) α = some β)
    {o : Out C σ.H (Γ)} (h : Stmt.run σ (.loop a c body) = .ok o) :
    Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ (Γ) β o.st.env := by
  obtain ⟨hc, hf⟩ := check_some hf
  rw [Bool.and_eq_true] at hc
  obtain ⟨β', hb, hf⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨hle, hf⟩ := check_some hf
  cases hf
  change TLoop.run (fun o : Out C σ.H _ => (body.runR o.st).map
      fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩) (fun o => c.evalT o.st)
      ⟨σ, List.prefix_refl _⟩ = .ok o at h
  refine TLoop.run_induct
    (P := fun a : Out C σ.H _ => Kept (shapesOf σ₀ A) σ a.st ∧ Agree σ₀ Γ _ a.st.env)
    (Q := fun r => ∀ o, r = .ok o → Kept (shapesOf σ₀ A) σ o.st ∧ Agree σ₀ Γ _ o.st.env)
    ⟨.same rfl rfl rfl rfl, Agree.le Γ hc.1 ha⟩ (fun a hP => ?_) (fun _ h => by cases h) o h
  unfold TLoop.step
  dsimp only
  cases c.evalT a.st with
  | error => dsimp only; intro _ h; cases h
  | ok v =>
    cases v with
    | false => dsimp only; intro _ h; cases h; exact hP
    | true =>
      dsimp only
      cases hr : (body.runR a.st).map
          (fun o' => (⟨o'.st.drop body.ext, a.ext.trans o'.ext⟩ : Out C σ.H _)) with
      | error => dsimp only; intro _ h; cases h
      | ok a' =>
        dsimp only
        obtain ⟨o', hr', rfl⟩ := tmap_ok_inv hr
        obtain ⟨hk, hag⟩ := ih hb (hP.1.sync hs) hP.2 hr'
        exact ⟨hP.1.trans (hk.envR _), Agree.le Γ hle (hag.drop body.ext)⟩

end Stmts

end Solidity.CallFrames
