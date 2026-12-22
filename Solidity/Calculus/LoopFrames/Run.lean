import Solidity.Calculus.LoopFrames.Writes

/-!
# A run stays in its footprint

**`Stmt.run_foot`**: a statement whose footprint is known (`Stmt.foot`) ends in
a state that keeps everything outside it, aliases followed.  In

`Account storage a = accounts[k]; a.balance = 1;`

the write lands in `accounts[k].balance`, whatever `a` was before.
-/

namespace Solidity.LoopFrames

variable {C : Contract} {Γ₀ Γ Δ : Ctx} {σ₀ : State C Γ₀}

/-! ## The theorem -/

/-- A joined frame is known where both its parts are. -/
theorem joinO_some {F G : Option (LoopFrame C Γ₀)} {K : LoopFrame C Γ₀}
    (h : joinO F G = some K) : ∃ F' G', F = some F' ∧ G = some G' ∧ K = F'.join G' := by
  cases F with
  | none => cases h
  | some F' =>
    cases G with
    | none => cases h
    | some G' => cases h; exact ⟨F', G', rfl, rfl, rfl⟩

/-- **What is known after a statement is true there.** -/
theorem Rep.next {Γ' : Ctx} {ρ : AEnv C Γ₀ Γ} {σ : State C Γ} (hr : Rep σ₀ ρ σ.env)
    (hf : Fixed σ₀ σ) (s : Stmt C Γ Γ') {o : Out C σ.H Γ'} (h : s.run σ = .ok o)
    (hH : o.st.H = σ.H) (ha : TLocAgree 0 (s.writesAt 0) σ.env (TEnv.drop s.ext o.st.env)) :
    Rep σ₀ (next ρ s) o.st.env := by
  have gen : Rep σ₀ ((ρ.forget (s.writesAt 0)).under s.ext) o.st.env :=
    Rep.under s.ext (hr.forget hH ha)
  cases s with
  | assignLocal i r =>
    change TRun.assignLocal i r σ = .ok o at h
    simp only [TRun.assignLocal] at h
    obtain ⟨v, hv, h⟩ := tbind_ok_inv h
    cases h
    exact hr.set (t := .val _) i (x := absVal ρ r) fun _ hs => absVal_sound hr hf hs hv
  | declLocal p x init =>
    cases init with
    | none => exact gen
    | some e =>
      change TRun.declLocal p (some e) σ = .ok o at h
      simp only [TRun.declLocal] at h
      obtain ⟨v, hv, h⟩ := tbind_ok_inv h
      cases h
      exact Rep.push (t := .val _) (x := absVal ρ e) (fun _ hs => absVal_sound hr hf hs hv) hr
  | rebind i r =>
    cases r with
    | push => exact gen
    | path p =>
      change TRun.rebind i (.path p) σ = .ok o at h
      simp only [TRun.rebind, ARhs.evalT] at h
      obtain ⟨⟨st, ref⟩, hp, h⟩ := tbind_ok_inv h
      obtain ⟨r, hb, hp⟩ := tbind_ok_inv hp
      cases hp
      cases h
      exact hr.set (t := .alias _) i (x := absSPath ρ p) fun _ hl _ hv => by
        cases hv; exact absSPath_sound hr hf p hl hb
  | declStorage R x init =>
    cases init with
    | none => exact gen
    | some r =>
      cases r with
      | push => exact gen
      | path p =>
        change TRun.declStorage R (some (.path p)) σ = .ok o at h
        simp only [TRun.declStorage, ARhs.evalT] at h
        obtain ⟨⟨st, ref⟩, hp, h⟩ := tbind_ok_inv h
        obtain ⟨r, hb, hp⟩ := tbind_ok_inv hp
        cases hp
        cases h
        exact Rep.push (t := .alias _) (x := absSPath ρ p) (fun _ hl _ hv => by
          cases hv; exact absSPath_sound hr hf p hl hb) hr
  | declMem R x init _ hm =>
    cases init with
    | none => exact gen
    | some r =>
      cases r with
      | «alias» p =>
        change TRun.declMem R (some (.alias p)) hm σ = .ok o at h
        simp only [TRun.declMem, MRhs.evalT] at h
        obtain ⟨g, hp, h⟩ := tbind_ok_inv h
        obtain ⟨r, hb, hp⟩ := tbind_ok_inv hp
        cases hp
        cases h
        exact Rep.push (t := .mem _) (x := absMPath ρ p) (fun _ hj _ hv => by
          cases hv; exact absMPath_sound hr hb hj) hr
      | _ => exact gen
  | rebindMem i r =>
    cases r with
    | «alias» p =>
      change TRun.rebindMem i (.alias p) σ = .ok o at h
      simp only [TRun.rebindMem, MRhs.evalT] at h
      obtain ⟨g, hp, h⟩ := tbind_ok_inv h
      obtain ⟨r, hb, hp⟩ := tbind_ok_inv hp
      cases hp
      cases h
      exact hr.set (t := .mem _) i (x := absMPath ρ p) fun _ hj _ hv => by
        cases hv; exact absMPath_sound hr hb hj
    | _ => exact gen
  | _ => exact gen

/-- `s` keeps everything outside its footprint, and writes only the locals
`s.writesAt` lists. -/
def KeepsFoot (σ₀ : State C Γ₀) {Γ Γ' : Ctx} (s : Stmt C Γ Γ') : Prop :=
  ∀ {ρ : AEnv C Γ₀ Γ} {F : LoopFrame C Γ₀}, s.foot ρ = some F → ∀ {σ : State C Γ},
    Rep σ₀ ρ σ.env → Fixed σ₀ σ → ∀ {o : Out C σ.H Γ'}, s.run σ = .ok o →
      Keeps σ₀ F σ o.st ∧ ∀ d, TLocAgree d (s.writesAt d) σ.env (TEnv.drop s.ext o.st.env)

/-- `bank.balances[i] = 0;` writes the place of its left side. -/
theorem foot_assign {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) :
    KeepsFoot σ₀ (Stmt.assign (C := C) l r) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.assign l r σ = .ok o at h
  simp only [TRun.assign] at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨ref, hl, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨w, hw⟩ := Storage.write_some (TRes.ofOpt_ok hs)
  exact ⟨keeps_save hF (fun _ h => absLoc_sound hr hf l h hl) hw, fun _ => TLocAgree.refl _⟩

/-- `delete accounts[k];` writes the place it deletes. -/
theorem foot_delete {T : Ty} (l : Loc C Γ T) :
    KeepsFoot σ₀ (Stmt.delete (C := C) l) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.delete l σ = .ok o at h
  simp only [TRun.delete] at h
  obtain ⟨ref, hl, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨w, _, hw⟩ := Storage.delete_save (TRes.ofOpt_ok hs)
  exact ⟨keeps_save hF (fun _ h => absLoc_sound hr hf l h hl) hw, fun _ => TLocAgree.refl _⟩

/-- `accounts[k] = m;` writes the place of its left side. -/
theorem foot_assignFromMem {R : RefTy} (l : Loc C Γ (.ref R)) (p : MPath C Γ (.ref R)) :
    KeepsFoot σ₀ (Stmt.assignFromMem (C := C) l p) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.assignFromMem l p σ = .ok o at h
  simp only [TRun.assignFromMem] at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨ref, hl, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨w, hw⟩ := Storage.write_some (TRes.ofOpt_ok hs)
  exact ⟨keeps_save hF (fun _ h => absLoc_sound hr hf l h hl) hw, fun _ => TLocAgree.refl _⟩

/-- `xs[i] = 0;` writes the address of its left side. -/
theorem foot_assignMem {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) :
    KeepsFoot σ₀ (Stmt.assignMem (C := C) l r) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.assignMem l r σ = .ok o at h
  simp only [TRun.assignMem] at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨a, hl, h⟩ := tbind_ok_inv h
  obtain ⟨hp, hs, h⟩ := tbind_ok_inv h
  cases h
  cases hF
  exact ⟨keeps_mem (absMLoc_sound hr hf hl) (TRes.ofOpt_ok hs), fun _ => TLocAgree.refl _⟩

/-- `y = values.push();` writes the array and `y`. -/
theorem foot_assignLocalPush {p : PrimTy} (i : Idx Γ (.val p)) (b : SPath C Γ (.array (.prim p))) :
    KeepsFoot σ₀ (Stmt.assignLocalPush (C := C) i b) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.assignLocalPush i b σ = .ok o at h
  simp only [TRun.assignLocalPush] at h
  obtain ⟨o', hp, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨h₁, h₂⟩ := push_foot hF hr hf hp
  exact ⟨h₁.trans (Keeps.env _ _), fun d => (h₂ d _).trans (TLocAgree.set i _ _)⟩

/-- `values.pop();` writes the array. -/
theorem foot_pop {E : Ty} (b : SPath C Γ (.array E)) :
    KeepsFoot σ₀ (Stmt.pop (C := C) b) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.pop b σ = .ok o at h
  simp only [TRun.pop] at h
  obtain ⟨ref, hl, h⟩ := tbind_ok_inv h
  obtain ⟨st, hs, h⟩ := tbind_ok_inv h
  cases h
  obtain ⟨w, hw⟩ := Storage.pop_save (TRes.ofOpt_ok hs)
  exact ⟨keeps_save hF (fun _ h => absSPath_sound hr hf b h hl) hw, fun _ => TLocAgree.refl _⟩

/-- `i = i + 1;` writes `i`. -/
theorem foot_assignLocal {p : PrimTy} (i : Idx Γ (.val p)) (r : Val C Γ p) :
    KeepsFoot σ₀ (Stmt.assignLocal (C := C) i r) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.assignLocal i r σ = .ok o at h
  simp only [TRun.assignLocal] at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  cases h
  exact ⟨Keeps.env σ _, fun _ => TLocAgree.set i _ _⟩

/-- `uint x = v;` writes nothing that was there. -/
theorem foot_declLocal (p : PrimTy) (x : Var) (init : Option (Val C Γ p)) :
    KeepsFoot σ₀ (Stmt.declLocal (C := C) p x init) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.declLocal p init σ = .ok o at h
  cases init with
  | none =>
    cases h
    exact ⟨Keeps.env σ _, fun _ => TLocAgree.refl _⟩
  | some e =>
    simp only [TRun.declLocal] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
    exact ⟨Keeps.env σ _, fun _ => TLocAgree.refl _⟩

/-- `a = accounts[k];` writes the alias `a`. -/
theorem foot_rebind {R : RefTy} (i : Idx Γ (.alias R)) (r : ARhs C Γ R) :
    KeepsFoot σ₀ (Stmt.rebind (C := C) i r) := fun {ρ F} hF {σ} hr hf {o} h => by
  cases r with
  | push => cases hF
  | path p =>
    change TRun.rebind i (.path p) σ = .ok o at h
    simp only [TRun.rebind, ARhs.evalT] at h
    obtain ⟨⟨st, ref⟩, hp, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, hp⟩ := tbind_ok_inv hp
    cases hp
    cases h
    exact ⟨Keeps.env σ _, fun _ => TLocAgree.set i _ _⟩

/-- `Acc storage a = accounts[k];` writes nothing that was there. -/
theorem foot_declStorage (R : RefTy) (x : Var) (init : Option (ARhs C Γ R)) :
    KeepsFoot σ₀ (Stmt.declStorage (C := C) R x init) := fun {ρ F} hF {σ} hr hf {o} h => by
  change TRun.declStorage R init σ = .ok o at h
  cases init with
  | none =>
    cases h
    exact ⟨Keeps.env σ _, fun _ => TLocAgree.refl _⟩
  | some r =>
    cases r with
    | push => cases hF
    | path p =>
      simp only [TRun.declStorage, ARhs.evalT] at h
      obtain ⟨⟨st, ref⟩, hp, h⟩ := tbind_ok_inv h
      obtain ⟨_, _, hp⟩ := tbind_ok_inv hp
      cases hp
      cases h
      exact ⟨Keeps.env σ _, fun _ => TLocAgree.refl _⟩

/-- `uint[] memory ys = xs;` writes nothing that was there. -/
theorem foot_declMem (R : RefTy) (x : Var) (init : Option (MRhs C Γ R))
    (hd : (init.isSome || (Ty.ref R).defaultOkS) = true) (hm : (Ty.ref R).mapFree = true) :
    KeepsFoot σ₀ (Stmt.declMem (C := C) R x init hd hm) := fun {ρ F} hF {σ} hr hf {o} h => by
  cases init with
  | none => cases hF
  | some r =>
    cases r with
    | «alias» p =>
      change TRun.declMem R (some (.alias p)) hm σ = .ok o at h
      simp only [TRun.declMem, MRhs.evalT] at h
      obtain ⟨g, hp, h⟩ := tbind_ok_inv h
      obtain ⟨_, _, hp⟩ := tbind_ok_inv hp
      cases hp
      cases h
      exact ⟨Keeps.env σ _, fun _ => TLocAgree.refl _⟩
    | _ => cases hF

/-- `ys = xs;` writes the local `ys`. -/
theorem foot_rebindMem {R : RefTy} (i : Idx Γ (.mem R)) (r : MRhs C Γ R) :
    KeepsFoot σ₀ (Stmt.rebindMem (C := C) i r) := fun {ρ F} hF {σ} hr hf {o} h => by
  cases r with
  | «alias» p =>
    change TRun.rebindMem i (.alias p) σ = .ok o at h
    simp only [TRun.rebindMem, MRhs.evalT] at h
    obtain ⟨g, hp, h⟩ := tbind_ok_inv h
    obtain ⟨_, _, hp⟩ := tbind_ok_inv hp
    cases hp
    cases h
    exact ⟨Keeps.env σ _, fun _ => TLocAgree.set i _ _⟩
  | _ => cases hF

mutual

/-- **A statement keeps everything outside its footprint**, and writes only
the locals `s.writesAt` lists. -/
theorem _root_.Solidity.Stmt.run_foot : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → {ρ : AEnv C Γ₀ Γ} →
    {F : LoopFrame C Γ₀} → s.foot ρ = some F → {σ : State C Γ} → Rep σ₀ ρ σ.env → Fixed σ₀ σ →
    {o : Out C σ.H Γ'} → s.run σ = .ok o →
      Keeps σ₀ F σ o.st ∧ ∀ d, TLocAgree d (s.writesAt d) σ.env (TEnv.drop s.ext o.st.env)
  | _, _, .assign l r, _, _, hF, _, hr, hf, _, h => foot_assign l r hF hr hf h
  | _, _, .delete l, _, _, hF, _, hr, hf, _, h => foot_delete l hF hr hf h
  | _, _, .assignFromMem l p, _, _, hF, _, hr, hf, _, h => foot_assignFromMem l p hF hr hf h
  | _, _, .assignMem l r, _, _, hF, _, hr, hf, _, h => foot_assignMem l r hF hr hf h
  | _, _, .push b v _, ρ, F, hF, σ, hr, hf, o, h => by
    obtain ⟨h₁, h₂⟩ := push_foot hF hr hf (show TRun.push b v σ = .ok o from h)
    exact ⟨h₁, fun _ => h₂ _ _⟩
  | _, _, .assignLocalPush i b, _, _, hF, _, hr, hf, _, h => foot_assignLocalPush i b hF hr hf h
  | _, _, .pop b, _, _, hF, _, hr, hf, _, h => foot_pop b hF hr hf h
  | _, _, .assignLocal i r, _, _, hF, _, hr, hf, _, h => foot_assignLocal i r hF hr hf h
  | _, _, .declLocal p x init, _, _, hF, _, hr, hf, _, h => foot_declLocal p x init hF hr hf h
  | _, _, .rebind i r, _, _, hF, _, hr, hf, _, h => foot_rebind i r hF hr hf h
  | _, _, .declStorage R x init, _, _, hF, _, hr, hf, _, h => foot_declStorage R x init hF hr hf h
  | _, _, .declMem R x init hd hm, _, _, hF, _, hr, hf, _, h => foot_declMem R x init hd hm hF hr hf h
  | _, _, .rebindMem i r, _, _, hF, _, hr, hf, _, h => foot_rebindMem i r hF hr hf h
  | _, _, .opAssign op _ _ l r, ρ, F, hF, σ, hr, hf, o, h => by
    change TRun.opAssign op l r σ = .ok o at h
    simp only [TRun.opAssign] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    exact storeT_foot hr hf hF h
  | _, _, .incDec op _ l, ρ, F, hF, σ, hr, hf, o, h => by
    change TRun.incDec op l σ = .ok o at h
    simp only [TRun.incDec] at h
    obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
    cases h
    exact bumpT_foot hr hf hF hb
  | _, _, .assignIncDec i op _ l _, ρ, F, hF, σ, hr, hf, o, h => by
    change TRun.assignIncDec i op l σ = .ok o at h
    simp only [TRun.assignIncDec] at h
    obtain ⟨⟨o', w⟩, hb, h⟩ := tbind_ok_inv h
    cases h
    obtain ⟨h₁, h₂⟩ := bumpT_foot hr hf hF hb
    exact ⟨h₁.trans (Keeps.env _ _),
      fun d => (h₂ d).right.trans (TLocAgree.set i w o'.st.env).left⟩
  | _, _, .ite c thn els, ρ, F, hF, σ, hr, hf, o, h => by
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := joinO_some hF
    change TRun.ite c thn.ext thn.runR els.ext els.runR σ = .ok o at h
    simp only [TRun.ite] at h
    obtain ⟨v, _, h⟩ := tbind_ok_inv h
    split at h
    · obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, ha⟩ := Prog.run_foot thn h₁ hr hf h'
      exact ⟨hk.joinL.withEnv _, fun d => (ha d).left⟩
    · obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
      obtain ⟨hk, ha⟩ := Prog.run_foot els h₂ hr hf h'
      exact ⟨hk.joinR.withEnv _, fun d => (ha d).right⟩
  | _, _, .require c, ρ, F, hF, σ, hr, hf, o, h => by
    change TRun.require c σ = .ok o at h
    simp only [TRun.require] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h; exact ⟨Keeps.refl σ, fun _ => TLocAgree.refl _⟩
    · cases h
  | _, _, .assert c, ρ, F, hF, σ, hr, hf, o, h => by
    change TRun.assert c σ = .ok o at h
    simp only [TRun.assert] at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h; exact ⟨Keeps.refl σ, fun _ => TLocAgree.refl _⟩
    · cases h
  | _, _, .revert, _, _, _, _, _, _, _, h | _, _, .assumeFalse, _, _, _, _, _, _, _, h => by
    cases h
  | _, _, .revertData ps, _, _, _, σ, _, _, o, h => by
    change TRun.revertData ps σ = .ok o at h
    unfold TRun.revertData at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    cases h
  | _, _, .call (ps := ps) (rs := rs) _ args ret body, ρ, F, hF, σ, hr, hf, o, h => by
    change (if ret.noMem then Prog.foot body ((absArgs ρ args).under (Ext.append ps rs))
      else none) = some F at hF
    split at hF
    · rename_i hm
      change TRun.call args ret body.ext body.runR σ = .ok o at h
      rw [TRun.call_eq] at h
      obtain ⟨a, he, h⟩ := tbind_ok_inv h
      unfold TRun.callFrom at h
      obtain ⟨o', hb, h⟩ := tbind_ok_inv h
      cases h
      have hen : Keeps σ₀ F σ (ret.enterT (σ.withEnv a)).st :=
        Keeps.envL a (Keeps.ofView (CallRet.enterT_frame ret hm (σ.withEnv a)))
      obtain ⟨hk, -⟩ := Prog.run_foot body hF
        (enterT_env ret hm (σ.withEnv a) (absArgs_sound hr hf args he)) (hf.keeps hen) hb
      have hk' := hen.trans hk
      exact ⟨hk'.withEnv _, CallRet.leaveT_frame ret hm _ hk'.heq_H σ.env _⟩
    · cases hF
  | _, _, .callRec (ps := ps) (rs := rs) _ _ args ret body, ρ, F, hF, σ, hr, hf, o, h => by
    change (if ret.noMem then Prog.foot (body ()) ((absArgs ρ args).under (Ext.append ps rs))
      else none) = some F at hF
    split at hF
    · rename_i hm
      change TRun.call args ret (body ()).ext (body ()).runR σ = .ok o at h
      rw [TRun.call_eq] at h
      obtain ⟨a, he, h⟩ := tbind_ok_inv h
      unfold TRun.callFrom at h
      obtain ⟨o', hb, h⟩ := tbind_ok_inv h
      cases h
      have hen : Keeps σ₀ F σ (ret.enterT (σ.withEnv a)).st :=
        Keeps.envL a (Keeps.ofView (CallRet.enterT_frame ret hm (σ.withEnv a)))
      obtain ⟨hk, -⟩ := Prog.run_foot (body ()) hF
        (enterT_env ret hm (σ.withEnv a) (absArgs_sound hr hf args he)) (hf.keeps hen) hb
      have hk' := hen.trans hk
      exact ⟨hk'.withEnv _, CallRet.leaveT_frame ret hm _ hk'.heq_H σ.env _⟩
    · cases hF
  | _, _, .loop _ c body, ρ, F, hF, σ, hr, hf, o, h => by
    change TLoop.run (fun o : Out C σ.H _ => (body.runR o.st).map
        fun o' => ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩) (fun o => c.evalT o.st)
        ⟨σ, List.prefix_refl _⟩ = .ok o at h
    refine TLoop.run_induct
      (P := fun a : Out C σ.H _ =>
        Keeps σ₀ F σ a.st ∧ ∀ d, TLocAgree d (Prog.writesAt d body) σ.env a.st.env)
      (Q := fun r => ∀ o, r = .ok o →
        Keeps σ₀ F σ o.st ∧ ∀ d, TLocAgree d (Prog.writesAt d body) σ.env o.st.env)
      ⟨Keeps.refl σ, fun _ => TLocAgree.refl _⟩ (fun a ha => ?_) (fun _ h => by cases h) o h
    unfold TLoop.step
    dsimp only
    cases c.evalT a.st with
    | error => dsimp only; intro _ h; cases h
    | ok v =>
      cases v with
      | false => dsimp only; intro _ h; cases h; exact ha
      | true =>
        dsimp only
        cases hb : (body.runR a.st).map
            (fun o' => (⟨o'.st.drop body.ext, a.ext.trans o'.ext⟩ : Out C σ.H _)) with
        | error => dsimp only; intro _ h; cases h
        | ok a' =>
          dsimp only
          obtain ⟨o', hb', rfl⟩ := tmap_ok_inv hb
          obtain ⟨hk, ha'⟩ := Prog.run_foot body hF (hr.forget ha.1.heq_H (ha.2 0))
            (hf.keeps ha.1) hb'
          exact ⟨ha.1.trans (hk.withEnv _), fun d => (ha.2 d).trans (ha' d)⟩
  | _, _, .block body, ρ, F, hF, σ, hr, hf, o, h => by
    change (body.runR σ).map (fun o => ⟨o.st.drop body.ext, o.ext⟩) = .ok o at h
    obtain ⟨o', h', rfl⟩ := tmap_ok_inv h
    obtain ⟨hk, ha⟩ := Prog.run_foot body hF hr hf h'
    exact ⟨hk.withEnv _, ha⟩
  | _, _, .pushOpAssign .., _, _, hF, _, _, _, _, _ | _, _, .pushIncDec .., _, _, hF, _, _, _, _, _
  | _, _, .transfer .., _, _, hF, _, _, _, _, _ | _, _, .send .., _, _, hF, _, _, _, _, _
  | _, _, .deleteMem .., _, _, hF, _, _, _, _, _ | _, _, .assignNew .., _, _, hF, _, _, _, _, _
  | _, _, .tryCall .., _, _, hF, _, _, _, _, _ | _, _, .callReceiver .., _, _, hF, _, _, _, _, _
  | _, _, .callReceiverPush .., _, _, hF, _, _, _, _, _
  | _, _, .catchData .., _, _, hF, _, _, _, _, _ => by cases hF

/-- **A program keeps everything outside its footprint.** -/
theorem _root_.Solidity.Prog.run_foot : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → {ρ : AEnv C Γ₀ Γ} →
    {F : LoopFrame C Γ₀} → P.foot ρ = some F → {σ : State C Γ} → Rep σ₀ ρ σ.env → Fixed σ₀ σ →
    {o : Out C σ.H Γ'} → Prog.run σ P = .ok o →
      Keeps σ₀ F σ o.st ∧ ∀ d, TLocAgree d (Prog.writesAt d P) σ.env (TEnv.drop P.ext o.st.env)
  | _, _, .nil, _, _, _, σ, _, _, _, h => by
    cases h; exact ⟨Keeps.refl σ, fun _ => TLocAgree.refl _⟩
  | _, _, .cons s P, ρ, F, hF, σ, hr, hf, o, h => by
    obtain ⟨F₁, F₂, h₁, h₂, rfl⟩ := joinO_some
      (show joinO (s.foot ρ) (Prog.foot P (next ρ s)) = some F from hF)
    change TRun.seq s.runR P.runR σ = .ok o at h
    unfold TRun.seq at h
    split at h
    · rename_i o₁ hs
      obtain ⟨o₂, hP, rfl⟩ := tmap_ok_inv h
      obtain ⟨hk₁, ha₁⟩ := Stmt.run_foot s h₁ hr hf hs
      obtain ⟨hk₂, ha₂⟩ := Prog.run_foot P h₂ (hr.next hf s hs hk₁.heq_H (ha₁ 0))
        (hf.keeps hk₁) hP
      refine ⟨hk₁.joinL.trans hk₂.joinR, fun d => ?_⟩
      show TLocAgree d (Stmt.writesAt d s ++ Prog.writesAt (d + s.ext.depth) P) σ.env
        (TEnv.drop (s.ext.trans P.ext) o₂.st.env)
      rw [TEnv.drop_trans]
      exact (ha₁ d).left.trans (TLocAgree.drop s.ext (ha₂ _)).right
    · cases h

end

end Solidity.LoopFrames
