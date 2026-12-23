import Solidity.Typing.HeredRun

/-! # A run leaves the snapshot `old` alone

No statement writes a local of type `.old` and none declares one, so where each holds one
storage `s₀`, each still does after a successful run. -/

namespace Solidity.TokenSpec
variable {C : Contract} {s₀ : Storage C}
/-- Every storage a local holds is `s₀`. -/
def oldInv (s₀ : Storage C) : RunInv C where
  glob _ := True
  loc | .old, v => v = s₀ | _, _ => True
  loc_wk {_ _} _ {t} _ h := by cases t <;> exact h
theorem oldInv.valMemOk : (oldInv s₀).ValMemOk :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
variable {Γ : Ctx}
/-- Takes the successful step `h` apart: the state it left has the locals of `hσ`, at most
one of them set, or one more, or all over a grown heap. -/
local macro "old_step" h:ident hσ:ident : tactic => `(tactic| (
  repeat' first
    | (replace $h := tbind_ok_inv $h; obtain ⟨_, _, $h⟩ := $h; try dsimp only at $h:ident)
    | split at $h:ident
  all_goals first
    | (cases $h:ident; done)
    | (cases $h:ident; first
        | exact ⟨trivial, ($hσ).2⟩
        | exact ⟨trivial, TEnv.All.set _ ($hσ).2 trivial⟩
        | exact ⟨trivial, trivial, ($hσ).2⟩
        | exact ⟨trivial, TEnv.All.drop _ ($hσ).2⟩
        | exact ⟨trivial, RunInv.env_wk _ ($hσ).2⟩
        | exact ⟨trivial, trivial, RunInv.env_wk _ ($hσ).2⟩
        | exact ⟨trivial, TEnv.All.set _ (RunInv.env_wk _ ($hσ).2) trivial⟩)))
theorem MRhs.old {σ : State C Γ} (hσ : (oldInv s₀).HoldsT σ) {R : RefTy} (r : MRhs C Γ R)
    {g : Grew C Γ σ.H (HRef · R)} (h : r.evalT σ = .ok g) : (oldInv s₀).HoldsT g.st := by
  cases r <;> unfold MRhs.evalT at h <;> old_step h hσ
theorem store_old {σ : State C Γ} (hσ : (oldInv s₀).HoldsT σ) (op : BinOp) {p : PrimTy}
    (l : OpLoc C Γ p) (v : p.Denote) {o : Out C σ.H Γ} (h : l.storeT σ op v = .ok o) :
    (oldInv s₀).HoldsT o.st := by
  cases l <;> simp only [OpLoc.storeT, opStoreT, opMemT] at h <;> old_step h hσ
theorem bump_old {σ : State C Γ} (hσ : (oldInv s₀).HoldsT σ) (op : IncDec) {p : PrimTy}
    (l : OpLoc C Γ p) {o : Out C σ.H Γ} {w : p.Denote} (h : l.bumpT σ op = .ok (o, w)) :
    (oldInv s₀).HoldsT o.st := by
  cases l <;> simp only [OpLoc.bumpT, bumpStoreT, bumpMemT] at h <;> old_step h hσ
theorem clear_old {σ : State C Γ} (hσ : (oldInv s₀).HoldsT σ) : {T : Ty} → (a : MAddr σ.H T) →
    (hm : T.mapFree = true) → {o : Out C σ.H Γ} → TRun.clearT σ a hm = .ok o → (oldInv s₀).HoldsT o.st
  | .prim _, _, _, _, h => by unfold TRun.clearT at h; old_step h hσ
  | .ref _, _, _, _, h => by
    simp only [TRun.clearT] at h; split at h <;> cases h
    exact hσ.adopt _
theorem push_old {E : Ty} (b : SPath C Γ (.array E)) (v : Option (Src C Γ E)) :
    (oldInv s₀).TKeeps (TRun.push b v) := by
  intro σ o hσ h; unfold TRun.push at h; cases v <;> old_step h hσ
theorem pop_old {E : Ty} (b : SPath C Γ (.array E)) : (oldInv s₀).TKeeps (TRun.pop b) := by
  intro σ o hσ h; unfold TRun.pop at h; old_step h hσ
theorem declMem_old (R : RefTy) (init : Option (MRhs C Γ R)) (hm : (Ty.ref R).mapFree = true) :
    (oldInv s₀).TKeeps (TRun.declMem R init hm) := by
  intro σ o hσ h; unfold TRun.declMem at h
  cases init with
  | none => cases h; exact (hσ.adopt _).push trivial
  | some r =>
    obtain ⟨g, hg, h⟩ := tbind_ok_inv h
    have hσ := MRhs.old hσ r hg
    cases h; exact ⟨trivial, trivial, hσ.2⟩
theorem assignMem_old {T : Ty} (l : MLoc C Γ T) (r : MSrc C Γ T) :
    (oldInv s₀).TKeeps (TRun.assignMem l r) := by
  intro σ o hσ h; unfold TRun.assignMem at h; old_step h hσ
theorem litWrites_old {Γ₁ : Ctx} {k : TStep C (.mem bytesR :: Γ) Γ₁} (hk : (oldInv s₀).TKeeps k) :
    (bs : List UInt8) → (i : Nat) → (oldInv s₀).TKeeps (TRun.litWritesT bs i k)
  | [], _ => hk
  | b :: bs, i => by
    unfold TRun.litWritesT
    split
    · exact RunInv.tkeeps_seq (assignMem_old _ _) (litWrites_old hk bs (i + 1))
    · exact hk
mutual
/-- After a successful run every local of type `.old` still holds `s₀`. -/
theorem Stmt.old : {Γ Γ' : Ctx} → (s : Stmt C Γ Γ') → (oldInv s₀).TKeeps (Stmt.runR s)
  | _, _, .assign l r => fun σ o hσ h => by
    change TRun.assign l r σ = _ at h; unfold TRun.assign at h; old_step h hσ
  | _, _, .rebind i r => fun σ o hσ h => by
    change TRun.rebind i r σ = _ at h; unfold TRun.rebind at h; old_step h hσ
  | _, _, .assignLocal i r => fun σ o hσ h => by
    change TRun.assignLocal i r σ = _ at h; unfold TRun.assignLocal at h; old_step h hσ
  | _, _, .declLocal p _ init => fun σ o hσ h => by
    change TRun.declLocal p init σ = _ at h; unfold TRun.declLocal at h; old_step h hσ
  | _, _, .declStorage R _ init => fun σ o hσ h => by
    change TRun.declStorage R init σ = _ at h; unfold TRun.declStorage at h; old_step h hσ
  | _, _, .opAssign op _ _ l r => fun σ o hσ h => by
    obtain ⟨_, _, h⟩ := tbind_ok_inv h; exact store_old hσ op l _ h
  | _, _, .incDec op _ l => fun σ o hσ h => by
    obtain ⟨⟨_, _⟩, hb, h⟩ := tbind_ok_inv h; cases h; exact bump_old hσ op l hb
  | _, _, .pushOpAssign op _ _ b r => fun σ o hσ h => by
    change TRun.pushOpAssign op b r σ = _ at h
    simp only [TRun.pushOpAssign, opStoreT] at h; old_step h hσ
  | _, _, .pushIncDec op _ b => fun σ o hσ h => by
    change TRun.pushIncDec op b σ = _ at h; unfold TRun.pushIncDec at h
    obtain ⟨_, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h
    · obtain ⟨_, _, h⟩ := tbind_ok_inv h
      obtain ⟨⟨_, _⟩, hb, h⟩ := tbind_ok_inv h
      cases h; unfold bumpStoreT at hb; old_step hb hσ
  | _, _, .assignIncDec i op _ l _ => fun σ o hσ h => by
    obtain ⟨⟨_, _⟩, hb, h⟩ := tbind_ok_inv h; cases h
    exact (bump_old hσ op l hb).setLocal i trivial
  | _, _, .assignLocalPush i b => fun σ o hσ h => by
    obtain ⟨_, hb, h⟩ := tbind_ok_inv h; cases h
    exact (push_old b none σ _ hσ hb).setLocal i trivial
  | _, _, .push b v _ => push_old b v
  | _, _, .pop b => pop_old b
  | _, _, .transfer r a => fun σ o hσ h => by
    change TRun.transfer r a σ = _ at h; unfold TRun.transfer at h; old_step h hσ
  | _, _, .send pv r a _ => fun σ o hσ h => by
    change TRun.send pv r a σ = _ at h; unfold TRun.send at h; old_step h hσ
  | _, _, .declMem R _ init _ hm => declMem_old R init hm
  | _, _, .rebindMem i r => fun σ o hσ h => by
    obtain ⟨_, hg, h⟩ := tbind_ok_inv h; cases h
    exact (MRhs.old hσ r hg).setLocal i trivial
  | _, _, .assignFromMem l p => fun σ o hσ h => by
    change TRun.assignFromMem l p σ = _ at h; unfold TRun.assignFromMem at h; old_step h hσ
  | _, _, .assignMem l r => assignMem_old l r
  | _, _, .delete l => fun σ o hσ h => by
    change TRun.delete l σ = _ at h; unfold TRun.delete at h; old_step h hσ
  | _, _, .deleteMem p hd => fun σ o hσ h => by
    change TRun.deleteMem p σ = _ at h; unfold TRun.deleteMem at h
    cases p with
    | var i _ => cases h; exact (hσ.adopt _).setLocal i trivial
    | loc l => obtain ⟨a, _, h⟩ := tbind_ok_inv h; exact clear_old hσ a _ h
  | _, _, .assignNew l n hn => fun σ o hσ h => by
    change TRun.assignNew l n hn σ = _ at h; unfold TRun.assignNew at h
    cases l <;> old_step h hσ
  | _, _, .ite c thn els => RunInv.tkeeps_ite c thn.ext els.ext (Prog.old thn) (Prog.old els)
  | _, _, .require c => RunInv.tkeeps_require c
  | _, _, .assert c => RunInv.tkeeps_assert c
  | _, _, .revert => RunInv.tkeeps_revert
  | _, _, .assumeFalse => RunInv.tkeeps_exhausted
  | _, _, .call _ args ret body => RunInv.tkeeps_call oldInv.valMemOk args ret body.ext (Prog.old body)
  | _, _, .callRec _ _ args ret body =>
    RunInv.tkeeps_call oldInv.valMemOk args ret (body ()).ext (Prog.old (body ()))
  | _, _, .callReceiver _ args r body op => fun σ o hσ h => by
    change TRun.callReceiver args r body.ext body.runR op σ = .ok o at h
    rw [TRun.callReceiver_eq_seq] at h
    refine RunInv.tkeeps_seq (RunInv.tkeeps_call oldInv.valMemOk args (.storage _ r) body.ext
      (Prog.old body)) ?_ σ o hσ h
    cases op with
    | push v _ => exact (push_old (.alias .here) (v.map (·.wk (.drop .refl)))).drop (.push .refl)
    | pop => exact (pop_old (.alias .here)).drop (.push .refl)
  | _, _, .callReceiverPush _ args r body code value => fun σ o hσ h => by
    change TRun.callReceiverPush args r body.ext body.runR code.ext code.runR value σ = .ok o at h
    rw [TRun.callReceiverPush_eq_seq] at h
    refine RunInv.tkeeps_seq (RunInv.tkeeps_call oldInv.valMemOk args (.storage _ r) body.ext
      (Prog.old body)) ?_ σ o hσ h
    intro τ v hτ hv
    obtain ⟨ref, _, hv⟩ := tbind_ok_inv hv
    obtain ⟨a, ha, hv⟩ := tbind_ok_inv hv
    have hσ := Prog.old code _ a (hτ.drop (.push .refl)) ha
    old_step hv hσ
  | _, _, .tryCall call rets ok err code pnc other sargs sbody self =>
    RunInv.tkeeps_tryCall oldInv.valMemOk call rets ok.ext err.ext code pnc.ext other.ext sargs
      sbody.ext self (Prog.old ok) (Prog.old err) (Prog.old pnc) (Prog.old other) (Prog.old sbody)
  | _, _, .loop _ c body => RunInv.tkeeps_loop c body.ext (Prog.old body)
  | _, _, .block body => RunInv.tkeeps_block body.ext (Prog.old body)
  | _, _, .revertData d => fun σ o hσ h => by
    obtain ⟨_, _, h⟩ := tbind_ok_inv h; cases h
  | _, _, .catchData c rets sargs sbody self kind _ body => fun σ o hσ h => by
    obtain ⟨d, _, h⟩ := tbind_ok_inv h
    split at h
    · cases h
    · refine RunInv.TKeeps.drop ?_ _ σ o hσ h
      unfold TRun.litBytesT
      split <;> refine RunInv.tkeeps_seq (declMem_old _ _ _) ?_
      · exact litWrites_old (Prog.old body) _ 0
      · exact Prog.old body
theorem Prog.old : {Γ Γ' : Ctx} → (P : Prog C Γ Γ') → (oldInv s₀).TKeeps (Prog.runR P)
  | _, _, .nil => RunInv.tkeeps_nil
  | _, _, .cons s P => RunInv.tkeeps_seq (Stmt.old s) (Prog.old P)
end
end Solidity.TokenSpec
