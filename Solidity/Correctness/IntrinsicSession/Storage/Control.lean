import Solidity.Correctness.IntrinsicSession.Storage.Fuel

/-! Fuel convergence through self-call catches and literal revert-data bindings.
Catches retain divergence, so the convergence threshold is needed only for
completed callees and the selected handler. -/

namespace Solidity.Semantics.IntrinsicSession.StorageFuel.StepConverges

variable {C : Contract} {Γ : Ctx}

theorem tryCall {ρ κ Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (ec : ExtCall C Γ) (rets : Binders ρ)
    (h₁ : Ext (ρ ++ Γ) Γ₁) (h₂ : Ext Γ Γ₂) (code : CodeBinder κ) (h₃ : Ext (κ ++ Γ) Γ₃)
    (h₄ : Ext Γ Γ₄) {ok : Nat → TStep C (ρ ++ Γ) Γ₁} {ok' : TStep C (ρ ++ Γ) Γ₁}
    {err : Nat → TStep C Γ Γ₂} {err' : TStep C Γ Γ₂}
    {pnc : Nat → TStep C (κ ++ Γ) Γ₃} {pnc' : TStep C (κ ++ Γ) Γ₃}
    {oth : Nat → TStep C Γ Γ₄} {oth' : TStep C Γ Γ₄} (sargs : Args C Γ ps)
    (hs : Ext (ρ ++ ps) Γf) {sb : Nat → TStep C (ρ ++ ps) Γf}
    {sb' : TStep C (ρ ++ ps) Γf} (self : Bool)
    (hok : StepConverges ok ok') (herr : StepConverges err err')
    (hpnc : StepConverges pnc pnc') (hoth : StepConverges oth oth')
    (hsb : StepConverges sb sb') :
    StepConverges (fun n => TRun.tryCall ec rets h₁ (ok n) h₂ (err n) code h₃ (pnc n)
      h₄ (oth n) sargs hs (sb n) self)
      (TRun.tryCall ec rets h₁ ok' h₂ err' code h₃ pnc' h₄ oth' sargs hs sb' self) := fun σ => by
  simp only [TRun.tryCall]
  split
  · exact .refl _
  split
  · let finish (a : TStep C (ρ ++ Γ) Γ₁) (b : TStep C Γ Γ₂)
        (p : TStep C (κ ++ Γ) Γ₃) (d : TStep C Γ Γ₄)
        (x : TRes (Out C σ.H (ρ ++ Γ))) : TRes (Out C σ.H Γ) :=
      match x with
      | .ok o => (a o.st).map fun o' =>
        ⟨o'.st.drop ((Ext.append Γ ρ).trans h₁), o.ext.trans o'.ext⟩
      | .error .revert => (d σ).map fun o => ⟨o.st.drop h₄, o.ext⟩
      | .error (.revertWith data) =>
        match Semantics.decodeError data with
        | some _ => (b σ).map fun o => ⟨o.st.drop h₂, o.ext⟩
        | none => match Semantics.decodePanic data with
          | some v => (p (σ.withEnv (TEnv.append κ (code.decodeT v) σ.env))).map
            fun o => ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩
          | none => (d σ).map fun o => ⟨o.st.drop h₄, o.ext⟩
      | .error .panic =>
        (p (σ.withEnv (TEnv.append κ (code.decodeT (TRun.selfPanicCode ec σ)) σ.env))).map
          fun o => ⟨o.st.drop ((Ext.append Γ κ).trans h₃), o.ext⟩
      | .error e => .error e
    apply Converges.elim (g := fun n => finish (ok n) (err n) (pnc n) (oth n))
      (s := finish ok' err' pnc' oth') (call sargs (.rets rets.toRet) hs hsb σ) rfl
    intro x
    dsimp only [finish]
    cases x with
    | ok o => exact (hok _).map _
    | error e =>
      cases e with
      | revert => exact (hoth _).map _
      | revertWith d =>
        dsimp only
        split
        · exact (herr _).map _
        · split
          · exact (hpnc _).map _
          · exact (hoth _).map _
      | panic => exact (hpnc _).map _
      | diverge => exact .refl _
      | exhausted => exact .refl _
  split
  · exact .refl _
  · exact (Converges.refl _).bind fun _ => (hok _).map _
  · exact (herr _).map _
  · exact (hpnc _).map _
  · exact (hoth _).map _

theorem litWritesT {Γ₁ : Ctx} {k : Nat → TStep C (.mem bytesR :: Γ) Γ₁}
    {k' : TStep C (.mem bytesR :: Γ) Γ₁} (hk : StepConverges k k') :
    (bs : List UInt8) → (i : Nat) →
    StepConverges (fun n => TRun.litWritesT bs i (k n)) (TRun.litWritesT bs i k')
  | [], _ => hk
  | b :: bs, i => by
    unfold TRun.litWritesT
    split
    · exact seq (refl _) (litWritesT hk bs (i + 1))
    · exact hk

theorem litBytesT {Γ₁ : Ctx} {k : Nat → TStep C (.mem bytesR :: Γ) Γ₁}
    {k' : TStep C (.mem bytesR :: Γ) Γ₁} (hk : StepConverges k k') (bs : List UInt8) :
    StepConverges (fun n => TRun.litBytesT bs (k n)) (TRun.litBytesT bs k') := by
  unfold TRun.litBytesT
  split
  · exact seq (refl _) (litWritesT hk bs 0)
  · exact seq (refl _) hk

theorem catchData {ρ ps Γf Γ₁ : Ctx} (ec : ExtCall C Γ) (rets : Binders ρ)
    (sargs : Args C Γ ps) (hs : Ext (ρ ++ ps) Γf)
    {sb : Nat → TStep C (ρ ++ ps) Γf} {sb' : TStep C (ρ ++ ps) Γf} (self : Bool)
    (kind : CatchKind) (h₁ : Ext (.mem bytesR :: Γ) Γ₁)
    {f : Nat → TStep C (.mem bytesR :: Γ) Γ₁} {g : TStep C (.mem bytesR :: Γ) Γ₁}
    (hsb : StepConverges sb sb') (hfg : StepConverges f g) :
    StepConverges (fun n => TRun.catchData ec rets sargs hs (sb n) self kind h₁ (f n))
      (TRun.catchData ec rets sargs hs sb' self kind h₁ g) := fun σ => by
  unfold TRun.catchData
  refine Converges.bind ?_ fun d => ?_
  · unfold TRun.catchBytes
    split
    · exact .refl _
    split
    · let bytes (x : TRes (Out C σ.H (ρ ++ Γ))) : TRes (List UInt8) :=
        match x with
        | .ok _ => .error .revert
        | .error .revert => .ok []
        | .error (.revertWith d) => .ok d
        | .error .panic => .ok (Semantics.encodePanic (TRun.selfPanicCode ec σ).1.toNat)
        | .error e => .error e
      exact Converges.elim (g := fun _ => bytes) (s := bytes)
        (call sargs (.rets rets.toRet) hs hsb σ) rfl (fun _ => .refl _)
    · exact .refl _
  · split
    · exact .refl _
    · exact (litBytesT hfg _ σ).map _

end Solidity.Semantics.IntrinsicSession.StorageFuel.StepConverges
