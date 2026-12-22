import Solidity.Tools.Goal
import Solidity.Calculus.CallFrames.Keep

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.CallFrames

/-- A callee checked against its `assignable` locations changes no other
storage location, one checked against its `reads` runs the same after writes
apart from them, and an effectful call is proved by the callee's contract with
every caller fact outside the frame kept: `balances[c]` past `deposit(to, v);`, `c`
not `to`. -/
@[goal Solidity.CallFrames.effectful_call_frames "dv1-effectful-call-frames"]
def effectfulCallFrames : Prop :=
∀ (C : Contract),
  -- the frame: a run of a checked callee keeps every location outside, and
  -- the length of every array the frame does not cover
  (∀ {ps rs Γf Γ Γ' : Ctx} {A : LocSet C ps} {ret : CallRet Γ rs Γ'}
      {body : Prog C (rs ++ ps) Γf}, assigns A body = true → ret.noMem = true →
    ∀ (σ : State C ps) {o : Out C (ret.enterT σ).st.H Γf},
      Prog.run (ret.enterT σ).st body = .ok o →
      (∀ {U : Ty} (r : SRef C U), Outside (A.shapes σ) r →
        o.st.storage.find r = σ.storage.find r) ∧
      (∀ {U : Ty} (r : SRef C U), (∀ s ∈ A.shapes σ, ¬ s.Covers r) →
        (o.st.storage.find r).map size = (σ.storage.find r).map size) ∧
      o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance) ∧
  -- the reads: writes disjoint from a checked callee's `reads` do not change
  -- how it runs
  (∀ {ps rs Γf Γ Γ' : Ctx} {A R : LocSet C ps} {ret : CallRet Γ rs Γ'}
      {body : Prog C (rs ++ ps) Γf}, reads R body = true → ret.noMem = true →
    A.disjoint R = true →
    ∀ (σ : State C ps) {st : Storage C}, FramedBy (A.shapes σ) σ.storage st →
      Prog.run ((ret.enterT σ).st.withStorage st) body =
        (Prog.run (ret.enterT σ).st body).map (swap st)) ∧
  -- the rule: an effectful call by its callee's contract, a frame fact `F`
  -- assumed after it
  (∀ {ps rs Γf Γ Γ' Γ₂ Γ₀ : Ctx} {m : Modality} {H : Hyps C [] Γ} {f : Name}
      {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
      {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
      {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))},
    FrameFact A args F → FunContract ret body req ens m →
    Fml.Valid (H.wrap (Fml.callPre args req m)) →
    Fml.Valid (H.wrap (Fml.callPostF F args ret ens ω κ φ m)) →
    assigns A body = true → Prog.within .nonpayable body = true →
    writesRets ret.nVals body = true → ret.noMem = true →
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ))) ∧
  -- the facts it may assume: `keep`, at any locations of the caller, and any
  -- fact `ψ` of the caller that holds before the call and is outside the frame
  (∀ {ps Γ : Ctx} (A : LocSet C ps) (args : Args C Γ ps) (qs : LocSet C Γ),
    FrameFact A args (keep A args qs)) ∧
  (∀ {ps rs Γf Γ Γ' Γ₂ Γ₀ : Ctx} {m : Modality} {H : Hyps C [] Γ} {f : Name}
      {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
      {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
      {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {ψ : Fml C Γ},
    (∀ σ : State C Γ, OutsideAt A args ψ σ) → FunContract ret body req ens m →
    Fml.Valid (H.wrap (Fml.callPre args req m)) → Fml.Valid (H.wrap ψ) →
    Fml.Valid (H.wrap (Fml.callPostF (Fml.past ps ψ) args ret ens ω κ φ m)) →
    assigns A body = true → Prog.within .nonpayable body = true →
    writesRets ret.nVals body = true → ret.noMem = true →
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)))

end Solidity.Goals
