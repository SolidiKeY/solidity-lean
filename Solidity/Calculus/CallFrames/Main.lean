import Solidity.Calculus.CallFrames.Keep

/-!
# Effectful calls with checked frames

The parts of the frame rule for calls, in one statement: what the check of a
callee against `assignable` and `reads` gives, the rule that uses it at a call
and the facts of the caller it keeps.  The goal
`Solidity.Goals.effectfulCallFrames` states the same.
-/

namespace Solidity.CallFrames

/-- **Effectful calls with checked frames**: with `assignable balances[to]`
checked, `deposit(to, v);` keeps `balances[c]` for any other `c`, and
`total`; a caller proves the call by `deposit`'s contract and still has them. -/
theorem effectful_call_frames (C : Contract) :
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
  -- the reads: writes to locations `S` that share no storage with a checked
  -- callee's `reads`, such as those of the frame above, do not change how it runs
  (∀ {ps rs Γf Γ Γ' : Ctx} {R : LocSet C ps} {ret : CallRet Γ rs Γ'}
      {body : Prog C (rs ++ ps) Γf}, reads R body = true → ret.noMem = true →
    ∀ (σ : State C ps) {S : List Shape} {st : Storage C},
      DisjointShapes S (R.shapes σ) → FramedBy S σ.storage st →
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
  -- the facts it may assume: those `keep` writes for the caller's locations
  -- `qs`, one for each `keeps` finds a condition for
  (∀ {ps Γ : Ctx} (A : LocSet C ps) (args : Args C Γ ps) (qs : LocSet C Γ),
    FrameFact A args (keep A args qs)) ∧
  -- and any first-order fact `ψ` of the caller that holds before the call and is
  -- outside the frame there: it stays true whatever the call writes in `A`
  (∀ {ps rs Γf Γ Γ' Γ₂ Γ₀ : Ctx} {m : Modality} {H : Hyps C [] Γ} {f : Name}
      {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
      {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
      {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {χ ψ : Fml C Γ},
    (∀ σ : State C Γ, holds σ χ → OutsideAt A args ψ σ) → FunContract ret body req ens m →
    Fml.Valid (H.wrap (Fml.callPre args req m)) → Fml.Valid (H.wrap (.and χ ψ)) →
    Fml.Valid (H.wrap (Fml.callPostF (Fml.past ps ψ) args ret ens ω κ φ m)) →
    assigns A body = true → Prog.within .nonpayable body = true →
    writesRets ret.nVals body = true → ret.noMem = true →
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ))) ∧
  -- as the value of every location outside the frame is
  (∀ {ps Γ : Ctx} {A : LocSet C ps} {args : Args C Γ ps} {σ : State C Γ} {p : PrimTy}
      {q : LocPat C Γ (.prim p)} {t : Tm C Γ (.path (.prim p))}, q.tm = some t →
    ∀ {v : Tm C Γ (.val p)}, (∀ st, v.denote (σ.withStorage st) = v.denote σ) →
    (∀ a : TEnv C σ.H ps, args.evalT σ = .ok a → ∀ r, t.denote σ = .ref r →
      Outside (A.shapes (σ.withEnv a)) r) →
    OutsideAt A args (.eq (.app2 .find (.app0 .storage) t) v) σ) :=
  ⟨fun hc hm σ _ h => let k := assigns_sound hc hm σ h
      ⟨k.storage.find, k.storage.size, k.net, k.selfBalance⟩,
    fun hc hm σ _ _ hd h => (reads_framed hc hm σ hd h).2,
    fun hF hc p q hA hμ hw hm => useContractFrameC_of_valid hc hF p q hA hμ hw hm,
    keep_frame,
    fun hψ hc p k q hA hμ hw hm => useContractKeep hψ hc p k q hA hμ hw hm,
    fun ht _ hv h => .loc ht hv h⟩

end Solidity.CallFrames
