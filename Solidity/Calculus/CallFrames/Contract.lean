import Solidity.Calculus.CallFrames.Sound
import Solidity.Calculus.FunContract

/-!
# A call by its callee's contract and frame

`useContract` (`Calculus/FunContract.lean`) forgets the whole storage past a
`nonpayable` callee (`{havoc}`).  `useContractFrame_of_valid` keeps what the
callee's `assignable` set leaves alone: the callee is checked against it
(`assigns`, by `rfl`), and "post" assumes, beside `ensures`, any frame fact
`F`.

```
  "pre":   Γ ⟹ [ params := args ] requires
  "post":  Γ ⟹ [ params := args ] {old := storage ‖ oldNet := net} {havoc}
             (F → ∀ T r. (ensures → [ res = r; ..ω ] φ))
  ───────────────────────────────────────────────────────────────────────────
           Γ ⟹ [ f(args); ..ω ] φ            f assignable A
```

KeY's `useOperationContract` anonymises the heap at the assignable set only
(`heap := anon(heap, A, anonHeap)`) and reads it by `selectOfAnon`: a
location outside `A` is where it was.  `F` may be that reading at a location
the caller names, with what puts it outside `A` as its condition: `c != to →
find(storage, balances[c]) = find(old, balances[c])` for `balances[to]`.
Whoever uses the rule proves `F` a frame fact.

**A frame fact** (`FrameFact`) is a formula of the caller's locals, the
parameters and the snapshots, true in every state where the storage is framed
by `A` and the ledger and the balance are the ones the call was entered with.
The rule takes any of them.  `useContractKeep` carries a first-order formula
`ψ` of the caller over the call: `ψ` need be outside the frame only where the
call is entered, with the condition `χ` there.

The callee is `nonpayable` (a `pure` or `view` one keeps the storage by
`useContract`), and returns no memory: the check refuses memory statements.
The callee's last storage is framed (`assigns_sound`), so the frame fact holds
there and "post" gives what the call leaves (`CallLeaves`), from which
`holds_callContract_leaves` proves the call.
-/

namespace Solidity.CallFrames

variable {C : Contract}

section Rule

variable {Γ ps rs Γ' Γf Γ₂ Γ₀ : Ctx}

/-- `F` is true past a call from `σ` framed by `A`: the storage framed, the
ledger and the balance the same, the parameters at the arguments' values and
the snapshots taken. -/
def FrameFactAt (A : LocSet C ps) (args : Args C Γ ps) (F : Fml C (Olds ++ (ps ++ Γ)))
    (σ : State C Γ) : Prop :=
  ∀ (a : TEnv C σ.H ps), args.evalT σ = .ok a → ∀ st : Storage C,
    FramedBy (A.shapes (σ.withEnv a)) σ.storage st →
    holds ((σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st σ.net σ.selfBalance) F

/-- `F` is true past every call framed by `A`. -/
def FrameFact (A : LocSet C ps) (args : Args C Γ ps) (F : Fml C (Olds ++ (ps ++ Γ))) : Prop :=
  ∀ σ : State C Γ, FrameFactAt A args F σ

/-- **"post" with a frame**: `Fml.callPost` of a `nonpayable` callee, the
frame fact `F` assumed past `{havoc}`. -/
def Fml.callPostF (F : Fml C (Olds ++ (ps ++ Γ))) (args : Args C Γ ps) {rs Γ' : Ctx}
    (ret : CallRet Γ rs Γ') (ens : Fml C (rs ++ (Olds ++ ps))) (ω : Prog C Γ' Γ₂)
    (κ : Frames C Γ₂ Γ₀) (φ : Fml C Γ₀) (m : Modality := .box) : Fml C Γ :=
  .modal m (args.declsThen .nil) .nil
    (.upd .box snapOld (.havoc (.imp F (Fml.callResult ret ens ω κ φ m))))

end Rule

section Sound

variable {Γ ps rs Γ' Γf Γ₂ Γ₀ : Ctx} {m : Modality}

/-- **A call by its callee's contract and frame is sound**, at the state:
"pre" and "post", which assumes the frame fact `F`, give the call and the
rest. -/
theorem holds_callContractFrame {f : Name} {args : Args C Γ ps}
    {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {ω : Prog C Γ' Γ₂}
    {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))}
    (hc : FunContract ret body req ens m) (hμ : Prog.within .nonpayable body = true)
    (hw : writesRets ret.nVals body = true) (hm : ret.noMem = true) {σ : State C Γ}
    {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))} (hA : assigns A body = true)
    (hF : FrameFactAt A args F σ) (hpre : holds σ (Fml.callPre args req m))
    (hpost : holds σ (Fml.callPostF F args ret ens ω κ φ m)) :
    holds σ (.modal m (.cons (.call f args ret body) ω) κ φ) := by
  refine holds_callContract_leaves hc hμ hw hpre fun a ha o hB => ?_
  have hk := assigns_sound hA hm (σ.withEnv a) hB
  refine holds_snapOld ((holds_declsThen hpost).2 a ha) o.st.storage o.st.net o.st.selfBalance ?_
  rw [show o.st.net = σ.net from hk.net, show o.st.selfBalance = σ.selfBalance from hk.selfBalance]
  exact hF a ha _ hk.storage

/-- **A fact `ψ` of the caller outside the frame `A`** at `σ`: true of `σ`,
it stays true in every storage framed by `A`.  This is what `ψ` says, not
where it reads: `balances[c] == b`, `c != to`, for `A` the entry `balances[to]`. -/
def OutsideAt (A : LocSet C ps) (args : Args C Γ ps) (ψ : Fml C Γ) (σ : State C Γ) : Prop :=
  ∀ (a : TEnv C σ.H ps), args.evalT σ = .ok a → ∀ st : Storage C,
    FramedBy (A.shapes (σ.withEnv a)) σ.storage st → holds σ ψ → holds (σ.withStorage st) ψ

/-- The caller's locals, read past the call. -/
def pastG (ps Γ : Ctx) : Thin Γ (Olds ++ (ps ++ Γ)) := Thin.ofExt (Ext.append Γ (Olds ++ ps))

/-- The state past a call from `σ` that leaves the storage `st`. -/
abbrev pastSt (σ : State C Γ) (a : TEnv C σ.H ps) (st : Storage C) :
    State C (Olds ++ (ps ++ Γ)) :=
  (σ.withEnv (TEnv.append ps a σ.env)).snap.havoc st σ.net σ.selfBalance

theorem pastSt_G (σ : State C Γ) (a : TEnv C σ.H ps) (st : Storage C) :
    (pastSt σ a st).thin (pastG ps Γ) = σ.withStorage st := by
  refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl rfl
  show TEnv.thin (Thin.ofExt (Ext.append Γ (Olds ++ ps)))
    (TEnv.olds σ.net σ.storage (TEnv.append ps a σ.env)) = σ.env
  rw [TEnv.thin_ofExt]
  exact TEnv.drop_append ps a σ.env

/-- `ψ`, read past the call: the parameters and the snapshots above the
caller's locals.  Only a first-order `ψ` is read; one with an update or a
modality becomes `true`. -/
def Fml.past (ps : Ctx) (ψ : Fml C Γ) : Fml C (Olds ++ (ps ++ Γ)) :=
  ψ.wkD (pastG ps Γ)

/-- A fact of the caller outside the frame is a frame fact where it holds. -/
theorem FrameFactAt.past {A : LocSet C ps} {args : Args C Γ ps} {ψ : Fml C Γ} {σ : State C Γ}
    (hψ : holds σ ψ) (h : OutsideAt A args ψ σ) : FrameFactAt A args (Fml.past ps ψ) σ := by
  intro a ha st hst
  refine holds_wkD _ ψ _ ?_
  exact pastSt_G σ a st ▸ h a ha st hst hψ

end Sound

/-! ## The rule on sequents -/

section RuleSeq

variable {Γ ps rs Γ' Γf Γ₂ Γ₀ : Ctx} {m : Modality}

/-- **`useContractFrame_of_valid`** of a contract, its goals proved valid. -/
theorem useContractFrameC_of_valid {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))}
    (hc : FunContract ret body req ens m) (hF : FrameFact A args F)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req m)))
    («post» : Fml.Valid (H.wrap (Fml.callPostF F args ret ens ω κ φ m)))
    (hA : assigns A body = true := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets ret.nVals body = true := by rfl) (hm : ret.noMem = true := by rfl) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) :=
  fun σ => H.wrap_and (fun τ h₁ h₂ => holds_callContractFrame hc hμ hw hm hA (hF τ) h₁ h₂) σ
    («pre» σ) («post» σ)

/-- **`useContractFrame_of_valid`**: a call proved by its callee's contract
and frame, the contract by its obligation: `deposit(a, v);` by `assignable
balances[to]`, with `balances[c]` kept where `c != a`. -/
theorem useContractFrame_of_valid {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {F : Fml C (Olds ++ (ps ++ Γ))}
    (hF : FrameFact A args F)
    (hc : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req ens m)))
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req m)))
    («post» : Fml.Valid (H.wrap (Fml.callPostF F args ret ens ω κ φ m)))
    (hA : assigns A body = true := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets ret.nVals body = true := by rfl) (hm : ret.noMem = true := by rfl) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) :=
  useContractFrameC_of_valid (FunContract.ofValid' hc) hF «pre» «post» hA hμ hw hm

/-- **`useContractKeep`**: a call proved by its callee's contract and frame,
a first-order fact `ψ` of the caller carried over it (`Fml.past`).  The goal
"keep" is `ψ` before the call, with what puts it outside the frame there, `χ`:
`balances[c] == 5` past `deposit(a, v);`, `assignable balances[to]`, where `χ`
is `c != a`. -/
theorem useContractKeep {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens : Fml C (rs ++ (Olds ++ ps))} {A : LocSet C ps} {χ ψ : Fml C Γ}
    (hψ : ∀ σ : State C Γ, holds σ χ → OutsideAt A args ψ σ) (hc : FunContract ret body req ens m)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req m)))
    («keep» : Fml.Valid (H.wrap (.and χ ψ)))
    («post» : Fml.Valid (H.wrap (Fml.callPostF (Fml.past ps ψ) args ret ens ω κ φ m)))
    (hA : assigns A body = true := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets ret.nVals body = true := by rfl) (hm : ret.noMem = true := by rfl) :
    Fml.Valid (H.wrap (.modal m (.cons (.call f args ret body) ω) κ φ)) := fun σ =>
  H.wrap_and (φ := .and (Fml.callPre args req m) (.and χ ψ))
    (fun τ h₁ h₂ => holds_callContractFrame hc hμ hw hm hA (.past h₁.2.2 (hψ τ h₁.2.1)) h₁.1 h₂) σ
    (H.wrap_and (χ := .and (Fml.callPre args req m) (.and χ ψ)) (fun _ h₁ h₂ => ⟨h₁, h₂⟩) σ
      («pre» σ) («keep» σ)) («post» σ)

end RuleSeq

end Solidity.CallFrames
