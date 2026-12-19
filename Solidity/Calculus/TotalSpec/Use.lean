import Solidity.Calculus.TotalSpec.Basic

/-!
# Calls by a total specification (Lean only)

KeY's `useOperationContract` at the diamond, for a callee with a total
specification (`TotalSpec`): the goals "pre" (`requires` at the arguments,
under the diamond: the arguments are read without a revert) and "post"
(`ensures ∧ frame` of what the call leaves, then the rest), as for the box
rule `useContractC_of_valid` (`Calculus/FunContract.lean`), which the
normal half (`TotalSpec.normal`) feeds at the diamond:

```
  "pre":   Γ ⟹ ⟨ params := args ⟩ requires
  "post":  Γ ⟹ ⟨ params := args ⟩ {old := storage ‖ oldNet := net} {havoc}
             ∀ T r. (ensures ∧ frame → ⟨ res = r; ..ω ⟩ φ)
  ───────────────────────────────────────────────────────────────────────────
           Γ ⟹ ⟨ f(args); ..ω ⟩ φ
```

At the box the exceptional half (`TotalSpec.revert`) discharges
`requires`: "pre" only asks that the arguments are read without a panic
(`useTotalBoxC`, `requires` replaced by `true`).  Where `requires` fails,
the call statement itself reverts (`RevertSpec.call_reverts`): no state is
returned, so the caller's transaction resumes where it started.
-/

namespace Solidity

open Solidity (Modality Mutability)

variable {C : Contract} {Γ ps rs Γ' Γf Γ₂ Γ₀ : Ctx}

/-- **Where `requires` fails, the call reverts**: the call statement, its
arguments read, halts by a revert and returns no state. -/
theorem RevertSpec.call_reverts {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : Fml C ps} (h : RevertSpec ret body req) (f : Name) {args : Args C Γ ps}
    {σ : State C Γ} {a : TEnv C σ.H ps} (ha : args.evalT σ = .ok a)
    (hq : ¬ holds (σ.withEnv a) req) :
    ∃ e, Stmt.run σ (.call f args ret body) = .error e ∧ e.IsRevert := by
  obtain ⟨e, he, hr⟩ := h _ hq
  refine ⟨e, ?_, hr⟩
  show TRun.call args ret body.ext body.runR σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a)) = _
  unfold TRun.callFrom
  rw [show body.runR (ret.enterT (σ.withEnv a)).st = Prog.run _ body from rfl, he]
  rfl

/-- **`useTotal`** at the diamond: a call proved by its callee's total
specification, its goals "pre" and "post" valid. -/
theorem useTotalC {H : Hyps C [] Γ} {μ : Mutability} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (hc : TotalSpec ret body req ens frame)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req .diamond)))
    («post» : Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .diamond)))
    (hμ : Prog.within μ body = true := by rfl) (hw : writesRets ret.nVals body = true := by rfl) :
    Fml.Valid (H.wrap (.modal .diamond (.cons (.call f args ret body) ω) κ φ)) :=
  useContractC_of_valid hc.normal «pre» «post» hμ hw

/-- **`useTotal`** at the box: no `requires` owed, the arguments read
without a panic ("pre" of `true`). -/
theorem useTotalBoxC {H : Hyps C [] Γ} {μ : Mutability} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (hc : TotalSpec ret body req ens frame)
    («pre» : Fml.Valid (H.wrap (Fml.callPre args .tt .box)))
    («post» : Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .box)))
    (hμ : Prog.within μ body = true := by rfl) (hw : writesRets ret.nVals body = true := by rfl) :
    Fml.Valid (H.wrap (.modal .box (.cons (.call f args ret body) ω) κ φ)) :=
  useContractC_of_valid hc.boxTrue «pre» «post» hμ hw

/-- **`useTotal`** at the diamond, the specification by its two
obligations (`TotalSpec.ofValid'`): what goals closed by
`sol_symex; sol_close` give. -/
theorem useTotal_of_valid {H : Hyps C [] Γ} {μ : Mutability} {f : Name}
    {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {ω : Prog C Γ' Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box)))
    («pre» : Fml.Valid (H.wrap (Fml.callPre args req .diamond)))
    («post» : Fml.Valid (H.wrap (Fml.callPost μ args ret (.and ens frame) ω κ φ .diamond)))
    (hb : body.revOnly = true := by rfl)
    (hμ : Prog.within μ body = true := by rfl) (hw : writesRets ret.nVals body = true := by rfl) :
    Fml.Valid (H.wrap (.modal .diamond (.cons (.call f args ret body) ω) κ φ)) :=
  useTotalC (TotalSpec.ofValid' hn hr hb) «pre» «post» hμ hw

end Solidity
