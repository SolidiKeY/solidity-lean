import Solidity.Calculus.Sum.Spec
import Solidity.Typing.TypedRunInv

/-! Continuation rules for committed calls. A continuation can still read
the amount to credit from the caller's typed locals. -/
namespace Solidity.MappingSum
variable {C : Contract} {Γ Δ Ξ : Ctx} {σ : State C Γ} {P : TStep C Γ Δ}
def After (s : State C Γ) (step : TStep C Γ Δ) (Q : State C Δ → Prop) :=
  ∀ o, step s = .ok o → Q o.st
/-- Reduce a call such as transfer to steps. -/ theorem keeps {I : Storage C → Prop} {p : Prog C Γ Δ}
    (h : ∀ s, I s.storage → After s p.runC (fun t => I t.storage)) : Keeps I p := by
  intro s o hi hr; unfold Prog.run at hr; rw [Prog.runR_eq] at hr; exact h s hi o hr
/-- Thread the postcondition through two writes. -/ theorem seq {next : TStep C Δ Ξ} {R : State C Ξ → Prop}
    (h : After σ P (fun t => After t next R)) : After σ (TRun.seq P next) R := by
  intro o hr; unfold TRun.seq at hr
  split at hr
  · rename_i a ha; obtain ⟨b, hb, rfl⟩ := tmap_ok_inv hr; exact h a ha b hb
  · cases hr
variable {R : State C Γ → Prop}
/-- Close the empty tail after return. -/ theorem done (h : R σ) : After σ TRun.nil R := by intro o hr; cases hr; exact h
/-- Bind a local such as allowed. -/ theorem decl {p : PrimTy} {e : Option (Val C Γ p)} {Q : State C (.val p :: Γ) → Prop}
    (h : ∀ v : p.Denote, Q (σ.push (t := .val p) v)) : After σ (TRun.declLocal p e) Q := by
  intro o hr; cases e
  · cases hr; exact h _
  obtain ⟨v, _, he⟩ := tbind_ok_inv hr; cases he; exact h v
/-- Update a return variable. -/ theorem localWrite {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p}
    (h : ∀ v : p.Denote, R (σ.setLocal i v)) : After σ (TRun.assignLocal i e) R := by
  intro o hr; obtain ⟨v, _, he⟩ := tbind_ok_inv hr; cases he; exact h v
/-- Split the allowance test. -/ theorem branch {c : Val C Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Ξ} {other : TStep C Γ Ξ}
    (yes : After σ P (fun t => R (t.drop a))) (no : After σ other (fun t => R (t.drop b))) :
    After σ (TRun.ite c a P b other) R := by
  intro o hr; obtain ⟨v, _, h⟩ := tbind_ok_inv hr
  split at h <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h
  · exact yes x hx
  · exact no x hx
/-- Enter a call such as _mint. -/ theorem invoke {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf}
    {I : Storage C → Prop} {Q : State C Δ → Prop} (hi : I σ.storage)
    (h : ∀ t, I t.storage → After t body (fun u => I u.storage))
    (rest : ∀ t, I t.storage → Q t) : After σ (TRun.call args ret ext body) Q := by
  intro o hr; obtain ⟨a, _, ha⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv ha; cases he
  apply rest; apply h _ _ x hx; rw [CallRet.enterT_storage]; exact hi
end Solidity.MappingSum
