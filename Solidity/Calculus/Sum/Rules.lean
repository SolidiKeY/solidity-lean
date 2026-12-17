import Solidity.Calculus.Sum.Spec
import Solidity.Typing.TypedRunInv

/-! Continuation rules for reasoning about a sum across committed writes.
The postcondition can mention the locals, e.g. the amount still to credit. -/
namespace Solidity.MappingSum

variable {C : Contract} {Γ Δ Ξ : Ctx}

/-- Successful executions of `P` from `σ` establish `Q`. -/
def After (σ : State C Γ) (P : TStep C Γ Δ) (Q : State C Δ → Prop) : Prop :=
  ∀ o, P σ = .ok o → Q o.st

variable {σ : State C Γ} {P : TStep C Γ Δ} {Q : State C Δ → Prop}

/-- Reduce invariant preservation of e.g. `transfer` to its compiled steps. -/
theorem keeps {I : Storage C → Prop} {p : Prog C Γ Δ}
    (h : ∀ s, I s.storage → After s p.runC (fun t => I t.storage)) :
    Keeps I p := by
  intro s o hi hr
  unfold Prog.run at hr
  rw [Prog.runR_eq] at hr
  exact h s hi o hr

/-- An empty tail, e.g. after the last credit. -/
theorem done {R : State C Γ → Prop} (h : R σ) : After σ TRun.nil R := by
  intro o hr
  cases hr
  exact h

/-- Thread the intermediate sum from a debit to its credit. -/
theorem seq {next : TStep C Δ Ξ} {R : State C Ξ → Prop}
    (h : After σ P (fun t => After t next R)) : After σ (TRun.seq P next) R := by
  intro o hr
  unfold TRun.seq at hr
  cases e : P σ with
  | error _ => rw [e] at hr; cases hr
  | ok a =>
    rw [e] at hr
    obtain ⟨b, hb, rfl⟩ := tmap_ok_inv hr
    exact h a e b hb

/-- A scoped block, e.g. `unchecked { balanceOf[to] += amount; }`. -/
theorem block {ext : Ext Γ Δ} {R : State C Γ → Prop}
    (h : After σ P (fun t => R (t.drop ext))) : After σ (TRun.block ext P) R := by
  intro o hr
  obtain ⟨a, ha, rfl⟩ := tmap_ok_inv hr
  exact h a ha

/-- Both branches, e.g. the infinite allowance shortcut. -/
theorem branch {c : Val C Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Ξ}
    {other : TStep C Γ Ξ} {R : State C Γ → Prop}
    (yes : After σ P (fun t => R (t.drop a)))
    (no : After σ other (fun t => R (t.drop b))) :
    After σ (TRun.ite c a P b other) R := by
  intro o hr
  obtain ⟨v, _, h⟩ := tbind_ok_inv hr
  split at h
  · obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h
    exact yes x hx
  · obtain ⟨x, hx, rfl⟩ := tmap_ok_inv h
    exact no x hx

/-- A call frame preserves storage on entry and exit, e.g. `mint` calling `_mint`. -/
theorem call {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf}
    {I : Storage C → Prop} (hi : I σ.storage)
    (h : ∀ t, I t.storage → After t body (fun u => I u.storage)) :
    After σ (TRun.call args ret ext body) (fun u => I u.storage) := by
  intro o hr
  obtain ⟨a, _, ha⟩ := tbind_ok_inv hr
  obtain ⟨x, hx, he⟩ := tbind_ok_inv ha
  cases he
  apply h _ _ x hx
  rw [CallRet.enterT_storage]
  exact hi

/-- Introduce a local, e.g. the pre-call allowance. -/
theorem decl {p : PrimTy} {e : Val C Γ p} {R : State C (.val p :: Γ) → Prop}
    (h : ∀ v : p.Denote, R (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) R := by
  intro o hr
  obtain ⟨v, _, he⟩ := tbind_ok_inv hr
  cases he
  exact h v

/-- A return variable assignment, e.g. `return true;`. -/
theorem localWrite {p : PrimTy} {i : Idx Γ (.val p)} {e : Val C Γ p}
    {R : State C Γ → Prop} (h : ∀ v : p.Denote, R (σ.setLocal i v)) :
    After σ (TRun.assignLocal i e) R := by
  intro o hr
  obtain ⟨v, _, he⟩ := tbind_ok_inv hr
  cases he
  exact h v

/-- Expose the successful checked or wrapping arithmetic and its exact save. -/
theorem store {op : BinOp} {p : SRef C (.prim .uint)} {a : Word}
    {R : State C Γ → Prop}
    (h : ∀ (v : Word) (t : Storage C),
      compoundT op .uint (readWord σ.storage p) a.val = some v →
      σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (fun s => opStoreT s op p a) R := by
  intro o hr
  obtain ⟨old, ho, hr⟩ := tbind_ok_inv hr
  obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr
  cases he
  apply h v t _ (TRes.ofOpt_ok ht)
  unfold readWord
  rw [TRes.ofOpt_ok ho]
  cases old
  exact TRes.ofOpt_ok hv

end Solidity.MappingSum

