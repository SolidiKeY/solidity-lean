import Solidity.Calculus.Sum.Rules
import Solidity.Calculus.Sum.Update

namespace Solidity.Examples.SumInvariants
open MappingSum

attribute [local semireducible] Path.append Path.index

variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {R : State C Γ → Prop}

/-- Ignore a local result declaration when proving storage preservation. -/
theorem resultDecl {p : PrimTy} {Q : State C (.val p :: Γ) → Prop}
    (h : Q (σ.push (t := .val p) (PrimTy.dflt p))) :
    After σ (TRun.declLocal p none) Q := by
  intro o hr
  cases hr
  exact h

/-- Prove a call and then its caller's remaining statements separately. -/
theorem invoke {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {ext : Ext (rs ++ ps) Γf} {body : TStep C (rs ++ ps) Γf}
    {I : Storage C → Prop} {Q : State C Δ → Prop} (hi : I σ.storage)
    (h : ∀ t, I t.storage → After t body (fun u => I u.storage))
    (rest : ∀ t, I t.storage → Q t) :
    After σ (TRun.call args ret ext body) Q :=
  fun o hr => rest _ (MappingSum.call hi h o hr)

/-- A checked compound assignment to a mapping cell. -/
theorem mapOp {op : BinOp} {name : Name} {hm : C.rootType name = some MapTy}
    {k a : Simple C Γ .uint}
    (h : ∀ (v : Word) (t : Storage C),
      compoundT op .uint (readWord σ.storage ((MapSlot.mk name hm).cell (k.evalT σ)))
        (a.evalT σ).val = some v →
      σ.storage.save ((MapSlot.mk name hm).cell (k.evalT σ)) (.prim v) = some t →
      R (σ.withStorage t)) :
    After σ (TRun.opAssign op (.index .map (.loc (.root name hm)) k) (.simple a)) R := by
  intro o hr
  exact store (σ := σ) (op := op) (a := a.evalT σ)
    (p := (MapSlot.mk name hm).cell (k.evalT σ)) h o hr

/-- A checked compound assignment to total supply. -/
theorem rootOp {op : BinOp} {name : Name} {hp : C.rootType name = some (.prim .uint)}
    {a : Simple C Γ .uint}
    (h : ∀ (v : Word) (t : Storage C),
      compoundT op .uint (readWord σ.storage (.ofRoot name hp)) (a.evalT σ).val = some v →
      σ.storage.save (.ofRoot name hp) (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.opAssign op (.root name hp) (.simple a)) R := by
  intro o hr
  exact store (σ := σ) (op := op) (a := a.evalT σ) (p := .ofRoot name hp) h o hr

/-- The surface compiler lowers an unchecked credit to an ordinary write of
a wrapping read-plus-amount expression. -/
theorem wrapping {l : Loc C Γ (.prim .uint)} {p : SRef C (.prim .uint)}
    {a : Simple C Γ .uint} {op : BinOp} {ha : op.accepts .uint = true}
    {hq : op.ret .uint = .uint}
    (hl : l.resolveT σ = .ok p) (hop : op = .addW ∨ op = .subW)
    (h : ∀ (v : Word) (t : Storage C),
      compoundT op .uint (readWord σ.storage p) (a.evalT σ).val = some v →
      σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val (.binop op ha hq (.read l) (.simple a)))) R := by
  intro o hr
  obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr
  rw [hl] at hr'
  cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr
  cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hx
  cases he
  apply h v t _ (TRes.ofOpt_ok ht)
  obtain ⟨w, hw, hv⟩ := tbind_ok_inv hv
  obtain ⟨r, hr', hw⟩ := tbind_ok_inv hw
  rw [hl] at hr'
  cases hr'
  obtain ⟨old, ho, hw⟩ := tbind_ok_inv hw
  cases hw
  unfold readWord
  rw [TRes.ofOpt_ok ho]
  cases old
  rcases hop with rfl | rfl <;> apply TRes.ofOpt_ok <;> exact hv

/-- A range-checked arithmetic result has its mathematical value. -/
theorem checked {x : Int} {v : Word} (h : PrimTy.uint.ofInt? x = some v) : v.val = x := by
  simp only [PrimTy.ofInt?] at h
  split at h
  · cases h; rfl
  · cases h

/-- The selected key resolves directly for a root mapping. -/
theorem resolve {name : Name} {hm : C.rootType name = some MapTy}
    {k : Simple C Γ .uint} :
    (Loc.index .map (.loc (.root name hm)) (.simple k)).resolveT σ =
      .ok ((MapSlot.mk name hm).cell (k.evalT σ)) := rfl

/-- A nested allowance location stays under its root on success. -/
theorem nested {name : Name} {hm : C.rootType name = some (.ref (.mapping .uint MapTy))}
    {i j : Simple C Γ .uint} {p : SRef C (.prim .uint)}
    (h : (Loc.index .map (.loc (.index .map (.loc (.root name hm)) (.simple i)))
      (.simple j)).resolveT σ = .ok p) : p.root = name := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  cases h
  cases hr
  rfl

/-- Expose the successful save in the conditional allowance assignment. -/
theorem allowanceAssign {name : Name} {hm : C.rootType name = some (.ref (.mapping .uint MapTy))}
    {i j : Simple C Γ .uint} {e : Src C Γ (.prim .uint)}
    (h : ∀ (p : SRef C (.prim .uint)) (v : SVal (.prim .uint)) (t : Storage C),
      p.root = name → σ.storage.save p v = some t → R (σ.withStorage t)) :
    After σ (TRun.assign (.index .map (.loc (.index .map (.loc (.root name hm))
      (.simple i))) (.simple j)) e) R := by
  intro o hr
  obtain ⟨v, _, hr⟩ := tbind_ok_inv hr
  obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr
  cases he
  exact h p v t (nested hp) (TRes.ofOpt_ok ht)

/-- Expose the save in ERC20's checked allowance subtraction. -/
theorem allowanceOp {name : Name} {hm : C.rootType name = some (.ref (.mapping .uint MapTy))}
    {i j a : Simple C Γ .uint}
    (h : ∀ (p : SRef C (.prim .uint)) (v : SVal (.prim .uint)) (t : Storage C),
      p.root = name → σ.storage.save p v = some t → R (σ.withStorage t)) :
    After σ (TRun.opAssign .sub (.index .map (.loc (.index .map (.loc (.root name hm))
      (.simple i))) j) (.simple a)) R := by
  intro o hr
  obtain ⟨_, ha, hr⟩ := tbind_ok_inv hr
  cases ha
  obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  exact store (σ := σ) (op := .sub) (a := a.evalT σ) (p := p)
    (fun v t _ hs => h p (.prim v) t (nested hp) hs) o hr

end Solidity.Examples.SumInvariants
