import Solidity.Calculus.Sum.Rules
import Solidity.Calculus.Sum.Update

namespace Solidity.Examples.SumInvariants.Operations
open MappingSum
attribute [local semireducible] Path.append Path.index
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {R : State C Γ → Prop} {op : BinOp}
  {p : SRef C (.prim .uint)} {k a : Simple C Γ .uint}
def Writes (σ : State C Γ) (op : BinOp) (p : SRef C (.prim .uint)) (a : Word) (R : State C Γ → Prop) :=
  ∀ (v : Word) t, compoundT op .uint (readWord σ.storage p) a.val = some v →
    σ.storage.save p (.prim v) = some t → R (σ.withStorage t)
/-- Compound storage write. -/ theorem store {x : Word} (h : Writes σ op p x R) : After σ (fun s => opStoreT s op p x) R := by
  intro o hr; obtain ⟨old, ho, hr⟩ := tbind_ok_inv hr
  obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr; obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  apply h v t _ (TRes.ofOpt_ok ht); unfold readWord; rw [TRes.ofOpt_ok ho]
  cases old; exact TRes.ofOpt_ok hv
variable {name : Name} {hm : C.rootType name = some MapTy}
/-- Mapping compound assignment. -/ theorem mapOp (h : Writes σ op ((MapSlot.mk name hm).cell (k.evalT σ)) (a.evalT σ) R) :
    After σ (TRun.opAssign op (.index .map (.loc (.root name hm)) k) (.simple a)) R :=
  fun o hr => store h o hr
/-- Root compound assignment. -/ theorem rootOp {hp : C.rootType name = some (.prim .uint)}
    (h : Writes σ op (.ofRoot name hp) (a.evalT σ) R) :
    After σ (TRun.opAssign op (.root name hp) (.simple a)) R := fun o hr => store h o hr
/-- Resolve a mapping key. -/ theorem resolve : (Loc.index .map (.loc (.root name hm)) (.simple k)).resolveT σ =
    .ok ((MapSlot.mk name hm).cell (k.evalT σ)) := rfl
/-- The compiler lowers unchecked compound assignments to a read, modular op and write. -/
theorem wrapping {l : Loc C Γ (.prim .uint)} {ha : op.accepts .uint = true} {hq : op.ret .uint = .uint}
    (hl : l.resolveT σ = .ok p) (hop : op = .addW ∨ op = .subW) (h : Writes σ op p (a.evalT σ) R) :
    After σ (TRun.assign l (.val (.binop op ha hq (.read l) (.simple a)))) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he; apply h v t _ (TRes.ofOpt_ok ht)
  obtain ⟨w, hw, hv⟩ := tbind_ok_inv hv; obtain ⟨r, hr', hw⟩ := tbind_ok_inv hw
  rw [hl] at hr'; cases hr'; obtain ⟨old, ho, hw⟩ := tbind_ok_inv hw; cases hw
  unfold readWord; rw [TRes.ofOpt_ok ho]; cases old
  rcases hop with rfl | rfl <;> apply TRes.ofOpt_ok <;> exact hv
variable {ha : C.rootType name = some (.ref (.mapping .uint MapTy))} {i j : Simple C Γ .uint}
/-- Resolve allowance[i][j]. -/ theorem nested (h : (Loc.index .map (.loc (.index .map (.loc (.root name ha)) (.simple i)))
    (.simple j)).resolveT σ = .ok p) : p.root = name := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; obtain ⟨_, _, h⟩ := tbind_ok_inv h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h; cases h; cases hr; rfl
variable (h : ∀ (p : SRef C (.prim .uint)) (v : SVal (.prim .uint)) t,
  p.root = name → σ.storage.save p v = some t → R (σ.withStorage t))
include h
/-- Solmate allowance write. -/ theorem allowanceAssign {e : Src C Γ (.prim .uint)} :
    After σ (TRun.assign (.index .map (.loc (.index .map (.loc (.root name ha))
      (.simple i))) (.simple j)) e) R := by
  intro o hr; obtain ⟨v, _, hr⟩ := tbind_ok_inv hr; obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he; exact h p v t (nested hp) (TRes.ofOpt_ok ht)
/-- ERC20 allowance debit. -/ theorem allowanceOp :
    After σ (TRun.opAssign .sub (.index .map (.loc (.index .map (.loc (.root name ha))
      (.simple i))) j) (.simple a)) R := by
  intro o hr; obtain ⟨_, he, hr⟩ := tbind_ok_inv hr; cases he
  obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  exact store (σ := σ) (op := .sub) (x := a.evalT σ) (p := p)
    (fun v t _ hs => h p (.prim v) t (nested hp) hs) o hr
end Solidity.Examples.SumInvariants.Operations
