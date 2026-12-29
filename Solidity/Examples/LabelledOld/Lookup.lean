import Solidity.Calculus.LabelledOld.Simulation
import Solidity.Calculus.Closers
import Solidity.Examples.LabelledOld.Programs

/-!
# One label, some statements, one read

The formula the rules leave of `label L; P assert A;` says that `A` holds
where the run comes to it: the capture law, the snapshots kept by `P`, and the
lookup law, one after the other.
-/

namespace Solidity.Examples.LabelledOld

open Solidity.LabelledOld

/-- **A claim read past `label L; P`**, from the formula it is resolved to. -/
theorem lookup {C : Contract} {Γ Γ' : Ctx} (L : Label) (P : Prog C Γ Γ') {A : Claim C Γ'}
    {φ : Fml C _} (σ : State C Γ) (h : History C) {τ : State C Γ'}
    (hA : ((Solidity.LabelledOld.Scope.capture L ([] : Solidity.LabelledOld.Scope Γ)).ext (P.wk (.drop (.drop .refl))).2.2.ext).resolve
      (P.wk (.drop (.drop .refl))).2.1 A = .ok φ)
    (hφ : holds σ (.upd .box (snapAt L) (.modal .box (P.wk (.drop (.drop .refl))).2.2 .nil φ)))
    (hr : Prog.runSt σ P = .ok τ) : A.Holds (τ, h.capture L σ) := by
  have h0 : Sim (C := C) .refl [] (σ, h) σ := ⟨rfl, nofun, nofun⟩
  obtain ⟨o, ho, hs⟩ := (h0.capture L nofun).code P hr
  have hm := (holds_modal_iff _ _ .nil φ).1 ((holds_snapAt L _ σ).1 hφ)
  have hrs : Prog.runSt σ.snap (P.wk (.drop (.drop .refl))).2.2 = .ok o.st := by
    unfold Prog.runSt; rw [ho]; rfl
  rw [hrs] at hm
  exact (hs.resolve hA).1 hm.1

local instance lookupContract : InContract := ⟨StandardExample⟩

/-- `total == \old@here(total) + 1` -/
def oneMore : Claim StandardExample [] :=
  TwoState.since (cdlIn![old, oldNet]{ find(storage, total) = find(old, total) + 1 }) (.named "here")

/-- `label here; total = total + 1; assert total == \old@here(total) + 1;` on every
run that ends: `lookup`, its formula proved by the strategy. -/
theorem oneMore_holds (σ τ : State StandardExample []) (h : History StandardExample)
    (hr : Prog.runSt σ (sol{ total = total + 1; }) = .ok τ) :
    oneMore.Holds (τ, h.capture (.named "here") σ) := by
  refine lookup (.named "here") _ σ h rfl ?_ hr
  refine Proves.sound (R := .all) (H := .nil) ?_ σ
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

end Solidity.Examples.LabelledOld
