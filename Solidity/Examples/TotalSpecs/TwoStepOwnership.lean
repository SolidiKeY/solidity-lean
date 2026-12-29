import Solidity.Examples.Benchmark.Patterns.TwoStepOwnership
import Solidity.Examples.TotalSpecs.Support

/-! Total specifications of Compound's admin handover
(`Examples/Benchmark/Patterns/TwoStepOwnership.lean`), which reports failure by its
result: `_setPendingAdmin` and `_acceptAdmin` return for every caller (at the diamond,
exhaustion aside), with `0` exactly for the authorised one and `1` for any other. -/

namespace Solidity.Examples.TotalSpecs.TwoStepOwnership

open Solidity.Examples.Benchmark.Patterns.TwoStepOwnership
open scoped Scoped
local instance : InContract := ⟨Unitroller⟩

def setCall : Fml Unitroller [] := dl!{ [ r = _setPendingAdmin(n); ] true }
def acceptCall : Fml Unitroller [] := dl!{ [ r = _acceptAdmin(); ] true }

/-- A total specification with `requires true`, its normal half proved in two parts: the
revert half asks nothing, and where the caller puts a value result does not matter, so the
parts are proved for a result `x` of a call outside any function. -/
theorem TotalSpec.ofParts {C : Contract} {Γ ps Γf : Ctx} {p : PrimTy} {r : Var}
    {i : Option (Idx Γ (.val p))} {args : Args C [] ps} {body : Prog C (.val p :: ps) Γf}
    {ens₁ ens₂ frame : Fml C (.val p :: (Olds ++ ps))}
    (h₁ : Fml.Valid (Fml.allArgs args (FunContract.obligation
      (.val p (.user "x") none : CallRet [] [.val p] []) body .tt ens₁ .diamond)))
    (h₂ : Fml.Valid (Fml.allArgs args (FunContract.obligation
      (.val p (.user "x") none : CallRet [] [.val p] []) body .tt (.and ens₂ frame) .diamond))) :
    TotalSpec (rs := [.val p]) (.val p r i) body .tt (.and ens₁ ens₂) frame := by
  refine ⟨fun σ hσ => ?_, fun _ hn => absurd trivial hn⟩
  have h₁ := FunContract.ofValid' h₁ σ hσ
  have h₂ := FunContract.ofValid' h₂ σ hσ
  revert h₁ h₂
  show Modality.afterRunTR _ _ (Except.map _ (Prog.run (CallRet.enterT (.val p r i) σ).st body)) →
    Modality.afterRunTR _ _ (Except.map _ (Prog.run (CallRet.enterT (.val p r i) σ).st body)) → _
  cases Prog.run (CallRet.enterT (.val p r i) σ).st body with
  | ok o => exact fun h₁ h₂ => ⟨⟨⟨h₁.1, h₂.1.1⟩, h₂.1.2⟩, h₁.2⟩
  | error e => exact fun h₁ _ => h₁

/-- A total specification of a body holds of any body with the same runs and the same
locals to drop, such as the same function inlined with other fresh names. -/
theorem TotalSpec.ofRun {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body body' : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame)
    (hr : ∀ σ, Prog.run σ body' = Prog.run σ body := by exact fun _ => rfl)
    (he : body'.ext = body.ext := by rfl) : TotalSpec ret body' req ens frame := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · have := h.normal σ hσ
    rwa [← hr, ← he] at this
  · rw [hr]; exact h.revert σ hσ

/-! ## The specifications -/

/-- `requires true;` of `_setPendingAdmin(address newPendingAdmin)`: the admin gets `0`
and `pendingAdmin == newPendingAdmin`, any other caller `1` and `pendingAdmin` as it was;
`admin` never changes.  For a call in any context, its result assigned to any `uint`. -/
theorem setPendingAdmin_total {Γ : Ctx} {r : Var} {i : Option (Idx Γ (.val .uint))} :
    TotalSpec (CallRet.val .uint r i) (call_part% 2 setCall)
      cdlIn![uint se1]{ true }
      cdlIn![uint se1, old, oldNet, uint res]{
        (msg.sender = find(old, admin) → res = 0 ∧ find(storage, pendingAdmin) = se1) ∧
          (¬ msg.sender = find(old, admin) →
            res = 1 ∧ find(storage, pendingAdmin) = find(old, pendingAdmin)) }
      cdlIn![uint se1, old, oldNet, uint res]{ find(storage, admin) = find(old, admin) } := by
  refine TotalSpec.ofParts (args := .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 rfl))) ?_ ?_
    <;> sol_auto

/-- `requires true;` of `_acceptAdmin()`: the nonzero pending admin gets `0`, `admin ==
msg.sender` and `pendingAdmin == 0`, any other caller `1` and both variables as they were.
For a call in any context, its result assigned to any `uint`. -/
theorem acceptAdmin_total {Γ : Ctx} {r : Var} {i : Option (Idx Γ (.val .uint))} :
    TotalSpec (CallRet.val .uint r i) (call_part% 2 acceptCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{
        (msg.sender = find(old, pendingAdmin) ∧ ¬ msg.sender = 0 →
            res = 0 ∧ find(storage, admin) = msg.sender ∧ find(storage, pendingAdmin) = 0) ∧
          (¬ (msg.sender = find(old, pendingAdmin) ∧ ¬ msg.sender = 0) →
            res = 1 ∧ find(storage, admin) = find(old, admin) ∧
              find(storage, pendingAdmin) = find(old, pendingAdmin)) }
      cdlIn![old, oldNet, uint res]{ true } := by
  refine TotalSpec.ofParts (args := .nil) ?_ ?_ <;> sol_auto

/-! ## A handover to oneself -/

/-- The admin, at a nonzero address, nominates itself and accepts: both calls return `0`,
and it is admin with no pending admin. -/
theorem selfHandover : ⊨ᶠ dl!{ msg.sender == admin && msg.sender != 0 →
    ⟨ r = _setPendingAdmin(msg.sender); s = _acceptAdmin(); ⟩
      (r == 0 && s == 0 && admin == msg.sender && pendingAdmin == 0) } := by
  total_contract .nonpayable setPendingAdmin_total
  · sol_symex; sol_close
  · iterate 3 sol_step
    total_contract .nonpayable (TotalSpec.ofRun acceptAdmin_total)
    all_goals (sol_symex; sol_close)

/-! ## Who can change the admin -/

/-- After `_setPendingAdmin(n)` the admin differs from the old one only if the caller was the
nonzero pending admin (by the frame of `setPendingAdmin_total` it never differs). -/
theorem setPendingAdmin_admin : ⊨ᶠ dl!{ a == admin && p == pendingAdmin →
    ⟨ r = _setPendingAdmin(n); ⟩ (admin != a → msg.sender == p && msg.sender != 0) } := by
  total_contract .nonpayable setPendingAdmin_total
  all_goals (sol_symex; sol_close)

/-- After `_acceptAdmin()` the admin differs from the old one only if the caller was the
nonzero pending admin. -/
theorem acceptAdmin_admin : ⊨ᶠ dl!{ a == admin && p == pendingAdmin →
    ⟨ r = _acceptAdmin(); ⟩ (admin != a → msg.sender == p && msg.sender != 0) } := by
  total_contract .nonpayable acceptAdmin_total
  · sol_symex; sol_close
  · sol_symex; sol_spec_close

/-! ## Control -/

/-- The state whose variables are all zero and whose caller is `1`: neither admin nor
pending admin. -/
def stranger : State Unitroller [] :=
  { State.init Unitroller with tx := { msgSender := ⟨1, by decide⟩ } }

/-- `ensures admin == msg.sender` alone is not a contract of `_acceptAdmin()`, even at the
box: called from `stranger` it returns with `admin == 0`. -/
theorem acceptAdmin_not_always {Γ : Ctx} {r : Var} {i : Option (Idx Γ (.val .uint))} :
    ¬ FunContract (CallRet.val .uint r i) (call_part% 2 acceptCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ find(storage, admin) = msg.sender } .box :=
  fun h => absurd (h stranger trivial).1 (fun h => by cases h)

/-- Nor is it an `ensures` of a total specification, whatever the frame. -/
theorem acceptAdmin_not_always_total {Γ : Ctx} {r : Var} {i : Option (Idx Γ (.val .uint))}
    {frame : Fml Unitroller ([.val .uint] ++ (Olds ++ []))} :
    ¬ TotalSpec (CallRet.val .uint r i) (call_part% 2 acceptCall) cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ find(storage, admin) = msg.sender } frame :=
  fun h => absurd (h.box stranger trivial).1.1 (fun h => by cases h)

/-- info: 'Solidity.Examples.TotalSpecs.TwoStepOwnership.setPendingAdmin_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setPendingAdmin_total
/-- info: 'Solidity.Examples.TotalSpecs.TwoStepOwnership.acceptAdmin_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptAdmin_total
/-- info: 'Solidity.Examples.TotalSpecs.TwoStepOwnership.selfHandover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms selfHandover
/-- info: 'Solidity.Examples.TotalSpecs.TwoStepOwnership.setPendingAdmin_admin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms setPendingAdmin_admin
/-- info: 'Solidity.Examples.TotalSpecs.TwoStepOwnership.acceptAdmin_admin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptAdmin_admin
/-- info: 'Solidity.Examples.TotalSpecs.TwoStepOwnership.acceptAdmin_not_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptAdmin_not_always
/-- info: 'Solidity.Examples.TotalSpecs.TwoStepOwnership.acceptAdmin_not_always_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms acceptAdmin_not_always_total

end Solidity.Examples.TotalSpecs.TwoStepOwnership
