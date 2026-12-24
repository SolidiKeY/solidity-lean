import Solidity.Examples.Stress.HookedToken.Callbacks
import Solidity.Calculus.CallerModel
import Solidity.Frontend.Import

/-!
# HookedToken: the balances sum to the supply, also when a hook re-enters

About `HookedTokenModel.sol`, the contract with its six marked changes: the import refuses the
hook functions of the unchanged contract (`Stress/HookedToken.lean`).

**The callback premise** is `callee inv`, the calculus's own (`ExecP J`): at each external call,
to the registry or to a hook, control may leave only where `inv` holds, and it returns with *any*
storage, ledger and balance in which `inv` holds. Each entry point is proved to satisfy the first
half and to end in `inv`. `reentered` discharges the second half for a callee that touches the
token's storage only by completed calls of its entry points, any number, with any arguments and
any sender, their own external calls again under `callee inv`. That such calls nest finitely is
used informally and not stated in Lean.

The equation is a Lean proposition on the storage: the formula language has no sum, so it can be
neither an `Invariant` of `⊢`/`ValidT` nor a clause (`docs/semantic-gaps.md`).
-/

namespace Solidity.Examples.Stress.HookedToken.Sum
open Solidity MappingSum SumInvariants Callbacks
open scoped Solidity.Scoped
solc_import "HookedTokenModel.ast.json" hash 0xb5e3d6a7daf98697 as Src.HookedTokenModel testing

/-- `sum(balanceOf) == totalSupply`. -/
abbrev inv : Storage Src.HookedTokenModel → Prop := conserved rfl rfl

/-- Walk a program by the rules of `Callbacks.lean`, one per statement. -/
local macro "stays" : tactic => `(tactic| repeat first
  | exact Stays.nil
  | exact Halts.revert
  | refine Halts.cons ?_
  | refine moved rfl ?_ ?_
  | refine burnt rfl ?_ ?_
  | refine minted ?_
  | refine Stays.cons (Stays.quietS rfl rfl) ?_
  | refine Stays.cons Stays.alias ?_
  | refine Stays.cons ?_ ?_
  | refine Stays.ite ?_ ?_
  | refine Stays.call (fun _ => rfl) ?_
  | refine Stays.external ?_ ?_ ?_ ?_)

/-- The calls of the specified external and public functions, with the arguments as free locals.
The compiler's getters are left out: they write nothing. -/
inductive Entry : {Γ Δ : Ctx} → Prog Src.HookedTokenModel Γ Δ → Prop where
  | transfer : Entry sumCall[Src.HookedTokenModel]{ transfer }
  | transferFrom : Entry sumCall[Src.HookedTokenModel]{ transferFrom }
  | send : Entry sumCall[Src.HookedTokenModel]{ send }
  | operatorSend : Entry sumCall[Src.HookedTokenModel]{ operatorSend }
  | mint : Entry sumCall[Src.HookedTokenModel]{ mint }
  | burn : Entry sumCall[Src.HookedTokenModel]{ burn }
  | operatorBurn : Entry sumCall[Src.HookedTokenModel]{ operatorBurn }
  | approve : Entry sumCall[Src.HookedTokenModel]{ approve }
  | authorizeOperator : Entry sumCall[Src.HookedTokenModel]{ authorizeOperator }
  | revokeOperator : Entry sumCall[Src.HookedTokenModel]{ revokeOperator }
  | transferOwnership : Entry sumCall[Src.HookedTokenModel]{ transferOwnership }
  | isOperatorFor : Entry sumCall[Src.HookedTokenModel]{ isOperatorFor }
  | decimals : Entry sumCall[Src.HookedTokenModel]{ decimals }

/-- **Every entry point keeps the sum through its hooks**: from a conserved storage, control
leaves only with a conserved storage, and a run that ends normally ends with one. -/
theorem entry_stays {Γ Δ : Ctx} {P : Prog Src.HookedTokenModel Γ Δ} (h : Entry P) :
    Stays inv P := by
  cases h <;> stays

/-- The same on the plain run, where a callee leaves this contract's storage alone. -/
theorem entry_keeps {Γ Δ : Ctx} {P : Prog Src.HookedTokenModel Γ Δ} (h : Entry P) :
    Keeps inv P := fun σ o hi hr => (entry_stays h σ hi).run o hr

/-- The storage after deployment is conserved. -/
theorem deployed {σ : State Src.HookedTokenModel _}
    (h : σ.storage = Storage.init Src.HookedTokenModel) :
    AfterC (callee inv) σ sumCall[Src.HookedTokenModel]{ constructor } (inv ·.storage) :=
  (show Stays inv _ by stays) σ (h ▸ Accounting.initial)

/-- One completed re-entrant call: any entry point, sender, value of the arguments and ledger. -/
def Step (s t : Storage Src.HookedTokenModel) : Prop :=
  ∃ (Γ Δ : Ctx) (P : Prog Src.HookedTokenModel Γ Δ) (σ : State Src.HookedTokenModel Γ)
    (o : Out Src.HookedTokenModel σ.H Δ), Entry P ∧ σ.storage = s ∧
      ExecP (callee inv) σ P (.ok o) ∧ t = o.st.storage

/-- **A callee that only calls the entry points meets the premise.** -/
theorem reentered {s t : Storage Src.HookedTokenModel} (h : Reentry.Chain Step s t)
    (hi : inv s) : inv t := by
  induction h with
  | refl => exact hi
  | tail _ hs ih =>
    obtain ⟨_, _, P, σ, o, he, rfl, hr, rfl⟩ := hs
    exact entry_stays he σ ih _ hr

/-- info: 'Solidity.Examples.Stress.HookedToken.Sum.entry_stays' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_stays
/-- info: 'Solidity.Examples.Stress.HookedToken.Sum.reentered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reentered
/-- info: 'Solidity.Examples.Stress.HookedToken.Sum.deployed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deployed
end Solidity.Examples.Stress.HookedToken.Sum
