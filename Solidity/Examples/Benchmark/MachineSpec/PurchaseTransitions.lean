import Solidity.Examples.Benchmark.Purchase
import Solidity.Calculus.CallbackDerive
import Solidity.Examples.Tactics.Callback

/-!
# `Purchase`: the state machine, from any entry state

`Examples/Benchmark/Purchase.lean` assumes the source state; here nothing is
assumed.  `{ old := storage }` is the entry snapshot and `{ storage := old } φ`
reads `φ` in it (`\old(φ)`).  A box speaks of successful runs only.

| function | transition of `state` (an enum) |
|---|---|
| `constructor` | leaves the initial `Created` |
| `abort` | `Created -> Inactive` |
| `confirmPurchase` | `Created -> Locked` |
| `confirmReceived` | `Locked -> Release` |
| `refundSeller` | `Release -> Inactive` |
| any of these four, from `Inactive` | no successful run |

**The transfer after the state write.**  `abort`, `confirmReceived` and
`refundSeller` write `state`, then `transfer`.  Under `⊢` (and
`transferSemantics:noCallback`, 2300 gas) a transfer moves the ledger and the
contract's funds and keeps its storage (`State.pay`), so the table needs no
premise.  Under `withCallback I` the callee may leave any storage in which `I`
holds.  "With callbacks" below names the `I` each transition then needs:
`inactiveKept` holds because nothing succeeds from `Inactive`; `releaseKept`
can fail, since `refundSeller` succeeds from `Release`
(`confirmReceived_reentered`).
-/

namespace Solidity.Examples.Benchmark.MachineSpec.PurchaseTransitions

open Solidity.Examples.Benchmark.Purchase
open Solidity.Examples.Tactics.Callback (execOfRun)

local instance : InContract := ⟨Purchase⟩

open scoped Scoped

/-! ## The transitions -/

/-- `abort()`: `Created -> Inactive`. -/
theorem abort_transition :
    ⊢ dl!{ { old := storage } [ abort(); ]
      ({ storage := old } state == State.Created ∧ state == State.Inactive) } := by sol_prove

/-- `confirmPurchase()`: `Created -> Locked`. -/
theorem confirmPurchase_transition :
    ⊢ dl!{ { old := storage } [ confirmPurchase(); ]
      ({ storage := old } state == State.Created ∧ state == State.Locked) } := by sol_prove

/-- `confirmReceived()`: `Locked -> Release`. -/
theorem confirmReceived_transition :
    ⊢ dl!{ { old := storage } [ confirmReceived(); ]
      ({ storage := old } state == State.Locked ∧ state == State.Release) } := by sol_prove

/-- `refundSeller()`: `Release -> Inactive`. -/
theorem refundSeller_transition :
    ⊢ dl!{ { old := storage } [ refundSeller(); ]
      ({ storage := old } state == State.Release ∧ state == State.Inactive) } := by sol_prove

/-! ## `Inactive` is final -/

/-- `abort()` does not succeed from `Inactive`. -/
theorem abort_inactive : ⊢ dl!{ state == State.Inactive → [ abort(); ] false } := by sol_prove

/-- `confirmPurchase()` does not succeed from `Inactive`. -/
theorem confirmPurchase_inactive :
    ⊢ dl!{ state == State.Inactive → [ confirmPurchase(); ] false } := by sol_prove

/-- `confirmReceived()` does not succeed from `Inactive`. -/
theorem confirmReceived_inactive :
    ⊢ dl!{ state == State.Inactive → [ confirmReceived(); ] false } := by sol_prove

/-- `refundSeller()` does not succeed from `Inactive`. -/
theorem refundSeller_inactive :
    ⊢ dl!{ state == State.Inactive → [ refundSeller(); ] false } := by sol_prove

/-! ## The constructor -/

/-- The constructor does not write `state`.  Premise on the initial storage:
`state` is the first member, `Created`. -/
theorem constructor_keeps_created :
    ⊢ dl!{ state == State.Created → [ constructor(); ] state == State.Created } := by sol_prove

/-- The premise discharged: at deployment the storage is empty (`mtSt`), whose
`state` is the first member. -/
theorem constructor_created :
    ⊢ dl!{ { storage := mtSt } [ constructor(); ] state == State.Created } := by sol_prove

/-! ## With callbacks -/

/-- The premise of `abort` and `refundSeller`: a callee that finds
`Inactive` leaves `Inactive`. -/
def inactiveKept : Invariant Purchase := ⟨dl!{ state == State.Inactive }, rfl⟩

/-- The premise of `confirmReceived`: a callee that finds `Release` leaves
`Release`.  A re-entrant `refundSeller()` breaks it. -/
def releaseKept : Invariant Purchase := ⟨dl!{ state == State.Release }, rfl⟩

/-- What the entries do keep after `confirmReceived`'s write. -/
def settled : Invariant Purchase :=
  ⟨dl!{ state == State.Release ∨ state == State.Inactive }, rfl⟩

/-- The rules of the walk `sol_derive?` writes for these three functions,
tried in a fixed order instead of searched for: a source goal ends where the
entry state refutes the state check, a target goal past the transfer, the
invariant shown on exit and assumed on return. -/
local macro "callback_transition" : tactic => `(tactic| (
  constructor <;> refine ProvesC.validT ?_
  apply ProvesC.intro
  all_goals repeat' first
    | apply ProvesC.callNone
    | apply ProvesC.block
    | apply ProvesC.bind (.key .localValueDeclInitDrop) rfl rfl
    | apply ProvesC.update (.key .storageRootReadSelect) rfl
    | apply ProvesC.update (.key .localValueAssign) rfl
    | apply ProvesC.update (.key .binopAssignment) rfl
    | apply ProvesC.unfold (.key .binopUnfoldLeft) rfl rfl
    | apply ProvesC.unfold (.key .binopUnfoldRight) rfl rfl
    | apply ProvesC.capture (.key .ifElseUnfold) .ite
    | apply ProvesC.updIntro
    | apply ProvesC.split (.key .ifElseSplit)
    | (apply ProvesC.done (.key .revertBox) rfl
       exact ProvesC.plain (by sol_prove (steps := 128)) rfl)
    | (refine ProvesC.closeFalse ?_ rfl; sol_leaf; sol_decide)
    | apply ProvesC.update (.key .storageRootWriteStore) rfl
    | apply ProvesC.capture (.key .transfer_unfold_leftFstReceiver) (.transferRecv rfl)
    | apply ProvesC.capture (.key .transfer_unfold_rightSndArgument) (.transferAmt rfl)
    | (apply ProvesC.callback .transferWithCallbackBox
       · exact ProvesC.plain (by sol_prove (steps := 128)) rfl
       · exact ProvesC.plain Proves.assumeInv rfl)))

/-- `abort()` with callbacks: `Created -> Inactive`, its source and its target.
`inactiveKept` is used at `seller.transfer(thisBalance)`. -/
theorem abort_withCallback :
    ValidT (.withCallback inactiveKept) dl!{ state != State.Created → [ abort(); ] false } ∧
    ValidT (.withCallback inactiveKept) dl!{ [ abort(); ] state == State.Inactive } := by
  callback_transition

/-- `refundSeller()` with callbacks: `Release -> Inactive`, its source and its
target.  `inactiveKept` is used at `seller.transfer(3 * value)`. -/
theorem refundSeller_withCallback :
    ValidT (.withCallback inactiveKept)
      dl!{ state != State.Release → [ refundSeller(); ] false } ∧
    ValidT (.withCallback inactiveKept) dl!{ [ refundSeller(); ] state == State.Inactive } := by
  callback_transition

/-- `confirmReceived()` with callbacks: `Locked -> Release`, its source and its
target, provided the buyer's callback keeps `Release`: `releaseKept` is used at
`buyer.transfer(value)`. -/
theorem confirmReceived_withCallback :
    ValidT (.withCallback releaseKept)
      dl!{ state != State.Locked → [ confirmReceived(); ] false } ∧
    ValidT (.withCallback releaseKept) dl!{ [ confirmReceived(); ] state == State.Release } := by
  callback_transition

/-! ## `releaseKept` is needed: a buyer who is the seller

`confirmPurchase` does not check that the buyer is not the seller. -/

/-- `seller`, `buyer` and the caller are account `1`, no value is locked. -/
def ownPurchase (s : Nat) (h : PrimTy.uint.inRange s = true := by decide) : State Purchase [] :=
  { storage := .cons (.prim ⟨0, by decide⟩) (.cons (.prim ⟨1, by decide⟩)
      (.cons (.prim ⟨1, by decide⟩) (.cons (.prim ⟨1, by decide⟩) (.cons (.prim ⟨0, by decide⟩)
        (.cons (.prim ⟨0, by decide⟩) (.cons (.prim ⟨s, h⟩) .nil))))))
    H := [], heap := Heap.empty, env := () }

/-- The re-entrant call: from `Release` (`2`), the state at the transfer,
`refundSeller()` succeeds and leaves `Inactive` (`3`). -/
theorem refundSeller_reenters :
    ∃ o, Prog.run (ownPurchase 2) (sol{ refundSeller(); } : Prog _ [] []) = .ok o ∧
      o.st.storage = (ownPurchase 3).storage :=
  ⟨_, rfl, rfl⟩

/-- **Counterexample**: with a callee that keeps only `settled`,
`confirmReceived()` entered at `Locked` (`1`) may end in `Inactive`: the
callback leaves the storage of `refundSeller_reenters`. -/
theorem confirmReceived_reentered :
    ¬ ValidT (.withCallback settled) dl!{ [ confirmReceived(); ] state == State.Release } := by
  intro h
  have H := h (ownPurchase 1) _
    (.cons (ExecS.callBody (o := .ok _) rfl
      (.cons (.iteElse (o := .ok _) rfl .nil)
        (.cons (execOfRun rfl rfl)
          (.cons (.iteElse (o := .ok _) rfl .nil)
            (.cons (execOfRun rfl rfl)
              (.cons (ExecS.transferResume (st := (ownPurchase 3).storage) (nt := [])
                (sb := ⟨0, rfl⟩) rfl rfl ?exit ?resume) .nil)))))) .nil)
  case exit => with_unfolding_all exact fun h => h.1 rfl
  case resume => with_unfolding_all exact fun h => h.2 rfl
  have post := H _ ExecF.nil
  simp only [COut.after, holdsC, holds] at post
  exact absurd post (by with_unfolding_all decide)

/-- Every fact above, for one axiom pin. -/
def facts :=
  And.intro abort_transition <| And.intro confirmPurchase_transition <|
  And.intro confirmReceived_transition <| And.intro refundSeller_transition <|
  And.intro abort_inactive <| And.intro confirmPurchase_inactive <|
  And.intro confirmReceived_inactive <| And.intro refundSeller_inactive <|
  And.intro constructor_keeps_created <| And.intro constructor_created <|
  And.intro abort_withCallback <| And.intro refundSeller_withCallback <|
  And.intro confirmReceived_withCallback <| And.intro refundSeller_reenters
    confirmReceived_reentered

/--
info: 'Solidity.Examples.Benchmark.MachineSpec.PurchaseTransitions.facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms facts

end Solidity.Examples.Benchmark.MachineSpec.PurchaseTransitions
