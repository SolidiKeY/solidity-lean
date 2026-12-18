import Solidity.Calculus.Assumptions
import Solidity.Calculus.PaymentWitness

/-!
# SafeERC20 call patterns

OpenZeppelin's `SafeERC20` (v4.9) calls a token's `transfer`, `transferFrom`
or `approve` and accepts the call when it returns no data or a `true` bool
(`_callOptionalReturn`), reverting otherwise. The intrinsic language reaches
another contract only through `Stmt.tryCall`, whose success clause decodes a
fixed list of return words, so a pattern is the statement

```solidity
try token.f(args) returns (bool ok) { require(ok); } catch { revert(); }
```

It differs from SafeERC20 only on a call that succeeds with empty return
data: SafeERC20 accepts it, the decoder reverts. The `standardERC20`
premise rules that call out (an ERC-20 function returns its bool), and under
it the run is SafeERC20's (`SafeCall.run_safe`). `balanceOf` decodes its
`uint256` (`BalanceOf.run`) and needs no premise.

Without callbacks the callee changes nothing of this contract
(`Examples/Tactics/TryCatch.lean`). With callbacks the success clause runs in
any state the callee may leave in which the invariant holds; the
`noCallbackDuringCall` premise says each such state is the call's state
(`SafeCall.callbackFree`).

The token's balances are not part of this contract's state. A contract that
mirrors them in storage (`ERC4626`'s `totalAssets`) relates a ghost ledger
before and after an accepted call: `balanceAccounting` says the call moves the
amount from the sender, credits the receiver, and changes nobody else;
`noFeeOnTransfer` says the receiver is credited the whole amount
(`TokenMove.mirror`).
-/

namespace Solidity.CallPatterns

open Semantics

variable {C : Contract} {Γ : Ctx}

/-- The ERC-20 functions SafeERC20 wraps, their arguments simple. Addresses
are `uint`, as everywhere in the intrinsic language. -/
inductive ERC20Fn (C : Contract) (Γ : Ctx) where
  | transfer (to amount : Simple C Γ .uint)
  | transferFrom (src to amount : Simple C Γ .uint)
  | approve (spender amount : Simple C Γ .uint)

namespace ERC20Fn

/-- The function name the call key records. -/
def name : ERC20Fn C Γ → String
  | .transfer .. => "transfer"
  | .transferFrom .. => "transferFrom"
  | .approve .. => "approve"

/-- The call's arguments in order. -/
def args : ERC20Fn C Γ → List (ExtArg C Γ)
  | .transfer to amount => [⟨.uint, to⟩, ⟨.uint, amount⟩]
  | .transferFrom src to amount => [⟨.uint, src⟩, ⟨.uint, to⟩, ⟨.uint, amount⟩]
  | .approve spender amount => [⟨.uint, spender⟩, ⟨.uint, amount⟩]

end ERC20Fn

/-- What SafeERC20's `_callOptionalReturn` accepts, given the call's
outcome: no outcome (no code) reverts, a failure reverts, empty return data
passes, otherwise the first word must decode as `true`. -/
def safeAccepts : Option ExtResult → Bool
  | some (.ok []) => true
  | some (.ok (w :: _)) => PrimTy.ofWord? .bool w == some true
  | _ => false

/-- What the modelled `try … returns (bool ok) { require(ok); }` accepts. -/
def strictAccepts : Option ExtResult → Bool
  | some (.ok (w :: _)) => PrimTy.ofWord? .bool w == some true
  | _ => false

/-- The two agree on every outcome but empty success data. -/
theorem strictAccepts_eq_safeAccepts (r : Option ExtResult) (h : r ≠ some (.ok [])) :
    strictAccepts r = safeAccepts r := by
  rcases r with _ | ((_ | ⟨w, ws⟩) | _ | _ | _) <;> first | rfl | exact absurd rfl h

/-- A SafeERC20 call: `token.safeTransfer(to, amount)`,
`token.safeTransferFrom(src, to, amount)` or `token.safeApprove(spender, amount)`. -/
structure SafeCall (C : Contract) (Γ : Ctx) where
  token : Simple C Γ .uint
  fn : ERC20Fn C Γ

namespace SafeCall

/-- The external call itself. -/
def ext (c : SafeCall C Γ) : ExtCall C Γ :=
  ⟨c.token, c.fn.name, c.fn.args, .call, .unknown⟩

/-- The single return binder `bool ok`. -/
def okBinder : Binders [.val .bool] := Binders.nil.snoc .bool (.user "ok")

/-- `revert();`, every `catch` clause. -/
def revertProg : Prog C Γ Γ := .cons .revert .nil

/-- `require(ok);`, the success clause. -/
def requireOk : Prog C (.val .bool :: Γ) (.val .bool :: Γ) :=
  .cons (.require (.simple (.local .here))) .nil

/-- `try token.f(args) returns (bool ok) { require(ok); } catch { revert(); }`. -/
def stmt (c : SafeCall C Γ) : Stmt C Γ Γ :=
  .tryCall c.ext okBinder requireOk revertProg .none revertProg revertProg .nil .nil false

/-- The outcome the transaction records for the call: none at address `0`. -/
def outcome (c : SafeCall C Γ) (σ : State C Γ) : Option ExtResult :=
  if (c.token.evalT σ).1 = 0 then none else lookupBy (c.ext.keyT σ) σ.tx.ext

/-- A call specification by acceptance: the state unchanged, or a revert. -/
def resultBy (accepts : Option ExtResult → Bool) (c : SafeCall C Γ) (σ : State C Γ) :
    TRes (Out C σ.H Γ) :=
  if accepts (c.outcome σ) then .ok ⟨σ, List.prefix_refl _⟩ else .error .revert

/-- SafeERC20's specification of the call. -/
abbrev safeResult (c : SafeCall C Γ) (σ : State C Γ) := resultBy safeAccepts c σ

/-- The `standardERC20` premise of a call: it does not succeed with empty
return data. -/
def StandardReturn (c : SafeCall C Γ) (σ : State C Γ) : Prop :=
  c.outcome σ ≠ some (.ok [])

/-- The named premises of `run_safe`. -/
def safePremises (c : SafeCall C Γ) (σ : State C Γ) : List ProtocolPremise :=
  [⟨.standardERC20, c.StandardReturn σ⟩]

theorem revertProg_run (σ : State C Γ) : (revertProg : Prog C Γ Γ).runR σ = .error .revert :=
  rfl

theorem requireOk_run (σ : State C Γ) (b : Bool) :
    (requireOk : Prog C (.val .bool :: Γ) _).runR (σ.withEnv (TEnv.append [.val .bool] (b, ()) σ.env)) =
      if b then .ok ⟨σ.withEnv (TEnv.append [.val .bool] (b, ()) σ.env), List.prefix_refl _⟩
      else .error .revert := by
  cases b <;> rfl

/-- The modelled statement runs as the strict reading, unconditionally. -/
theorem run (c : SafeCall C Γ) (σ : State C Γ) :
    c.stmt.runR σ = resultBy strictAccepts c σ := by
  show TRun.tryCall c.ext okBinder requireOk.ext requireOk.runR revertProg.ext revertProg.runR
    .none revertProg.ext revertProg.runR revertProg.ext revertProg.runR .nil
    (Prog.nil : Prog C [.val .bool] _).ext Prog.nil.runR false σ = _
  unfold TRun.tryCall resultBy outcome
  by_cases h0 : (c.token.evalT σ).1 = 0
  · simp only [ext, h0, if_true]; rfl
  · simp only [ext] at h0 ⊢
    simp only [h0, if_false, Bool.false_and, Bool.false_eq_true]
    generalize lookupBy _ σ.tx.ext = r
    rcases r with _ | ((_ | ⟨w, ws⟩) | _ | _ | _)
    all_goals try rfl
    dsimp only
    rcases hw : PrimTy.ofWord? .bool w with _ | b
    · have hd : okBinder.decodeT (C := C) (H := σ.H) (w :: ws) = .error .revert := by
        simp [okBinder, Binders.decodeT, hw]
      rw [hd]; simp only [strictAccepts, hw]; rfl
    · have hd : okBinder.decodeT (C := C) (H := σ.H) (w :: ws) = .ok ((b, ()), ws) := by
        simp [okBinder, Binders.decodeT, hw]; rfl
      rw [hd]; simp only [strictAccepts, hw]
      cases b <;> rfl

/-- Under `standardERC20` the modelled statement runs as SafeERC20. -/
theorem run_safe (c : SafeCall C Γ) (σ : State C Γ) :
    ProtocolProof (c.safePremises σ) (c.stmt.runR σ = c.safeResult σ) := by
  intro premises
  have standard : c.StandardReturn σ := premises _ (List.Mem.head _)
  rw [run]
  unfold safeResult resultBy
  rw [strictAccepts_eq_safeAccepts _ standard]

end SafeCall

end Solidity.CallPatterns
