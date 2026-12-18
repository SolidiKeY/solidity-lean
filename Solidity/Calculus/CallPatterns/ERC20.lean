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
data: SafeERC20 accepts it when the target has code, the decoder reverts.
The semantics reads address `0` as the only address without code (a call with
no recorded outcome reverts), so `safeAccepts` accepts empty data at any
other address. The `standardERC20` premise rules the empty return out (an
ERC-20 function returns its bool), and under it the run is SafeERC20's
(`SafeCall.run_safe`). `approve` is `_callOptionalReturn(approve)`, the
first attempt of v4.9's `forceApprove`: `safeApprove`'s
`value == 0 || allowance == 0` precondition and `forceApprove`'s retry with
`approve(0)` are not modelled. `balanceOf` decodes its `uint256`
(`BalanceOf.run`) and needs no premise.

Without callbacks the callee changes nothing of this contract
(`Examples/Tactics/TryCatch.lean`). With callbacks the success clause runs in
any state the callee may leave in which the invariant holds; the
`noCallbackDuringCall` premise says each such state is the call's state
(`SafeCall.callbackFree`). It is stated through the invariant `J`, so it holds
only for an invariant that pins the state; for a contract that does not
pin it, the no-callback reading is the deterministic run (`run_safe`).

The token's balances are not part of this contract's state, so
`balanceAccounting` and `noFeeOnTransfer` are assumptions about the token,
stated on a ghost ledger before and after the move the call's arguments name
(`SafeCall.move`): the sender is debited the amount, the receiver credited,
nobody else changes; the receiver is credited the whole amount. The
conclusions (`TokenMove.mirror_in`, `mirror_out`) follow from them by
rewriting: what is checked is that each is named in the proof's type and
that a token breaking one breaks the conclusion (`feeMove`, `Sound.lean`).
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
`token.safeTransferFrom(src, to, amount)`, or `approve` through
`_callOptionalReturn` (module docstring). -/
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

/-! ### With callbacks -/

theorem execP_revert {J : StateInv C} {σ : State C Γ} {o : COut C σ.H Γ}
    (h : ExecP J σ (revertProg : Prog C Γ Γ) o) : o = .halt .revert := by
  cases h <;> rename_i hs <;> cases hs <;> first | rfl | (rename_i heq; cases heq) | skip

theorem execS_require {J : StateInv C} {Γ : Ctx} {σ : State C Γ} {v : Val C Γ .bool}
    {o : COut C σ.H Γ} (h : ExecS J σ (.require v) o) : o = .ofRes ((Stmt.require v).run σ) := by
  generalize hs : Stmt.require v = s at h
  cases h <;> first | rfl | cases hs

theorem execP_requireOk {J : StateInv C} {σ : State C (.val .bool :: Γ)}
    {o : COut C σ.H (.val .bool :: Γ)} (h : ExecP J σ requireOk o) :
    o = .halt .revert ∨ o = .ok ⟨σ, List.prefix_refl _⟩ := by
  have hr : (Stmt.require (.simple (.local .here)) : Stmt C (.val .bool :: Γ) _).run σ =
      .ok ⟨σ, List.prefix_refl _⟩ ∨
      (Stmt.require (.simple (.local .here)) : Stmt C (.val .bool :: Γ) _).run σ = .error .revert := by
    show TRun.require _ σ = _ ∨ TRun.require _ σ = _
    unfold TRun.require
    have hv : Val.evalT σ (.simple (.local .here) : Val C (.val .bool :: Γ) .bool) =
        .ok ((Simple.local .here : Simple C (.val .bool :: Γ) .bool).evalT σ) := rfl
    rw [hv]
    cases (Simple.local .here : Simple C (.val .bool :: Γ) .bool).evalT σ
    · exact Or.inr rfl
    · exact Or.inl rfl
  cases h with
  | cons hs hp =>
    have e := execS_require hs
    rcases hr with hr | hr <;> rw [hr] at e <;> cases e
    cases hp
    exact Or.inr rfl
  | halt hs =>
    have e := execS_require hs
    rcases hr with hr | hr <;> rw [hr] at e <;> cases e
    exact Or.inl rfl
  | violated hs =>
    have e := execS_require hs
    rcases hr with hr | hr <;> rw [hr] at e <;> cases e

theorem okBinder_decode_error {H : HTy} {vs : List Word} {e : THalt}
    (h : okBinder.decodeT (C := C) (H := H) vs = .error e) : e = .revert := by
  rcases vs with _ | ⟨w, ws⟩
  · simp [okBinder, Binders.decodeT] at h; exact h.symm
  · rcases hw : PrimTy.ofWord? .bool w with _ | b
    · simp [okBinder, Binders.decodeT, hw] at h; exact h.symm
    · simp [okBinder, Binders.decodeT, hw] at h; cases h

/-- The `noCallbackDuringCall` premise of a call made in `σ` under the
callback invariant `J`: every state the callee may leave in which `J` holds
is the call's state. -/
def NoCallback (J : StateInv C) (σ : State C Γ) : Prop :=
  ∀ st nt sb, J.at (σ.havoc st nt sb) → σ.havoc st nt sb = σ

/-- Under `noCallbackDuringCall`, with the invariant holding where control
leaves, the pattern either reverts or ends in the call's state: it reads as
it does without callbacks (`run`). -/
theorem callbackFree (c : SafeCall C Γ) (J : StateInv C) (σ : State C Γ) (exit : J.at σ) :
    ProtocolProof [⟨.noCallbackDuringCall, NoCallback J σ⟩]
      (∀ o, ExecS J σ c.stmt o → o.after .box (· = σ)) := by
  intro premises o h
  have quiet : NoCallback J σ := premises _ (List.Mem.head _)
  unfold stmt at h
  generalize hs : (Stmt.tryCall c.ext okBinder requireOk revertProg .none revertProg revertProg
    .nil .nil false : Stmt C Γ Γ) = s at h
  have reverts : COut.after (H := σ.H) (Γ := Γ) .box (· = σ) (.halt .revert) :=
    ⟨trivial, nofun⟩
  cases h <;> (try cases hs) <;> (try (rename_i hf; simp [Stmt.forksIn] at hf; done))
  case tryRevert => exact reverts
  case tryDecode hd => rw [okBinder_decode_error hd]; exact reverts
  case tryViolated hJ => exact hJ exit
  case tryOk =>
    rename_i st nt sb _ _ _ resumed _ _ _ hp _
    rcases execP_requireOk hp with rfl | rfl
    · exact reverts
    · exact quiet st nt sb resumed
  case tryError hp _ => rw [execP_revert hp]; exact reverts
  case tryPanic hp _ => rw [execP_revert hp]; exact reverts
  case tryOther hp _ => rw [execP_revert hp]; exact reverts

end SafeCall

/-! ## `balanceOf` -/

/-- `try token.balanceOf(owner) returns (uint b) { into = b; } catch { revert(); }`. -/
structure BalanceOf (C : Contract) (Γ : Ctx) where
  token : Simple C Γ .uint
  owner : Simple C Γ .uint
  into : Idx Γ (.val .uint)

namespace BalanceOf

def ext (c : BalanceOf C Γ) : ExtCall C Γ :=
  ⟨c.token, "balanceOf", [⟨.uint, c.owner⟩], .static, .unknown⟩

def binder : Binders [.val .uint] := Binders.nil.snoc .uint (.user "b")

def assign (c : BalanceOf C Γ) : Prog C (.val .uint :: Γ) (.val .uint :: Γ) :=
  .cons (.assignLocal (.there c.into) (.simple (.local .here))) .nil

def stmt (c : BalanceOf C Γ) : Stmt C Γ Γ :=
  .tryCall c.ext binder c.assign SafeCall.revertProg .none SafeCall.revertProg
    SafeCall.revertProg .nil .nil false

def outcome (c : BalanceOf C Γ) (σ : State C Γ) : Option ExtResult :=
  if (c.token.evalT σ).1 = 0 then none else lookupBy (c.ext.keyT σ) σ.tx.ext

/-- The specification: the first returned word is the balance read. -/
def result (c : BalanceOf C Γ) (σ : State C Γ) : TRes (Out C σ.H Γ) :=
  match c.outcome σ with
  | some (.ok (w :: _)) => .ok ⟨σ.setLocal c.into w, List.prefix_refl _⟩
  | _ => .error .revert

/-- A `balanceOf` call runs as its specification, with no premise. -/
theorem run (c : BalanceOf C Γ) (σ : State C Γ) : c.stmt.runR σ = c.result σ := by
  show TRun.tryCall c.ext binder c.assign.ext c.assign.runR SafeCall.revertProg.ext
    SafeCall.revertProg.runR .none SafeCall.revertProg.ext SafeCall.revertProg.runR
    SafeCall.revertProg.ext SafeCall.revertProg.runR .nil
    (Prog.nil : Prog C [.val .uint] _).ext Prog.nil.runR false σ = _
  unfold TRun.tryCall result outcome
  by_cases h0 : (c.token.evalT σ).1 = 0
  · simp only [ext, h0, if_true]
  · simp only [ext] at h0 ⊢
    simp only [h0, if_false, Bool.false_and, Bool.false_eq_true]
    generalize lookupBy _ σ.tx.ext = r
    rcases r with _ | ((_ | ⟨w, ws⟩) | _ | _ | _)
    all_goals try rfl

end BalanceOf

/-! ## Token balances -/

/-- A token's balances, a ghost of the calling contract: the semantics keeps
no state of another contract. -/
abbrev TokenLedger := Nat → Nat

/-- An accepted ERC-20 movement of `amount` from `src` to `dst`, the ledger
before and after it, and what `dst` was credited. -/
structure TokenMove where
  pre : TokenLedger
  post : TokenLedger
  src : Nat
  dst : Nat
  amount : Nat
  credit : Nat

namespace TokenMove

/-- `balanceAccounting`: the sender is debited the amount, the receiver
credited, nobody else's balance changes. -/
def Accounting (m : TokenMove) : Prop :=
  m.src ≠ m.dst ∧ m.post m.src = m.pre m.src - m.amount ∧
    m.post m.dst = m.pre m.dst + m.credit ∧
    ∀ a, a ≠ m.src → a ≠ m.dst → m.post a = m.pre a

/-- `noFeeOnTransfer`: the receiver is credited the whole amount. -/
def FeeFree (m : TokenMove) : Prop := m.credit = m.amount

def accountingPremise (m : TokenMove) : ProtocolPremise := ⟨.balanceAccounting, m.Accounting⟩
def feePremise (m : TokenMove) : ProtocolPremise := ⟨.noFeeOnTransfer, m.FeeFree⟩

/-- A receiver that mirrors its balance gains exactly the amount. -/
theorem mirror_in (m : TokenMove) (self : Nat) (hdst : m.dst = self) :
    ProtocolProof [m.accountingPremise, m.feePremise] (m.post self = m.pre self + m.amount) := by
  intro premises
  obtain ⟨_, _, credited, _⟩ : m.Accounting := premises _ (List.Mem.head _)
  have fee : m.FeeFree := premises _ (List.Mem.tail _ (List.Mem.head _))
  subst hdst
  rw [credited, fee]

/-- A sender that mirrors its balance loses exactly the amount; the fee is
the receiver's concern. -/
theorem mirror_out (m : TokenMove) (self : Nat) (hsrc : m.src = self) :
    ProtocolProof [m.accountingPremise] (m.post self = m.pre self - m.amount) := by
  intro premises
  obtain ⟨_, debited, _, _⟩ : m.Accounting := premises _ (List.Mem.head _)
  subst hsrc
  exact debited

end TokenMove

namespace SafeCall

/-- The movement an accepted call makes, by its arguments in `σ`: `transfer`
moves from this contract, `transferFrom` from `src`; `approve` moves nothing. -/
def move (c : SafeCall C Γ) (σ : State C Γ) (pre post : TokenLedger) (credit : Nat) :
    Option TokenMove :=
  match c.fn with
  | .transfer to amount =>
    some ⟨pre, post, σ.tx.selfAddress.1.toNat, (to.evalT σ).1.toNat, (amount.evalT σ).1.toNat, credit⟩
  | .transferFrom src to amount =>
    some ⟨pre, post, (src.evalT σ).1.toNat, (to.evalT σ).1.toNat, (amount.evalT σ).1.toNat, credit⟩
  | .approve .. => none

end SafeCall

end Solidity.CallPatterns
